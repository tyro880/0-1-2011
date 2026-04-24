import sys
import os
import json
import time
import platform
import shutil
from datetime import datetime
from typing import Optional, List, Dict, Any, Callable, Tuple
from PyQt5.QtWidgets import (
    QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout,
    QListWidget, QListWidgetItem, QLineEdit, QPushButton, QLabel,
    QMenu, QAction, QSystemTrayIcon, QMessageBox, QFileDialog,
    QGraphicsDropShadowEffect, QFrame, QSplitter
)
from PyQt5.QtCore import (
    Qt, QTimer, QPoint, QPropertyAnimation, QEasingCurve,
    QRect, QSize, pyqtSignal, QObject, QAbstractNativeEventFilter
)
from PyQt5.QtGui import (
    QPainter, QColor, QPen, QBrush, QPixmap, QIcon,
    QFont, QCursor, QImage, QClipboard
)
from PIL import Image
from io import BytesIO


IS_WINDOWS = platform.system() == "Windows"


if IS_WINDOWS:
    try:
        import ctypes
        from ctypes import wintypes
        
        user32 = ctypes.windll.user32
        
        RegisterHotKey = user32.RegisterHotKey
        RegisterHotKey.argtypes = [wintypes.HWND, wintypes.INT, wintypes.UINT, wintypes.UINT]
        RegisterHotKey.restype = wintypes.BOOL
        
        UnregisterHotKey = user32.UnregisterHotKey
        UnregisterHotKey.argtypes = [wintypes.HWND, wintypes.INT]
        UnregisterHotKey.restype = wintypes.BOOL
        
        MOD_ALT = 0x0001
        MOD_CONTROL = 0x0002
        MOD_SHIFT = 0x0004
        MOD_WIN = 0x0008
        MOD_NOREPEAT = 0x4000
        
        WM_HOTKEY = 0x0312
        
        VK_OEM_3 = 0xC0
        VK_V = 0x56
        
        WINDOWS_API_AVAILABLE = True
    except Exception as e:
        print(f"警告: 无法加载 Windows API: {e}")
        WINDOWS_API_AVAILABLE = False
        RegisterHotKey = None
        UnregisterHotKey = None
else:
    WINDOWS_API_AVAILABLE = False
    RegisterHotKey = None
    UnregisterHotKey = None


HOTKEY_ID_PRIMARY = 1
HOTKEY_ID_SECONDARY = 2


class HotkeyNativeEventFilter(QAbstractNativeEventFilter):
    """Windows 原生消息过滤器 - 用于捕获 WM_HOTKEY 消息
    
    实现说明:
    1. 在 Windows 上，RegisterHotKey 注册的热键会通过 WM_HOTKEY 消息发送
    2. QAbstractNativeEventFilter 可以拦截 Qt 事件循环中的原生系统消息
    3. 当收到 WM_HOTKEY 时，根据 hotkey_id 发出对应的信号
    
    这种方式相比轮询 GetAsyncKeyState 的优势:
    - CPU 占用接近 0（事件驱动，不是轮询）
    - 系统级热键，优先级更高
    - 不会重复触发（Windows 自动处理）
    """
    
    hotkey_triggered = pyqtSignal(int)
    
    def nativeEventFilter(self, event_type, message):
        """过滤原生系统消息
        
        在 Windows 上，message 是 MSG 结构体的指针
        MSG 结构体定义:
            - hwnd: 窗口句柄
            - message: 消息类型 (WM_HOTKEY = 0x0312)
            - wParam: 热键 ID
            - lParam: 包含按键信息
        """
        global IS_WINDOWS, WINDOWS_API_AVAILABLE, WM_HOTKEY
        
        if not IS_WINDOWS or not WINDOWS_API_AVAILABLE:
            return (False, 0)
        
        try:
            msg = ctypes.wintypes.MSG.from_address(int(message))
            
            if msg.message == WM_HOTKEY:
                hotkey_id = msg.wParam
                self.hotkey_triggered.emit(hotkey_id)
                return (True, 0)
        except Exception:
            pass
        
        return (False, 0)


class ClipboardItem:
    """剪贴板记录数据类"""
    def __init__(
        self,
        item_type: str,  # 'text' or 'image'
        preview: str,
        content: Any,
        timestamp: float,
        source: str = "未知",
        image_path: str = "",
        image_size: tuple = (0, 0)
    ):
        self.item_type = item_type
        self.preview = preview
        self.content = content
        self.timestamp = timestamp
        self.source = source
        self.image_path = image_path
        self.image_size = image_size
        self.id = int(timestamp * 1000000)
    
    def to_dict(self) -> Dict[str, Any]:
        return {
            "id": self.id,
            "type": self.item_type,
            "preview": self.preview,
            "content": self.content if self.item_type == "text" else "",
            "timestamp": self.timestamp,
            "source": self.source,
            "image_path": self.image_path,
            "image_size": list(self.image_size)
        }
    
    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> 'ClipboardItem':
        item = cls(
            item_type=data["type"],
            preview=data["preview"],
            content=data.get("content", ""),
            timestamp=data["timestamp"],
            source=data.get("source", "未知"),
            image_path=data.get("image_path", ""),
            image_size=tuple(data.get("image_size", [0, 0]))
        )
        item.id = data["id"]
        return item


class HistoryManager(QObject):
    """历史记录管理器 - 负责数据持久化
    
    增强功能:
    1. 目录创建失败时发出警告信号
    2. JSON 文件损坏时自动备份并重建
    3. 图片处理异常时跳过并记录错误
    """
    
    MAX_HISTORY = 100
    IMAGES_DIR = "clipboard_images"
    
    warning_signal = pyqtSignal(str)
    info_signal = pyqtSignal(str)
    
    def __init__(self, parent=None):
        super().__init__(parent)
        self.history: List[ClipboardItem] = []
        self.favorites: List[ClipboardItem] = []
        self._directory_error: Optional[str] = None
        self._json_backup_created: List[str] = []
        self.ensure_directories()
        self.load_history()
        self.load_favorites()
    
    @property
    def has_directory_error(self) -> bool:
        """是否有目录创建错误"""
        return self._directory_error is not None
    
    @property
    def directory_error_message(self) -> Optional[str]:
        """获取目录错误信息"""
        return self._directory_error
    
    @property
    def json_backups(self) -> List[str]:
        """获取创建的备份文件列表"""
        return self._json_backup_created
    
    def ensure_directories(self):
        """确保必要的目录存在
        
        如果创建失败，记录错误信息但不抛出异常
        """
        try:
            if not os.path.exists(self.IMAGES_DIR):
                os.makedirs(self.IMAGES_DIR)
        except Exception as e:
            self._directory_error = f"无法创建图片目录 '{self.IMAGES_DIR}': {e}"
            print(f"警告: {self._directory_error}")
    
    def _backup_and_reset_json(self, filepath: str) -> bool:
        """备份损坏的 JSON 文件并重置
        
        Args:
            filepath: JSON 文件路径
        
        Returns:
            是否成功备份
        """
        if not os.path.exists(filepath):
            return False
        
        try:
            timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
            backup_path = f"{filepath}.bak_{timestamp}"
            shutil.copy2(filepath, backup_path)
            self._json_backup_created.append(backup_path)
            print(f"已备份损坏的文件: {filepath} -> {backup_path}")
            
            try:
                os.remove(filepath)
            except Exception:
                pass
            
            return True
        except Exception as e:
            print(f"备份文件失败: {e}")
            return False
    
    def load_history(self):
        """加载历史记录
        
        如果 JSON 文件损坏，自动备份并重置为空列表
        """
        if not os.path.exists("history.json"):
            self.history = []
            return
        
        try:
            with open("history.json", "r", encoding="utf-8") as f:
                data = json.load(f)
                self.history = [ClipboardItem.from_dict(item) for item in data]
        except json.JSONDecodeError as e:
            print(f"history.json 格式损坏: {e}")
            if self._backup_and_reset_json("history.json"):
                self.info_signal.emit(
                    f"历史记录已重置，旧数据备份在 history.json.bak_..."
                )
            self.history = []
        except Exception as e:
            print(f"加载历史记录失败: {e}")
            self.history = []
    
    def save_history(self):
        """保存历史记录"""
        try:
            with open("history.json", "w", encoding="utf-8") as f:
                json.dump([item.to_dict() for item in self.history], f, ensure_ascii=False, indent=2)
        except Exception as e:
            print(f"保存历史记录失败: {e}")
    
    def load_favorites(self):
        """加载收藏记录
        
        如果 JSON 文件损坏，自动备份并重置为空列表
        """
        if not os.path.exists("favorites.json"):
            self.favorites = []
            return
        
        try:
            with open("favorites.json", "r", encoding="utf-8") as f:
                data = json.load(f)
                self.favorites = [ClipboardItem.from_dict(item) for item in data]
        except json.JSONDecodeError as e:
            print(f"favorites.json 格式损坏: {e}")
            if self._backup_and_reset_json("favorites.json"):
                self.info_signal.emit(
                    f"收藏夹已重置，旧数据备份在 favorites.json.bak_..."
                )
            self.favorites = []
        except Exception as e:
            print(f"加载收藏记录失败: {e}")
            self.favorites = []
    
    def save_favorites(self):
        """保存收藏记录"""
        try:
            with open("favorites.json", "w", encoding="utf-8") as f:
                json.dump([item.to_dict() for item in self.favorites], f, ensure_ascii=False, indent=2)
        except Exception as e:
            print(f"保存收藏记录失败: {e}")
    
    def add_item(self, item: ClipboardItem):
        """添加新记录"""
        self.history.insert(0, item)
        if len(self.history) > self.MAX_HISTORY:
            old_item = self.history.pop()
            if old_item.image_path and os.path.exists(old_item.image_path):
                try:
                    os.remove(old_item.image_path)
                except Exception:
                    pass
        self.save_history()
    
    def remove_item(self, item_id: int, is_favorite: bool = False):
        """删除记录"""
        if is_favorite:
            self.favorites = [item for item in self.favorites if item.id != item_id]
            self.save_favorites()
        else:
            item = next((i for i in self.history if i.id == item_id), None)
            self.history = [i for i in self.history if i.id != item_id]
            self.save_history()
            if item and item.image_path and os.path.exists(item.image_path):
                try:
                    os.remove(item.image_path)
                except Exception:
                    pass
    
    def clear_all(self, is_favorite: bool = False):
        """清空所有记录"""
        if is_favorite:
            self.favorites.clear()
            self.save_favorites()
        else:
            for item in self.history:
                if item.image_path and os.path.exists(item.image_path):
                    try:
                        os.remove(item.image_path)
                    except Exception:
                        pass
            self.history.clear()
            self.save_history()
    
    def toggle_favorite(self, item: ClipboardItem) -> bool:
        """切换收藏状态，返回是否已收藏"""
        exists = any(f.id == item.id for f in self.favorites)
        if exists:
            self.favorites = [f for f in self.favorites if f.id != item.id]
            self.save_favorites()
            return False
        else:
            self.favorites.insert(0, item)
            self.save_favorites()
            return True
    
    def is_favorite(self, item_id: int) -> bool:
        """检查是否已收藏"""
        return any(f.id == item_id for f in self.favorites)
    
    def save_image_thumbnail(self, qimage: QImage) -> Tuple[Optional[str], Tuple[int, int]]:
        """保存图片缩略图，返回(路径, 原尺寸)
        
        增强的异常处理:
        - 如果目录创建失败，返回 (None, 尺寸)
        - 如果 Pillow 无法处理图片格式，返回 (None, 尺寸)
        - 调用者可以检查返回的路径是否为 None 来判断是否成功
        """
        original_size = (qimage.width(), qimage.height())
        
        if self._directory_error is not None:
            print(f"跳过图片保存: {self._directory_error}")
            return (None, original_size)
        
        try:
            buffer = BytesIO()
            qimage.save(buffer, "PNG")
            buffer.seek(0)
            
            try:
                pil_image = Image.open(buffer)
            except Exception as e:
                print(f"不支持的图片格式，无法解码: {e}")
                return (None, original_size)
            
            try:
                pil_image.thumbnail((80, 80), Image.LANCZOS)
            except Exception as e:
                print(f"图片缩略图生成失败: {e}")
                return (None, original_size)
            
            timestamp = int(time.time() * 1000000)
            image_path = os.path.join(self.IMAGES_DIR, f"img_{timestamp}.png")
            
            try:
                pil_image.save(image_path, "PNG")
            except Exception as e:
                print(f"图片保存失败: {e}")
                return (None, original_size)
            
            return (image_path, original_size)
            
        except Exception as e:
            print(f"图片处理异常: {e}")
            return (None, original_size)


class GlobalHotkey(QObject):
    """全局热键管理器 - 使用 Windows RegisterHotKey API
    
    实现说明:
    1. 使用 RegisterHotKey API 注册系统级热键，CPU 占用接近 0
    2. 通过 HotkeyNativeEventFilter 捕获 WM_HOTKEY 消息
    3. 主热键: Ctrl+`，备用热键: Ctrl+Shift+V
    4. 如果主热键被占用，自动降级到备用热键并提示用户
    """
    
    hotkey_pressed = pyqtSignal()
    hotkey_switched = pyqtSignal(str)
    
    def __init__(self, parent=None):
        super().__init__(parent)
        self._is_available = False
        self._error_message = ""
        self._registered_id: Optional[int] = None
        self._current_hotkey_name = ""
        self._native_filter: Optional[HotkeyNativeEventFilter] = None
        self._check_availability()
        
    def _check_availability(self):
        """检查热键功能是否可用"""
        global IS_WINDOWS, WINDOWS_API_AVAILABLE, RegisterHotKey
        
        if not IS_WINDOWS:
            self._error_message = f"全局热键仅支持 Windows 系统，当前系统: {platform.system()}"
            self._is_available = False
            return
        
        if not WINDOWS_API_AVAILABLE or RegisterHotKey is None:
            self._error_message = "无法加载 Windows API (RegisterHotKey)"
            self._is_available = False
            return
        
        self._is_available = True
    
    @property
    def is_available(self) -> bool:
        """返回热键功能是否可用"""
        return self._is_available
    
    @property
    def error_message(self) -> str:
        """返回不可用的原因"""
        return self._error_message
    
    @property
    def current_hotkey(self) -> str:
        """返回当前注册的热键名称"""
        return self._current_hotkey_name
    
    def _register_hotkey_internal(self, hotkey_id: int, modifiers: int, vk: int) -> bool:
        """内部方法：注册单个热键
        
        Args:
            hotkey_id: 热键标识符
            modifiers: MOD_CONTROL, MOD_SHIFT 等组合
            vk: 虚拟键码
        
        Returns:
            是否注册成功
        """
        global RegisterHotKey, MOD_NOREPEAT
        
        if RegisterHotKey is None:
            return False
        
        try:
            mods = modifiers | MOD_NOREPEAT
            result = RegisterHotKey(None, hotkey_id, mods, vk)
            return bool(result)
        except Exception:
            return False
    
    def _on_hotkey_triggered(self, hotkey_id: int):
        """热键触发回调"""
        if hotkey_id == self._registered_id:
            self.hotkey_pressed.emit()
    
    def register_hotkey(self) -> Tuple[bool, str]:
        """注册全局热键
        
        优先尝试注册 Ctrl+`，如果失败则尝试 Ctrl+Shift+V
        
        Returns:
            (是否成功注册, 当前热键名称或错误信息)
        """
        global IS_WINDOWS, WINDOWS_API_AVAILABLE, RegisterHotKey
        global MOD_CONTROL, MOD_SHIFT, VK_OEM_3, VK_V
        global HOTKEY_ID_PRIMARY, HOTKEY_ID_SECONDARY
        
        if not self._is_available:
            print(f"警告: 全局热键功能不可用 - {self._error_message}")
            print("提示: 可以通过点击系统托盘图标来显示/隐藏主窗口")
            return (False, self._error_message)
        
        try:
            self._native_filter = HotkeyNativeEventFilter()
            self._native_filter.hotkey_triggered.connect(self._on_hotkey_triggered)
            QApplication.instance().installNativeEventFilter(self._native_filter)
            
            if self._register_hotkey_internal(HOTKEY_ID_PRIMARY, MOD_CONTROL, VK_OEM_3):
                self._registered_id = HOTKEY_ID_PRIMARY
                self._current_hotkey_name = "Ctrl+`"
                return (True, self._current_hotkey_name)
            
            print("提示: 热键 Ctrl+` 被占用，尝试备用热键...")
            
            if self._register_hotkey_internal(HOTKEY_ID_SECONDARY, MOD_CONTROL | MOD_SHIFT, VK_V):
                self._registered_id = HOTKEY_ID_SECONDARY
                self._current_hotkey_name = "Ctrl+Shift+V"
                self.hotkey_switched.emit(self._current_hotkey_name)
                print(f"提示: 已切换到备用热键 {self._current_hotkey_name}")
                return (True, self._current_hotkey_name)
            
            self._error_message = "所有热键均被占用"
            self._is_available = False
            return (False, self._error_message)
            
        except Exception as e:
            self._error_message = str(e)
            self._is_available = False
            return (False, self._error_message)
    
    def stop(self):
        """注销热键"""
        global UnregisterHotKey
        
        if self._registered_id is not None and UnregisterHotKey is not None:
            try:
                UnregisterHotKey(None, self._registered_id)
            except Exception:
                pass
        
        self._registered_id = None


class ClipboardListener(QObject):
    """剪贴板监听器 - 使用 QClipboard 监听变化"""
    
    clipboard_changed = pyqtSignal(object)  # 发送 ClipboardItem
    
    def __init__(self, parent=None):
        super().__init__(parent)
        self.clipboard = QApplication.clipboard()
        self.last_text = ""
        self.last_image_hash = None
        self.history_manager = HistoryManager()
        
        # 连接剪贴板变化信号
        self.clipboard.dataChanged.connect(self.on_clipboard_changed)
    
    def on_clipboard_changed(self):
        """剪贴板内容变化时触发"""
        mime_data = self.clipboard.mimeData()
        
        # 优先处理图片
        if mime_data.hasImage():
            image = self.clipboard.image()
            if not image.isNull():
                current_hash = self._hash_image(image)
                if current_hash != self.last_image_hash:
                    self.last_image_hash = current_hash
                    self._process_image(image)
        elif mime_data.hasText():
            text = mime_data.text()
            if text and text != self.last_text:
                self.last_text = text
                self._process_text(text)
    
    def _hash_image(self, image: QImage) -> str:
        """简单的图片哈希用于去重"""
        buffer = BytesIO()
        image.save(buffer, "PNG")
        return str(hash(buffer.getvalue()))
    
    def _process_text(self, text: str):
        """处理文本内容"""
        preview = text[:200] if len(text) > 200 else text
        source = self._get_active_window_title()
        
        item = ClipboardItem(
            item_type="text",
            preview=preview,
            content=text,
            timestamp=time.time(),
            source=source
        )
        
        self.clipboard_changed.emit(item)
    
    def _process_image(self, image: QImage):
        """处理图片内容
        
        增强的异常处理:
        - 如果图片保存失败（格式不支持、目录错误等），仍然创建记录
        - 但将 preview 设置为"不支持的图片格式"
        - 图片内容本身仍然保存在内存中，可以正常复制
        """
        try:
            image_path, original_size = self.history_manager.save_image_thumbnail(image)
            source = self._get_active_window_title()
            
            if image_path is None:
                preview = "不支持的图片格式"
            else:
                preview = f"图片 {original_size[0]}×{original_size[1]}"
            
            item = ClipboardItem(
                item_type="image",
                preview=preview,
                content=image,
                timestamp=time.time(),
                source=source,
                image_path=image_path if image_path else "",
                image_size=original_size
            )
            
            self.clipboard_changed.emit(item)
        except Exception as e:
            print(f"处理图片失败: {e}")
    
    def _get_active_window_title(self) -> str:
        """获取当前激活窗口标题，提取应用名称"""
        try:
            import ctypes
            from ctypes import wintypes
            
            GetForegroundWindow = ctypes.windll.user32.GetForegroundWindow
            GetWindowTextLength = ctypes.windll.user32.GetWindowTextLengthW
            GetWindowText = ctypes.windll.user32.GetWindowTextW
            
            hwnd = GetForegroundWindow()
            length = GetWindowTextLength(hwnd)
            
            if length > 0:
                buffer = ctypes.create_unicode_buffer(length + 1)
                GetWindowText(hwnd, buffer, length + 1)
                title = buffer.value
                
                # 从标题中提取常见应用名称
                app_keywords = [
                    ("Chrome", "Google Chrome"),
                    ("Edge", "Microsoft Edge"),
                    ("VSCode", "Visual Studio Code"),
                    ("Visual Studio", "Visual Studio"),
                    ("Word", "Microsoft Word"),
                    ("Excel", "Microsoft Excel"),
                    ("PowerPoint", "PowerPoint"),
                    ("Notepad", "记事本"),
                    ("Explorer", "文件资源管理器"),
                    ("WeChat", "微信"),
                    ("QQ", "QQ"),
                    ("钉钉", "钉钉"),
                    ("WPS", "WPS Office"),
                ]
                
                for keyword, app_name in app_keywords:
                    if keyword in title or keyword.lower() in title.lower():
                        return app_name
                
                # 如果没有匹配到，返回标题前10个字符
                return title[:10] if len(title) > 10 else title
            
            return "未知"
        except Exception:
            return "未知"


class ToastNotification(QWidget):
    """自定义气泡通知 - 右下角淡入淡出
    
    增强功能:
    1. 使用 QScreen.availableGeometry 获取可用区域（避开任务栏）
    2. 多显示器环境下跟随主窗口所在屏幕
    """
    
    def __init__(self, message: str, parent=None):
        super().__init__(parent)
        self._parent_window = parent
        self.setWindowFlags(
            Qt.FramelessWindowHint |
            Qt.WindowStaysOnTopHint |
            Qt.Tool |
            Qt.NoDropShadowWindowHint
        )
        self.setAttribute(Qt.WA_TranslucentBackground)
        self.setAttribute(Qt.WA_ShowWithoutActivating)
        
        self.setFixedSize(220, 60)
        
        layout = QVBoxLayout(self)
        layout.setContentsMargins(15, 10, 15, 10)
        
        self.label = QLabel(message)
        self.label.setStyleSheet("""
            QLabel {
                color: white;
                font-size: 14px;
                font-weight: bold;
            }
        """)
        self.label.setAlignment(Qt.AlignCenter)
        self.label.setWordWrap(True)
        layout.addWidget(self.label)
        
        self.fade_in_animation = QPropertyAnimation(self, b"windowOpacity")
        self.fade_in_animation.setDuration(300)
        self.fade_in_animation.setStartValue(0.0)
        self.fade_in_animation.setEndValue(1.0)
        self.fade_in_animation.setEasingCurve(QEasingCurve.InOutQuad)
        
        self.fade_out_animation = QPropertyAnimation(self, b"windowOpacity")
        self.fade_out_animation.setDuration(500)
        self.fade_out_animation.setStartValue(1.0)
        self.fade_out_animation.setEndValue(0.0)
        self.fade_out_animation.setEasingCurve(QEasingCurve.InOutQuad)
        self.fade_out_animation.finished.connect(self.close)
        
        self.hide_timer = QTimer(self)
        self.hide_timer.setSingleShot(True)
        self.hide_timer.timeout.connect(self.start_fade_out)
    
    def _get_target_screen_geometry(self) -> QRect:
        """获取目标屏幕的可用几何区域
        
        策略:
        1. 如果有父窗口，使用父窗口所在的屏幕
        2. 否则使用主屏幕
        3. 使用 availableGeometry 而不是 geometry，以避开任务栏
        """
        app = QApplication.instance()
        
        if self._parent_window is not None:
            try:
                screen = app.screenAt(self._parent_window.pos())
                if screen:
                    return screen.availableGeometry()
            except Exception:
                pass
        
        primary_screen = app.primaryScreen()
        if primary_screen:
            return primary_screen.availableGeometry()
        
        return QRect(0, 0, 1920, 1080)
    
    def show_toast(self):
        """显示通知
        
        定位策略:
        - 右下角，距离边缘 10px
        - 使用 availableGeometry 确保不超出屏幕或被任务栏遮挡
        - 多显示器下跟随主窗口
        """
        screen_geom = self._get_target_screen_geometry()
        
        margin = 10
        x = screen_geom.right() - self.width() - margin
        y = screen_geom.bottom() - self.height() - margin
        
        x = max(screen_geom.left(), x)
        y = max(screen_geom.top(), y)
        
        self.move(x, y)
        self.show()
        self.fade_in_animation.start()
        self.hide_timer.start(2000)
    
    def start_fade_out(self):
        """开始淡出"""
        self.fade_out_animation.start()
    
    def paintEvent(self, event):
        """绘制圆角背景"""
        painter = QPainter(self)
        painter.setRenderHint(QPainter.Antialiasing)
        
        painter.setPen(Qt.NoPen)
        painter.setBrush(QBrush(QColor(60, 60, 60, 230)))
        painter.drawRoundedRect(self.rect(), 10, 10)


class TitleBar(QWidget):
    """自定义标题栏 - 40px 高，深灰色 #333
    
    功能:
    1. 左侧显示"剪贴板历史"白色文字
    2. 右侧显示最小化和关闭按钮
    3. 支持鼠标拖拽移动窗口
    4. 顶部两个圆角（与主窗口整体圆角匹配）
    """
    
    minimize_clicked = pyqtSignal()
    close_clicked = pyqtSignal()
    
    def __init__(self, parent=None):
        super().__init__(parent)
        self.setFixedHeight(40)
        self._drag_position = None
        self._is_dragging = False
        self._init_ui()
    
    def _init_ui(self):
        self.setStyleSheet("""
            TitleBar {
                background-color: #333333;
                border-top-left-radius: 12px;
                border-top-right-radius: 12px;
                border-bottom-left-radius: 0px;
                border-bottom-right-radius: 0px;
            }
        """)
        
        layout = QHBoxLayout(self)
        layout.setContentsMargins(15, 0, 10, 0)
        layout.setSpacing(8)
        
        title_label = QLabel("剪贴板历史")
        title_label.setStyleSheet("""
            QLabel {
                color: white;
                font-size: 15px;
                font-weight: bold;
                background: transparent;
            }
        """)
        layout.addWidget(title_label)
        
        layout.addStretch()
        
        minimize_btn = QPushButton("—")
        minimize_btn.setFixedSize(30, 30)
        minimize_btn.setCursor(Qt.PointingHandCursor)
        minimize_btn.setStyleSheet("""
            QPushButton {
                background-color: transparent;
                border: none;
                border-radius: 15px;
                font-size: 18px;
                color: #aaaaaa;
                font-weight: bold;
            }
            QPushButton:hover {
                background-color: #555555;
                color: white;
            }
        """)
        minimize_btn.clicked.connect(self.minimize_clicked)
        layout.addWidget(minimize_btn)
        
        close_btn = QPushButton("×")
        close_btn.setFixedSize(30, 30)
        close_btn.setCursor(Qt.PointingHandCursor)
        close_btn.setStyleSheet("""
            QPushButton {
                background-color: transparent;
                border: none;
                border-radius: 15px;
                font-size: 20px;
                color: #aaaaaa;
                font-weight: bold;
            }
            QPushButton:hover {
                background-color: #ff5f57;
                color: white;
            }
        """)
        close_btn.clicked.connect(self.close_clicked)
        layout.addWidget(close_btn)
    
    def mousePressEvent(self, event):
        """鼠标按下 - 开始拖动"""
        if event.button() == Qt.LeftButton:
            self._is_dragging = True
            main_window = self._get_main_window()
            if main_window:
                self._drag_position = event.globalPos() - main_window.frameGeometry().topLeft()
            event.accept()
    
    def mouseMoveEvent(self, event):
        """鼠标移动 - 拖动窗口"""
        if self._is_dragging and event.buttons() == Qt.LeftButton and self._drag_position:
            main_window = self._get_main_window()
            if main_window:
                main_window.move(event.globalPos() - self._drag_position)
            event.accept()
    
    def mouseReleaseEvent(self, event):
        """鼠标释放 - 结束拖动"""
        self._is_dragging = False
        self._drag_position = None
    
    def _get_main_window(self) -> Optional[QMainWindow]:
        """获取主窗口引用"""
        parent = self.parent()
        while parent:
            if isinstance(parent, QMainWindow):
                return parent
            parent = parent.parent()
        return None


class HistoryListWidgetItem(QWidget):
    """历史列表项自定义控件"""
    
    def __init__(self, item: ClipboardItem, is_favorite: bool = False, parent=None):
        super().__init__(parent)
        self.item = item
        self.is_favorite = is_favorite
        self.setMinimumHeight(60)
        self.setMaximumHeight(80)
        self._init_ui()
    
    def _init_ui(self):
        layout = QHBoxLayout(self)
        layout.setContentsMargins(10, 8, 10, 8)
        layout.setSpacing(10)
        
        # 类型图标
        icon_label = QLabel()
        icon_label.setFixedSize(40, 40)
        icon_label.setAlignment(Qt.AlignCenter)
        
        if self.item.item_type == "text":
            icon_label.setText("📄")
            icon_label.setStyleSheet("font-size: 24px;")
        else:
            icon_label.setText("🖼️")
            icon_label.setStyleSheet("font-size: 24px;")
        
        layout.addWidget(icon_label)
        
        # 预览内容区域
        preview_layout = QVBoxLayout()
        preview_layout.setSpacing(2)
        
        # 预览文本
        preview_text = self.item.preview[:50] if len(self.item.preview) > 50 else self.item.preview
        if self.item.item_type == "image":
            preview_text = f"图片 {self.item.image_size[0]}×{self.item.image_size[1]}"
        
        preview_label = QLabel(preview_text)
        preview_label.setStyleSheet("""
            QLabel {
                color: #333;
                font-size: 13px;
            }
        """)
        preview_label.setWordWrap(True)
        preview_layout.addWidget(preview_label)
        
        # 来源和时间
        time_str = datetime.fromtimestamp(self.item.timestamp).strftime("%H:%M:%S")
        meta_label = QLabel(f"{self.item.source} · {time_str}")
        meta_label.setStyleSheet("""
            QLabel {
                color: #888;
                font-size: 11px;
            }
        """)
        preview_layout.addWidget(meta_label)
        
        layout.addLayout(preview_layout, 1)
        
        # 收藏标记
        if self.is_favorite:
            fav_label = QLabel("⭐")
            fav_label.setStyleSheet("font-size: 16px;")
            layout.addWidget(fav_label)


class MainWindow(QMainWindow):
    """主窗口"""
    
    def __init__(self):
        super().__init__()
        self.history_manager = HistoryManager()
        self.clipboard_listener = ClipboardListener()
        self.current_tab = "all"  # 'all' or 'favorites'
        self.selected_item: Optional[ClipboardItem] = None
        self.drag_position = None
        
        self._init_ui()
        self._init_connections()
        
        # 启动后自动隐藏到托盘
        self.hide()
    
    def _init_ui(self):
        """初始化UI
        
        UI 结构:
        - shadow_container: 带阴影效果的容器
          - central_widget: 主内容区域（整体圆角 12px）
            - title_bar: 自定义标题栏（40px 高，深灰色 #333，顶部圆角）
            - content_area: 白色内容区域（底部圆角）
        """
        self.setWindowTitle("剪贴板历史管理器")
        self.setFixedSize(600, 500)
        self.setWindowFlags(
            Qt.FramelessWindowHint |
            Qt.WindowStaysOnTopHint |
            Qt.Tool
        )
        self.setAttribute(Qt.WA_TranslucentBackground)
        
        screen = QApplication.primaryScreen().geometry()
        self.move(
            (screen.width() - self.width()) // 2,
            (screen.height() - self.height()) // 2
        )
        
        self.shadow_container = QWidget(self)
        self.shadow_container.setGeometry(10, 10, 580, 480)
        
        shadow = QGraphicsDropShadowEffect(self)
        shadow.setBlurRadius(20)
        shadow.setColor(QColor(0, 0, 0, 80))
        shadow.setOffset(0, 0)
        self.shadow_container.setGraphicsEffect(shadow)
        
        self.central_widget = QWidget(self.shadow_container)
        self.central_widget.setGeometry(0, 0, 580, 480)
        self.central_widget.setStyleSheet("""
            QWidget {
                background-color: white;
                border-radius: 12px;
            }
        """)
        
        main_layout = QVBoxLayout(self.central_widget)
        main_layout.setContentsMargins(0, 0, 0, 0)
        main_layout.setSpacing(0)
        
        self.title_bar = TitleBar(self.central_widget)
        self.title_bar.minimize_clicked.connect(self.hide)
        self.title_bar.close_clicked.connect(self.hide)
        main_layout.addWidget(self.title_bar)
        
        self.content_area = QWidget()
        self.content_area.setStyleSheet("""
            QWidget {
                background-color: white;
                border-bottom-left-radius: 12px;
                border-bottom-right-radius: 12px;
                border-top-left-radius: 0px;
                border-top-right-radius: 0px;
            }
        """)
        
        content_layout = QVBoxLayout(self.content_area)
        content_layout.setContentsMargins(15, 10, 15, 15)
        content_layout.setSpacing(10)
        
        tab_layout = QHBoxLayout()
        tab_layout.setSpacing(5)
        
        self.all_tab_btn = QPushButton("全部历史")
        self.all_tab_btn.setFixedHeight(35)
        self.all_tab_btn.setStyleSheet("""
            QPushButton {
                background-color: #4A90D9;
                color: white;
                border: none;
                border-radius: 8px;
                font-size: 14px;
                padding: 0 20px;
            }
        """)
        self.all_tab_btn.clicked.connect(lambda: self._switch_tab("all"))
        tab_layout.addWidget(self.all_tab_btn)
        
        self.fav_tab_btn = QPushButton("收藏夹")
        self.fav_tab_btn.setFixedHeight(35)
        self.fav_tab_btn.setStyleSheet("""
            QPushButton {
                background-color: #f0f0f0;
                color: #666;
                border: none;
                border-radius: 8px;
                font-size: 14px;
                padding: 0 20px;
            }
            QPushButton:hover {
                background-color: #e0e0e0;
            }
        """)
        self.fav_tab_btn.clicked.connect(lambda: self._switch_tab("favorites"))
        tab_layout.addWidget(self.fav_tab_btn)
        
        tab_layout.addStretch()
        content_layout.addLayout(tab_layout)
        
        self.search_box = QLineEdit()
        self.search_box.setPlaceholderText("搜索剪贴板内容...")
        self.search_box.setFixedHeight(40)
        self.search_box.setStyleSheet("""
            QLineEdit {
                background-color: #f5f5f5;
                border: 2px solid #e0e0e0;
                border-radius: 8px;
                padding: 0 15px;
                font-size: 14px;
                color: #333;
            }
            QLineEdit:focus {
                border-color: #4A90D9;
                background-color: white;
            }
        """)
        self.search_box.textChanged.connect(self._filter_list)
        content_layout.addWidget(self.search_box)
        
        self.list_widget = QListWidget()
        self.list_widget.setStyleSheet("""
            QListWidget {
                background-color: white;
                border: 2px solid #e0e0e0;
                border-radius: 8px;
                outline: none;
            }
            QListWidget::item {
                background-color: transparent;
                border-bottom: 1px solid #f0f0f0;
            }
            QListWidget::item:selected {
                background-color: #E8F4FD;
            }
            QListWidget::item:hover {
                background-color: #F8F8F8;
            }
        """)
        self.list_widget.itemClicked.connect(self._on_item_clicked)
        self.list_widget.itemDoubleClicked.connect(self._on_item_double_clicked)
        self.list_widget.currentRowChanged.connect(self._on_selection_changed)
        content_layout.addWidget(self.list_widget)
        
        toolbar = QHBoxLayout()
        toolbar.setSpacing(8)
        
        self.fav_btn = QPushButton("⭐ 收藏")
        self.fav_btn.setFixedHeight(35)
        self.fav_btn.setStyleSheet("""
            QPushButton {
                background-color: #f0f0f0;
                color: #333;
                border: none;
                border-radius: 8px;
                font-size: 13px;
                padding: 0 15px;
            }
            QPushButton:hover {
                background-color: #e0e0e0;
            }
            QPushButton:disabled {
                color: #aaa;
            }
        """)
        self.fav_btn.clicked.connect(self._toggle_favorite)
        self.fav_btn.setEnabled(False)
        toolbar.addWidget(self.fav_btn)
        
        self.delete_btn = QPushButton("🗑️ 删除")
        self.delete_btn.setFixedHeight(35)
        self.delete_btn.setStyleSheet("""
            QPushButton {
                background-color: #f0f0f0;
                color: #333;
                border: none;
                border-radius: 8px;
                font-size: 13px;
                padding: 0 15px;
            }
            QPushButton:hover {
                background-color: #e0e0e0;
            }
            QPushButton:disabled {
                color: #aaa;
            }
        """)
        self.delete_btn.clicked.connect(self._delete_selected)
        self.delete_btn.setEnabled(False)
        toolbar.addWidget(self.delete_btn)
        
        self.clear_btn = QPushButton("🧹 清空")
        self.clear_btn.setFixedHeight(35)
        self.clear_btn.setStyleSheet("""
            QPushButton {
                background-color: #f0f0f0;
                color: #333;
                border: none;
                border-radius: 8px;
                font-size: 13px;
                padding: 0 15px;
            }
            QPushButton:hover {
                background-color: #e0e0e0;
            }
        """)
        self.clear_btn.clicked.connect(self._clear_all)
        toolbar.addWidget(self.clear_btn)
        
        self.export_btn = QPushButton("📤 导出")
        self.export_btn.setFixedHeight(35)
        self.export_btn.setStyleSheet("""
            QPushButton {
                background-color: #4A90D9;
                color: white;
                border: none;
                border-radius: 8px;
                font-size: 13px;
                padding: 0 15px;
            }
            QPushButton:hover {
                background-color: #3A80C9;
            }
        """)
        self.export_btn.clicked.connect(self._export_to_txt)
        toolbar.addWidget(self.export_btn)
        
        toolbar.addStretch()
        content_layout.addLayout(toolbar)
        
        main_layout.addWidget(self.content_area, 1)
        
        self._refresh_list()
    
    def _init_connections(self):
        """初始化信号连接"""
        # 剪贴板变化
        self.clipboard_listener.clipboard_changed.connect(self._on_clipboard_changed)
    
    def _switch_tab(self, tab: str):
        """切换标签页"""
        self.current_tab = tab
        self.search_box.clear()
        
        if tab == "all":
            self.all_tab_btn.setStyleSheet("""
                QPushButton {
                    background-color: #4A90D9;
                    color: white;
                    border: none;
                    border-radius: 8px;
                    font-size: 14px;
                    padding: 0 20px;
                }
            """)
            self.fav_tab_btn.setStyleSheet("""
                QPushButton {
                    background-color: #f0f0f0;
                    color: #666;
                    border: none;
                    border-radius: 8px;
                    font-size: 14px;
                    padding: 0 20px;
                }
                QPushButton:hover {
                    background-color: #e0e0e0;
                }
            """)
        else:
            self.all_tab_btn.setStyleSheet("""
                QPushButton {
                    background-color: #f0f0f0;
                    color: #666;
                    border: none;
                    border-radius: 8px;
                    font-size: 14px;
                    padding: 0 20px;
                }
                QPushButton:hover {
                    background-color: #e0e0e0;
                }
            """)
            self.fav_tab_btn.setStyleSheet("""
                QPushButton {
                    background-color: #4A90D9;
                    color: white;
                    border: none;
                    border-radius: 8px;
                    font-size: 14px;
                    padding: 0 20px;
                }
            """)
        
        self._refresh_list()
    
    def _refresh_list(self):
        """刷新列表"""
        self.list_widget.clear()
        self.selected_item = None
        self.fav_btn.setEnabled(False)
        self.delete_btn.setEnabled(False)
        
        items = self.history_manager.favorites if self.current_tab == "favorites" else self.history_manager.history
        
        for item in items:
            list_item = QListWidgetItem(self.list_widget)
            list_item.setData(Qt.UserRole, item.id)
            
            is_fav = self.history_manager.is_favorite(item.id)
            widget = HistoryListWidgetItem(item, is_fav)
            list_item.setSizeHint(widget.sizeHint())
            self.list_widget.setItemWidget(list_item, widget)
    
    def _filter_list(self, text: str):
        """过滤列表"""
        items = self.history_manager.favorites if self.current_tab == "favorites" else self.history_manager.history
        
        self.list_widget.clear()
        search_text = text.lower()
        
        for item in items:
            if search_text in item.preview.lower() or search_text in item.source.lower():
                list_item = QListWidgetItem(self.list_widget)
                list_item.setData(Qt.UserRole, item.id)
                
                is_fav = self.history_manager.is_favorite(item.id)
                widget = HistoryListWidgetItem(item, is_fav)
                list_item.setSizeHint(widget.sizeHint())
                self.list_widget.setItemWidget(list_item, widget)
    
    def _get_item_by_id(self, item_id: int) -> Optional[ClipboardItem]:
        """根据ID获取记录"""
        items = self.history_manager.favorites if self.current_tab == "favorites" else self.history_manager.history
        return next((item for item in items if item.id == item_id), None)
    
    def _on_item_clicked(self, list_item: QListWidgetItem):
        """单击列表项"""
        item_id = list_item.data(Qt.UserRole)
        item = self._get_item_by_id(item_id)
        if item:
            self._copy_to_clipboard(item)
            self.hide()
            self._show_toast("已复制")
    
    def _on_item_double_clicked(self, list_item: QListWidgetItem):
        """双击列表项"""
        self._on_item_clicked(list_item)
    
    def _on_selection_changed(self, row: int):
        """选中项变化"""
        if row >= 0:
            list_item = self.list_widget.item(row)
            item_id = list_item.data(Qt.UserRole)
            self.selected_item = self._get_item_by_id(item_id)
            self.fav_btn.setEnabled(True)
            self.delete_btn.setEnabled(True)
            
            # 更新收藏按钮文字
            if self.selected_item:
                is_fav = self.history_manager.is_favorite(self.selected_item.id)
                self.fav_btn.setText("⭐ 取消收藏" if is_fav else "⭐ 收藏")
        else:
            self.selected_item = None
            self.fav_btn.setEnabled(False)
            self.delete_btn.setEnabled(False)
    
    def _copy_to_clipboard(self, item: ClipboardItem):
        """复制到剪贴板"""
        clipboard = QApplication.clipboard()
        
        if item.item_type == "text":
            clipboard.setText(item.content)
        else:
            # 图片需要从原数据复制
            if isinstance(item.content, QImage):
                clipboard.setImage(item.content)
    
    def _toggle_favorite(self):
        """切换收藏状态"""
        if self.selected_item:
            is_fav = self.history_manager.toggle_favorite(self.selected_item)
            self.fav_btn.setText("⭐ 取消收藏" if is_fav else "⭐ 收藏")
            self._show_toast("已取消收藏" if not is_fav else "已收藏")
            
            # 如果在收藏标签页，刷新列表
            if self.current_tab == "favorites" and not is_fav:
                self._refresh_list()
    
    def _delete_selected(self):
        """删除选中项"""
        if self.selected_item:
            reply = QMessageBox.question(
                self, "确认删除",
                f"确定要删除这条记录吗？",
                QMessageBox.Yes | QMessageBox.No,
                QMessageBox.No
            )
            
            if reply == QMessageBox.Yes:
                is_fav = self.current_tab == "favorites"
                self.history_manager.remove_item(self.selected_item.id, is_fav)
                self._refresh_list()
                self._show_toast("已删除")
    
    def _clear_all(self):
        """清空所有"""
        reply = QMessageBox.question(
            self, "确认清空",
            f"确定要清空{'收藏夹' if self.current_tab == 'favorites' else '全部历史'}吗？",
            QMessageBox.Yes | QMessageBox.No,
            QMessageBox.No
        )
        
        if reply == QMessageBox.Yes:
            is_fav = self.current_tab == "favorites"
            self.history_manager.clear_all(is_fav)
            self._refresh_list()
            self._show_toast("已清空")
    
    def _export_to_txt(self):
        """导出文本记录到TXT"""
        file_path, _ = QFileDialog.getSaveFileName(
            self, "导出文本记录",
            f"clipboard_history_{datetime.now().strftime('%Y%m%d_%H%M%S')}.txt",
            "文本文件 (*.txt)"
        )
        
        if file_path:
            try:
                items = self.history_manager.favorites if self.current_tab == "favorites" else self.history_manager.history
                text_items = [item for item in items if item.item_type == "text"]
                
                with open(file_path, "w", encoding="utf-8") as f:
                    f.write("=" * 60 + "\n")
                    f.write(f"剪贴板历史导出 - {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}\n")
                    f.write("=" * 60 + "\n\n")
                    
                    for i, item in enumerate(text_items, 1):
                        time_str = datetime.fromtimestamp(item.timestamp).strftime('%Y-%m-%d %H:%M:%S')
                        f.write(f"--- 记录 {i} [{item.source}] [{time_str}] ---\n")
                        f.write(item.content)
                        f.write("\n\n")
                
                self._show_toast("导出成功")
            except Exception as e:
                self._show_toast(f"导出失败: {str(e)}")
    
    def _on_clipboard_changed(self, item: ClipboardItem):
        """剪贴板变化回调"""
        self.history_manager.add_item(item)
        if self.current_tab == "all":
            self._refresh_list()
    
    def _show_toast(self, message: str):
        """显示气泡通知"""
        self.toast = ToastNotification(message, self)
        self.toast.show_toast()
    
    def toggle_visibility(self):
        """切换窗口显示/隐藏"""
        if self.isVisible():
            self.hide()
        else:
            self.show()
            self.raise_()
            self.activateWindow()
            self.search_box.setFocus()
            self.search_box.selectAll()
    
    def keyPressEvent(self, event):
        """键盘事件"""
        if event.key() == Qt.Key_Escape:
            self.hide()
        else:
            super().keyPressEvent(event)
    
    def mousePressEvent(self, event):
        """鼠标按下事件 - 用于拖动窗口"""
        if event.button() == Qt.LeftButton:
            # 检查是否点击在标题栏区域
            if event.y() < 60:
                self.drag_position = event.globalPos() - self.frameGeometry().topLeft()
                event.accept()
    
    def mouseMoveEvent(self, event):
        """鼠标移动事件 - 拖动窗口"""
        if event.buttons() == Qt.LeftButton and self.drag_position:
            self.move(event.globalPos() - self.drag_position)
            event.accept()
    
    def mouseReleaseEvent(self, event):
        """鼠标释放事件"""
        self.drag_position = None


class TrayIcon(QSystemTrayIcon):
    """系统托盘图标"""
    
    def __init__(self, main_window: MainWindow, parent=None):
        super().__init__(parent)
        self.main_window = main_window
        
        # 创建托盘图标（代码绘制）
        self._create_icon()
        
        # 创建菜单
        self._create_menu()
        
        # 连接信号
        self.activated.connect(self._on_activated)
    
    def _create_icon(self):
        """创建托盘图标 - 代码绘制"""
        pixmap = QPixmap(64, 64)
        pixmap.fill(Qt.transparent)
        
        painter = QPainter(pixmap)
        painter.setRenderHint(QPainter.Antialiasing)
        
        # 白色背景
        painter.setBrush(QBrush(QColor(255, 255, 255)))
        painter.setPen(Qt.NoPen)
        painter.drawRoundedRect(2, 2, 60, 60, 8, 8)
        
        # 灰色边框
        painter.setPen(QPen(QColor(150, 150, 150), 2))
        painter.setBrush(Qt.NoBrush)
        painter.drawRoundedRect(2, 2, 60, 60, 8, 8)
        
        # 绘制剪贴板图标
        # 夹板
        painter.setBrush(QBrush(QColor(100, 100, 100)))
        painter.setPen(Qt.NoPen)
        painter.drawRoundedRect(15, 8, 34, 10, 3, 3)
        
        # 纸张
        painter.setBrush(QBrush(QColor(240, 240, 240)))
        painter.setPen(QPen(QColor(180, 180, 180), 1))
        painter.drawRect(18, 18, 28, 38)
        
        # 纸张线条
        painter.setPen(QPen(QColor(200, 200, 200), 1))
        painter.drawLine(22, 26, 42, 26)
        painter.drawLine(22, 32, 42, 32)
        painter.drawLine(22, 38, 42, 38)
        painter.drawLine(22, 44, 38, 44)
        
        painter.end()
        
        # 缩放到系统托盘合适的大小
        scaled_pixmap = pixmap.scaled(32, 32, Qt.KeepAspectRatio, Qt.SmoothTransformation)
        self.setIcon(QIcon(scaled_pixmap))
        self.setToolTip("剪贴板历史管理器")
    
    def _create_menu(self):
        """创建托盘菜单"""
        menu = QMenu()
        
        show_action = QAction("显示主窗口", menu)
        show_action.triggered.connect(self.main_window.toggle_visibility)
        menu.addAction(show_action)
        
        menu.addSeparator()
        
        quit_action = QAction("退出", menu)
        quit_action.triggered.connect(self._quit)
        menu.addAction(quit_action)
        
        self.setContextMenu(menu)
    
    def _on_activated(self, reason):
        """托盘图标激活"""
        if reason == QSystemTrayIcon.Trigger:  # 左键单击
            self.main_window.toggle_visibility()
    
    def _quit(self):
        """退出程序"""
        self.main_window.hide()
        QApplication.quit()


class ClipboardHistoryApp:
    """应用程序主类"""
    
    def __init__(self):
        self.app = QApplication(sys.argv)
        self.app.setQuitOnLastWindowClosed(False)
        
        self.main_window = MainWindow()
        
        self.tray_icon = TrayIcon(self.main_window)
        self.tray_icon.show()
        
        self.hotkey = GlobalHotkey()
        self.hotkey.hotkey_pressed.connect(self.main_window.toggle_visibility)
        self.hotkey.hotkey_switched.connect(self._on_hotkey_switched)
        
        success, hotkey_name = self.hotkey.register_hotkey()
        
        self._hotkey_available = self.hotkey.is_available
        self._current_hotkey = hotkey_name if success else None
        
        self._check_directory_error()
        self._check_json_backups()
    
    def _check_directory_error(self):
        """检查图片目录是否创建失败，如果是则显示警告"""
        if self.main_window.history_manager.has_directory_error:
            QMessageBox.warning(
                self.main_window,
                "警告",
                f"{self.main_window.history_manager.directory_error_message}\n\n"
                "图片保存功能将不可用，但其他功能正常。"
            )
    
    def _check_json_backups(self):
        """检查是否有 JSON 文件被备份，如果是则显示提示"""
        backups = self.main_window.history_manager.json_backups
        if backups:
            backup_list = "\n".join([f"  - {os.path.basename(b)}" for b in backups])
            QMessageBox.information(
                self.main_window,
                "提示",
                f"检测到损坏的数据文件，已自动备份：\n{backup_list}\n\n"
                "历史记录已重置为空。"
            )
    
    def _on_hotkey_switched(self, new_hotkey: str):
        """热键切换回调 - 显示提示"""
        self._current_hotkey = new_hotkey
        QMessageBox.information(
            self.main_window,
            "热键切换",
            f"原热键 Ctrl+` 被占用，已切换为 {new_hotkey}"
        )
    
    def _get_startup_message(self) -> str:
        """获取启动提示消息"""
        if self._hotkey_available and self._current_hotkey:
            return (
                f"程序已启动\n\n"
                f"快捷键: {self._current_hotkey} 呼出主窗口\n\n"
                f"也可以点击系统托盘图标"
            )
        else:
            return (
                "程序已启动\n\n"
                "⚠️ 全局热键功能不可用\n"
                f"原因: {self.hotkey.error_message}\n\n"
                "请点击系统托盘图标显示/隐藏主窗口"
            )
    
    def _get_message_icon(self) -> int:
        """获取托盘消息图标类型"""
        if self._hotkey_available:
            return QSystemTrayIcon.Information
        else:
            return QSystemTrayIcon.Warning
    
    def run(self):
        """运行应用程序"""
        message = self._get_startup_message()
        icon = self._get_message_icon()
        
        self.tray_icon.showMessage(
            "剪贴板历史管理器",
            message,
            icon,
            5000
        )
        
        sys.exit(self.app.exec_())


if __name__ == "__main__":
    app = ClipboardHistoryApp()
    app.run()
