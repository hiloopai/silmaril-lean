"""Register the GUI entry points and their setting."""

from html import escape
import json
import subprocess

import binaryninja as bn

from .annotator import annotate_views, clear_annotations, loaded_artifact
from .graphs import cst_graph, layout_graph, provenance_graph
from .mapping import related_views
from .runner import LEGACY_SETTING, SETTING, run_view
from .schema import load_document


def _error(exc):
    bn.log_error(f"Silmaril: {exc}")
    bn.show_message_box("Silmaril", f"<pre>{escape(str(exc))}</pre>", icon=bn.MessageBoxIcon.ErrorIcon)


class _LoadTask(bn.BackgroundTaskThread):
    def __init__(self, bv, load):
        super().__init__("Reading Silmaril analysis…", False)
        self.view = bv
        self.load = load

    def run(self):
        try:
            data = self.load()
        except (ValueError, OSError, subprocess.SubprocessError) as exc:
            bn.execute_on_main_thread(lambda error=exc: _error(error))
            return

        def apply():
            try:
                with self.view.undoable_transaction():
                    artifact = annotate_views(self.view, data)
                bn.log_info(f"Silmaril: loaded {artifact.schema} for {artifact.path}")
            except (ValueError, OSError) as exc:
                _error(exc)

        bn.execute_on_main_thread(apply)


def _run(bv):
    settings = bn.Settings()
    executable = settings.get_string(SETTING, bv)
    legacy = settings.get_string(LEGACY_SETTING, bv)
    _LoadTask(bv, lambda: run_view(bv, executable, legacy)).start()


def _load(bv):
    path = bn.get_open_filename_input("Load a Silmaril JSON sidecar", "*.json")
    if path:
        _LoadTask(bv, lambda: load_document(path)).start()


def _show(bv):
    state = loaded_artifact(bv)
    if state is None:
        _error("Run the Silmaril parser or load a Silmaril JSON sidecar first.")
        return
    reports = []
    artifact = state.artifact
    if artifact.cst_nodes:
        reports.append(("TBytes decomposition tree", cst_graph))
    if artifact.segments or artifact.sections:
        reports.append(("ELF layout and file regions", layout_graph))
    if artifact.morphisms or artifact.theorems:
        reports.append(("Parser morphisms & provenance", provenance_graph))
    if not reports:
        reports.append(("File regions and coverage", layout_graph))
    choice = 0 if len(reports) == 1 else bn.get_choice_input(
        "Select a report", "Silmaril", [title for title, _ in reports],
    )
    if choice is not None:
        title, build = reports[choice]
        bv.show_graph_report(f"Silmaril · {title}", build(state))


def _clear(bv):
    with bv.undoable_transaction():
        for view in related_views(bv):
            clear_annotations(view)


def register():
    settings = bn.Settings()
    settings.register_group("silmaril", "Silmaril")
    settings.register_setting(SETTING, json.dumps({
        "title": "Silmaril parser executable",
        "description": "Path to the compiled silmaril-parse executable.",
        "type": "string",
        "default": "",
    }))
    settings.register_setting(LEGACY_SETTING, json.dumps({
        "title": "elf-staged fallback executable",
        "description": "Path to the compiled Silmaril elf-staged executable.",
        "type": "string",
        "default": "",
    }))
    bn.PluginCommand.register(r"Silmaril\Run Silmaril Parser on Current File", "Analyze the current Raw bytes", _run)
    bn.PluginCommand.register(r"Silmaril\Load Silmaril JSON Sidecar...", "Load a Silmaril JSON document", _load)
    bn.PluginCommand.register(r"Silmaril\Show Structure / Proof FlowGraph", "Open a Silmaril graph report", _show)
    bn.PluginCommand.register(r"Silmaril\Clear Silmaril Annotations", "Clear Silmaril tags and comments", _clear)
    if hasattr(bn, "RenderLayer"):
        from .render_layer import SilmarilRenderLayer
        SilmarilRenderLayer.register()
    else:
        bn.log_info("Silmaril: this Binary Ninja build supports tags and reports. Render Layers require Binary Ninja 5.0 or later.")
