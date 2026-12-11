"""Register the GUI entry points and their setting."""

from html import escape
import json
import subprocess
import traceback

import binaryninja as bn

from .annotator import (
    annotate_views, annotation_views, clear_annotations, loaded_artifact, reset_artifact_cache,
)
from .graphs import cst_graph, layout_graph, provenance_graph
from .mapping import related_views
from .runner import LEGACY_SETTING, SETTING, run_raw
from .schema import load_document


def _error(exc, trace=None):
    if trace:
        bn.log_error(trace)
    bn.log_error(f"Silmaril: {exc}")
    bn.show_message_box("Silmaril", f"<pre>{escape(str(exc))}</pre>", icon=bn.MessageBoxIcon.ErrorIcon)


def _unexpected_trace(exc):
    if not isinstance(exc, (ValueError, OSError, subprocess.SubprocessError)):
        return traceback.format_exc()
    return None


class _LoadTask(bn.BackgroundTaskThread):
    def __init__(self, bv, load):
        super().__init__("Reading Silmaril analysis…", False)
        self.view = bv
        self.load = load

    def run(self):
        try:
            data = self.load()
        except Exception as exc:
            trace = _unexpected_trace(exc)
            bn.execute_on_main_thread(lambda error=exc: _error(error, trace))
            return

        def apply():
            try:
                with self.view.undoable_transaction():
                    if self.view.view_type == "EML":
                        from .eml_view import install_document
                        artifact = install_document(self.view, data)
                    else:
                        artifact = annotate_views(self.view, data)
                    views = ", ".join(view.view_type for view in annotation_views(self.view, artifact.format))
                bn.log_info(
                    f"Silmaril: loaded {artifact.schema} ({artifact.format}) for {artifact.path} "
                    f"on {views} (CST nodes: {len(artifact.cst_nodes)}, tokens: {len(artifact.tokens)})"
                )
            except Exception as exc:
                # Undo can restore the previous metadata after a view has been cached.
                reset_artifact_cache()
                _error(exc, _unexpected_trace(exc))

        bn.execute_on_main_thread(apply)


def _run(bv):
    try:
        bn.log_info(f"Silmaril: running parser on {bv.view_type} view")
        settings = bn.Settings()
        executable = settings.get_string(SETTING, bv)
        legacy = settings.get_string(LEGACY_SETTING, bv)
        file = bv.file
        original, raw = file.original_filename, file.raw
        _LoadTask(bv, lambda: run_raw(raw, original, executable, legacy)).start()
    except Exception as exc:
        _error(exc, _unexpected_trace(exc))


def _load(bv):
    try:
        path = bn.get_open_filename_input("Load a Silmaril JSON sidecar", "*.json")
        if path:
            _LoadTask(bv, lambda: load_document(path)).start()
    except Exception as exc:
        _error(exc, _unexpected_trace(exc))


def _show(bv):
    try:
        state = loaded_artifact(bv)
        if state is None:
            raise ValueError("Run the Silmaril parser or load a Silmaril JSON sidecar first.")
        reports = []
        artifact = state.artifact
        if artifact.cst_nodes:
            reports.append(("TBytes decomposition tree", cst_graph))
        if artifact.segments or artifact.sections or artifact.coverage or artifact.regions:
            reports.append(("Structure & file regions", layout_graph))
        if artifact.process_diagram or artifact.morphisms or artifact.theorems:
            reports.append(("Parser process diagram & provenance", provenance_graph))
        if not reports:
            reports.append(("Structure & file regions", layout_graph))
        choice = 0 if len(reports) == 1 else bn.get_choice_input(
            "Select a report", "Silmaril", [title for title, _ in reports],
        )
        if choice is not None:
            title, build = reports[choice]
            bv.show_graph_report(f"Silmaril · {title}", build(state))
    except Exception as exc:
        _error(exc, _unexpected_trace(exc))


def _clear(bv):
    try:
        with bv.undoable_transaction():
            for view in related_views(bv):
                clear_annotations(view)
    except Exception as exc:
        reset_artifact_cache()
        _error(exc, _unexpected_trace(exc))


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
    if hasattr(bn, "BinaryView"):
        from .eml_view import register_eml_view
        register_eml_view()
    if hasattr(bn, "RenderLayer"):
        from .render_layer import SilmarilRenderLayer
        SilmarilRenderLayer.register()
    else:
        bn.log_info("Silmaril: this Binary Ninja build supports tags and reports. Render Layers require Binary Ninja 5.0 or later.")
