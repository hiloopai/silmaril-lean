"""Render-only Silmaril badges for Linear View and disassembly graphs."""

from copy import copy

import binaryninja as bn

from .annotator import loaded_artifact


class SilmarilRenderLayer(bn.RenderLayer):
    name = "Silmaril"

    @staticmethod
    def _decorate(state, line):
        if state is None or line.address is None:
            return line
        badge = state.badge(line.address)
        if not badge:
            return line
        result = copy(line)
        result.tokens = [*line.tokens, bn.InstructionTextToken(
            bn.InstructionTextTokenType.AnnotationToken, f"  [Silmaril: {badge}]",
        )]
        return result

    def apply_to_linear_view_object(self, obj, prev, next, lines):
        result = []
        states = {}
        for line in lines:
            view = getattr(line, "view", None)
            if view is None:
                function = getattr(line, "function", None)
                block = getattr(line, "block", None)
                view = getattr(function, "view", None) or getattr(block, "view", None)
            if view is None:
                view = getattr(obj, "view", None)
            if view is None:
                result.append(line)
                continue
            if view not in states:
                states[view] = loaded_artifact(view)
            contents = self._decorate(states[view], line.contents)
            if contents is not line.contents:
                line = copy(line)
                line.contents = contents
            result.append(line)
        return result

    def apply_to_block(self, block, lines):
        view = block.view
        state = loaded_artifact(view) if view is not None else None
        return [self._decorate(state, line) for line in lines]
