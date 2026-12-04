"""Entry point for the Binary Ninja plugin loader."""

try:
    import binaryninja
except ModuleNotFoundError as exc:
    if exc.name != "binaryninja":
        raise
else:
    from .silmaril_bn.commands import register
    register()
