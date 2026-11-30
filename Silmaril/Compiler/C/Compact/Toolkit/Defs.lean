module

public import Silmaril.Compiler.C.Compact.Codec
public import Silmaril.Compiler.C.Compact.Flow.Defs
public import Silmaril.Compiler.C.Compact.Layout.Codec
public import Silmaril.Compiler.C.Compact.LayoutScalar.Defs
public import Silmaril.Compiler.C.Compact.Scalar.Codec
public import Silmaril.Compiler.C.Compact.Template.Codec

/-! Runtime entry point for the compact C prototypes. Each dialect retains
its own syntax, admission rules and wire format. Import its `Thms` explicitly
when proving a semantic claim. -/
