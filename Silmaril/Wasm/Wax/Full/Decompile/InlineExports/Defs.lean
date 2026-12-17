module

public import Silmaril.Wasm.Wax.Full.Syntax.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Target.Module.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.InlineExports

/-- Any number of bare or named inline exports. Successful lowering checks
values and name collisions. Guards can generate separate export fields. -/
def Inline (attrs : List Attribute) : Prop :=
  ∀ a ∈ attrs, a.name = "export" ∧ a.guard = none

/-- Plain defined memories and explicitly typed i32 globals, in any order.
Both mutabilities and arbitrary source locations are allowed. The production
constant-expression check handles the initializer, including nonliteral forms. -/
inductive PlainField : ModuleField Loc → Prop where
  | memory {id a l attrs} (h : Inline attrs) :
      PlainField (.memory id a l none false [] attrs)
  | global {id mutable init attrs} (h : Inline attrs) :
      PlainField (.global id mutable (some .i32) init attrs)

def PlainInlineI32 (p : Module Loc) : Prop := ∀ f ∈ p, PlainField f.desc

/-- Compare global targets across the entire section, even across memory exports. -/
def GlobalOrder (es : List Target.Export) : Prop :=
  es.Pairwise fun a b => a.kind = .global → b.kind = .global → a.index ≤ b.index

end Silmaril.Wasm.Wax.Full.Decompile.InlineExports
