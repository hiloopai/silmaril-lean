module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Defs

/-! # Rename scalar opcodes without changing widths, captures or control -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive

open Silmaril.MLIR CategoryTheory

abbrev OpMap (O U : Pure.OpSignature) := ∀ {A w}, O A w → U A w

variable {O U V : Pure.OpSignature} (f : OpMap O U)

def Block.map (f : OpMap O U) : {Γ : Ctx} → {k : Kind} → Block O Γ k → Block U Γ k
  | _, _, .done t => .done t
  | _, _, .letOp op xs d => .letOp (f op) xs (d.map f)
  | _, _, .letIf t a b d => .letIf t (a.map f) (b.map f) (d.map f)
  | _, _, .letWhile a t b d => .letWhile (a.map f) (t.map f) (b.map f) (d.map f)

namespace Indexed

def Symbol.map : {a : Institution.OpArity true} → {p : Institution.Profile a Ty} → Symbol O p → Symbol U p
  | _, _, .finish k t => .finish k t
  | _, _, .call op xs k => .call (f op) xs k
  | _, _, .branch t J k => .branch t J k
  | _, _, .loop Γ S C P k => .loop Γ S C P k
  | _, _, .observe R => .observe R

/-- An actual arrow of the isolated MLIR signature category. -/
def rename : signature O ⟶ signature U := ⟨id, fun o => Symbol.map f o⟩

end Indexed
end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive
