module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Code
public import Silmaril.Logic.Lem.Pattern.Source.Read

/-! # Read a curried RHS before specializing its pattern layout -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered
open Elaboration (World Scope Check reject)
open Numeric.Class (Note)
open Numeric.Class.Qualified (resolution identifierAt)

variable {k : Nat} {qualified : Bool} {h : Header k qualified} {bs : List Source.Binding}
    (w : World) (notes : List Note) (s : Scope) (a : Layout h bs)

def readRHS (site : Option (Numeric.Adapter.Constrained.Site w)) (sample : h.Index)
    (i : Fin k) (j : Fin (a.rows i).length) (binders : Numeric.Source.Locals (h.plain i)) (fuel : Nat)
    (nums : Numeric.Adapter.Numerals w.frame s.visible := .absent) : Check (RHS w notes s a i j) := do
  let b := a.raw i j
  let ds := (h.spec i).needs
  let hints : Numeric.Source.Hints (resolution w notes s.visible ds) := {numeral := nums.lift sample.val}
  let t ← Numeric.Source.synthUsing hints (identifierAt w site notes s.visible ds sample.val)
    fuel (binders ++ h.initial i) b.body {result := some (a.result i)}
  let u ← Numeric.Source.requireType b.body.span (a.result i) t
  match ann : b.annotation with
  | none => return ⟨binders, fun _ e => (by rw [ann] at e; cases e), u⟩
  | some ty =>
    let ⟨z, hz⟩ ← Numeric.Source.ascribed s.visible h.params fuel ty (some (a.result i))
    if eq : z = a.result i then
      return ⟨binders, fun _ e => (by rw [ann] at e; cases e; exact eq ▸ hz), u⟩
    else reject ty.span "recursive clause annotation differs from the symbolic result"

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered
