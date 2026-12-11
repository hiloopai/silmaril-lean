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

/-- Check a supplied scheme directly. This also works for a type-only
predicate list or an empty dictionary prefix. -/
def checkSpec (q : Numeric.Class.Qualified) (ns : Elaboration.Namespace) (get : Numeric.Class.Qualified.Lookup)
    (ty : Surface.Scheme) (fuel : Nat) : Check (PLift (Specifies q ns get ty)) := do
  let sig ← Numeric.Source.signatureIn ns fuel (Classes.Source.withoutClasses ty)
  let ds ← Numeric.Class.Qualified.readNeeds get q.plain (Classes.Source.predicates ty)
  if eq : sig.val = q.plain ∧ ds.val = q.needs ∧ (q.needs.map Numeric.Class.Need.key).Nodup then
    return ⟨eq.1 ▸ sig.property, eq.2.1 ▸ ds.property, eq.2.2⟩
  else reject ty.body.span "recursive declaration differs from the supplied scheme"

def checkSigned (h : Header k qualified) (site : Option (Numeric.Adapter.Constrained.Site w))
    (i : Fin k) (fuel : Nat) : Option (PLift (Signed h w notes s i)) :=
  match eq : s.familySpecs.lookup (h.name i) with
  | none => none
  | some (ns, ty) => do
    let q := h.spec i
    let ok ← (checkSpec q ns (Numeric.Class.Qualified.lookup ns notes site) ty fuel).toOption
    if frozen : s.pendingFamilies.lookup (h.name i) = some q.lower ∧
        (Numeric.Class.specifications notes).lookup (s.key (h.name i)) = some q then
      return ⟨ns, ty, site, eq, ok.down, frozen⟩
    else none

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
