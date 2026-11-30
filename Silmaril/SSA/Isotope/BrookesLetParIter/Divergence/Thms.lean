module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Defs
public import Silmaril.Semantics.Brookes.Divergence.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Interpretation

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

theorem instruction_completed (op : Instr) (a : value (instrSrc op)) :
    (instruction op a).completed = eval op a :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.instruction_completed op a

/-- The finite projection agrees with the existing typed feedback operation. -/
theorem completed_evalIter {A B : SCType} (seed : Round Store (value A))
    (body : value A → Round Store (value (coprod B A))) :
    ((evalIter (A := A) (B := B) seed body).completed none) =
      Parallel.evalIter (A := A) (B := B) seed.completed (fun x => (body x).completed) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.completed_evalIter seed body

/-- Agreement for the actual iteration typing derivation, given checked
one-round presentations of its seed and body at this environment. -/
theorem completed_denote_iter {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
    {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {b : LetParIter.Tm ν Instr (n + 1)}
    {A B : SCType} (ha : Parallel.Derivation Instr Γ β a A)
    (hb : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (γ : CtxDen Γ) (ρ : BoundDen β)
    (seed : Round Store (value A)) (body : value A → Round Store (value (coprod B A)))
    (hseed : seed.completed = LetParIter.denote (ε := Bool) pairing ha γ ρ)
    (hbody : ∀ x, (body x).completed = LetParIter.denote (ε := Bool) pairing hb γ (ρ, x)) :
    ((evalIter (A := A) (B := B) seed body).completed none) =
      LetParIter.denote (ε := Bool) pairing (.iter (h := rfl) ha hb) γ ρ := by
  rw [completed_evalIter]
  exact congrArg₂ (Parallel.evalIter (A := A) (B := B)) hseed (funext hbody)

/-- Agreement for the actual parallel typing derivation, given finite agreement
for both branch machines at the same environment. -/
theorem completed_denote_par {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
    {β : BoundCtx SCType n} {a b : LetParIter.Tm ν Instr n} {A B : SCType}
    (ha : Parallel.Derivation Instr Γ β a A) (hb : Parallel.Derivation Instr Γ β b B)
    (γ : CtxDen Γ) (ρ : BoundDen β) {X Y : Type*}
    (left : Machine Store X (value A)) (right : Machine Store Y (value B)) (x : X) (y : Y)
    (hleft : left.completed x = LetParIter.denote (ε := Bool) pairing ha γ ρ)
    (hright : right.completed y = LetParIter.denote (ε := Bool) pairing hb γ ρ) :
    (left.parallel right).completed (x, y) =
      LetParIter.denote (ε := Bool) pairing (.par ha hb) γ ρ :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.completed_denote_par
    ha hb γ ρ left right x y hleft hright

end Silmaril.Isotope.BrookesLetParIter.Divergence
