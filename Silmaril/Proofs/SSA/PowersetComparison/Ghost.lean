module

public import Silmaril.SSA.PowersetComparison.Ghost.Defs

/-! New syntax and contract proofs for Neel Krishnaswami's powerset note §5.3. -/

public section

namespace Silmaril.SSA.PowersetComparison.Logical.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset Silmaril.Relational.UB

variable {H X Y : Type} [SepAlg H] (R : X → Y → Set H)

/-- Both optional instructions have framed contracts for arbitrary predicates. -/
theorem valid : (spec R).Valid := by
  intro f p e
  cases f with
  | any =>
    rintro h hh g w j ⟨x, u⟩ hu
    change u = w at hu
    subst u
    exact ⟨h, hh, j⟩
  | test =>
    intro h hh g w j
    change Catastrophic.wp _ (Ghost.guard (R p.1 p.2) (ret ()) w)
    by_cases t : w ∈ R p.1 p.2
    · simp only [Ghost.guard, ite_eq_left t, ret, Catastrophic.wp_pure]
      exact ⟨h, ⟨hh, Ghost.possible_iff.mpr ⟨g, w, j, w, emp, t, trivial, join_emp _⟩⟩, j⟩
    · simp only [Ghost.guard, ite_eq_right t, Catastrophic.wp_bot]

/-- Saturating the test gives the proposed assume instruction with the same diamond. -/
theorem possible_up (P : Set H) : Ghost.possible (up P) = Ghost.possible P := by
  have e : star (Set.univ : Set H) Set.univ = Set.univ := by
    ext h
    exact ⟨fun _ => trivial, fun _ => ⟨h, emp, trivial, trivial, join_emp h⟩⟩
  simp only [Ghost.possible, up, Spec.star_assoc, e]

/-- The term implements the exact state-preserving relation, including
an empty set of possible targets. -/
theorem represents (x : X) : (spec R).run guess .unit x = Ghost.relate R x := by
  have g (y : Y) :
      seq (Ghost.guard (R x y) (ret ())) (fun _ => ret y) = Ghost.guard (R x y) (ret y) := by
    funext w
    by_cases h : w ∈ R x y <;> simp [seq, Ghost.guard, ret, h]
  unfold guess
  simp only [Spec.run, Spec.eval, Interp.interpL, Interp.interpP, Interp.var]
  exact congrArg (seq (Ghost.choose Y)) (funext g)

/-- Derive the assume rule with the ghost set fixed before the call. -/
theorem test_rule {Γ : Ctx sig} {L : sig.LTy} {γ : (spec R).Env Γ}
    (v : Tm sig .pure Γ (sig.esrc .test)) {r : Reg sig (.unit :: Γ) L}
    {F : Set H} {Q : Post H ((spec R).Exit L)} {b : Bool}
    (k : (spec R).Der b r (γ, .unit) .unit
      (F ∩ Ghost.possible (R ((spec R).interp.interpP v γ).1 ((spec R).interp.interpP v γ).2)) Q) :
    (spec R).Der b (.op .test v r) γ .unit F Q := by
  have e : (spec R).Der b (.op .test v r) γ .unit (star F {emp}) Q := by
    refine Spec.Der.op (C := spec R) (f := .test) (v := v) F {emp} ?_
    rintro ⟨⟩
    rw [star_emp]
    exact k
  rwa [star_emp] at e

/-- A derivable transport of loop inputs, with no extensionality rule.
The premise only uses the possible-extension test on the owned part. -/
theorem typed (P : Post H X) (Q : Post H Y)
    (h : ∀ x y, P x ∩ Ghost.possible (R x y) ⊆ Q y) :
    (spec R).Typed guess (fun _ => P) (fun _ => Q) := by
  intro γ x
  have e : (spec R).Der true guess γ x (star {emp} (P x)) Q := by
    refine Spec.Der.lam (Spec.Der.op (C := spec R) (f := .any) (v := .unit) () (P x) ?_)
    intro y
    change (spec R).Der true (L := .arr (.base true)) _ _ _ (star {emp} (P x)) Q
    rw [star_comm, star_emp]
    refine test_rule R _ ?_
    simp only [Interp.interpP, Interp.var]
    refine Spec.Der.app ?_
    simp only [Interp.interpP, Interp.var]
    exact Spec.Der.conseq (Spec.Der.stoup (C := spec R) (L := .arr (.base true)) (Q := Q)) (h x y) le_rfl
  rwa [star_comm, star_emp] at e

end Silmaril.SSA.PowersetComparison.Logical.Proofs
