module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreorder.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreorder.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Preorder.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.EnvSubst.Thms

/-! # Proofs: the open chain example -/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreorderExample

open Silmaril.Isotope.LetCase.LocallyNameless (Refinement HasType AbortSequence Tm)
open Structural.Finite.Stop.PreorderExample (Lvl Sig prim)
open Ordered.Preorder (preTheory)
open OpenExample (Γx)
open scoped LetSeq.StraightLine.Structural

set_option backward.isDefEq.respectTransparency false

local notation "U" => (Silmaril.unit : Ty Empty)
local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit
local notation "Qo" => openPreTheory (K := Unit) (P := fun _ => Lvl) (src := fun _ => U)
  (trg := fun _ => C2) (ν := String)

theorem forward_proof :
    Refinement false Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B) .nil lhs rhs C2 := by
  have step : ∀ (l₁ l₂ : Lvl), Lvl.leb l₁ l₂ = true → ∀ {m : Nat} {γ : BoundCtx (Ty Empty) m},
      Refinement false Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B) γ
        (.op (prim l₁) (.fv "x")) (.op (prim l₂) (.fv "x")) C2 :=
    fun l₁ l₂ h _ _ => .primitive (Or.inl ⟨(), l₁, l₂, .fv "x", h, rfl, rfl⟩) (.op (.fv rfl))
      (.op (.fv rfl))
  exact .let₁ (step .a .c rfl) (.case (Refinement.refl .bv) (step .b .c rfl) (step .c .c rfl))

/-- Substituting `()` for the free name sends the open theory to the closed one. -/
theorem close_subst :
    PureEnvSubst false Γx (Ctx.nil : Ctx Empty (Ty Empty)) (BoundCtx.nil : BoundCtx (Ty Empty) 0)
      BoundCtx.nil (fun _ => (.unit : Tm Empty Sig 0)) Fin.elim0 where
  free_typed {x B} h := by
    by_cases hx : x = "x"
    · subst hx
      simp [Ctx.lookup] at h
      subst h
      exact .unit
    · simp [Ctx.lookup, hx] at h
  free_pure _ := .unit
  bound_typed i := i.elim0
  bound_pure i := i.elim0

/-- The reverse fails: closing at `x = ()`, the right program may leave `c`
pending, and `c ≰ a`. -/
theorem backward_not_proof :
    ¬ Refinement false Γx (fun γ x y B => Qo γ x y B ∨ AbortSequence Γx γ x y B) .nil rhs lhs C2 := by
  intro h
  have hc := refinement_substAll false
    (R' := Ordered.caseTheory (preTheory (K := Unit) (P := fun _ => Lvl) (src := fun _ => U)
      (trg := fun _ => C2)))
    (fun s r => by
      rcases r with ⟨k, p, q, t, hpq, rfl, rfl⟩ | r
      · exact Or.inl ⟨k, p, q, _, hpq, rfl, rfl⟩
      · exact Or.inr (abortSequence_substAll false s r)) h close_subst
  have hc' : Refinement false (Ctx.nil : Ctx Empty (Ty Empty))
      (Ordered.caseTheory (preTheory (K := Unit) (P := fun _ => Lvl) (src := fun _ => U)
        (trg := fun _ => C2))) .nil
      (.let₁ (.op (prim .c) .unit) (.case (.bv 0) (.op (prim .c) .unit) (.op (prim .c) .unit)))
      (.let₁ (.op (prim .a) .unit) (.case (.bv 0) (.op (prim .b) .unit) (.op (prim .c) .unit))) C2 := by
    simpa [substAll, Tm.upSub, Tm.lift, Tm.rename] using hc
  have hle := Structural.Finite.Stop.head_le_of_refinement (k := ()) (p := Lvl.c) (q := Lvl.a)
    (Structural.Finite.Stop.Symbol.unit (Δ := .nil))
    (.case (.bv (ι := 0)) (.op (f := prim .c) .unit) (.op (f := prim .c) .unit))
    (.case (.bv (ι := 0)) (.op (f := prim .b) .unit) (.op (f := prim .c) .unit)) hc'
  exact absurd (show Lvl.leb .c .a = true from hle) (by decide)

end Silmaril.Isotope.LetCase.Syntactic.OpenPreorderExample
