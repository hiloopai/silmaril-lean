module

public import Silmaril.SSA.BaseInsertion.Defs
import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-!
# Identifying the two private pointers

Extends Neel Krishnaswami's *ssa-v2* and the imprecise allocation example in
`SSA.BaseStructure.Weakening`. We use the public closed replacement equation
and compare its specification statement with a direct fresh return.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Proofs

open Nom Ref SepAlg SSA.Std BaseStructure Weakening

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

abbrev anyValue : LTyR (model N) Γ (.arr value) := .arr value .top .one
private abbrev relay : RTm (model N) Γ (.arr value) (.lab (.arr value)) := .lam (.app .stoup (.var .z))

private theorem relay_type :
    Der (Weakening.specs N) (HeapTypicality.effects N) (.lab .part (anyValue (Γ := Γ)) relay anyValue) :=
  .lam (𝓔 := HeapTypicality.effects N) (ε := Fx.one) (.conseq (.app .stoup (.var .z) (Fx.one_le _)) (fun _ _ _ => trivial))

theorem forward_type :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .part anyValue (forward (code N)) .emp Fx.none) :=
  (BasePreservation.Endpoints.region (S := Weakening.specs N) (fun _ _ _ _ h => h.elim) (closed_equation N)).1

private abbrev freshResult := Assn.ex (((result N).ren Ren.swap).and Assn.fresh₂)

private theorem private_return :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .tot (.arr value freshResult .one) (direct N) .emp (Fx.detNb.both Fx.one)) := by
  refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ?_
  refine .conseq (.app .stoup (ptr .z) (Fx.one_le _)) ?_
  rintro ⟨γ, a⟩ w ⟨he, hf⟩
  exact ⟨a, ⟨rfl, he⟩, hf⟩

theorem direct_type :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .part anyValue (direct N) .emp (Fx.detNb.both Fx.one)) :=
  .narrowReg (.forgetReg private_return) (.arr (fun _ _ _ => trivial) (Fx.le_refl _))

private theorem statement :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .part anyValue (RTm.specTm .emp (result N)) (.star .emp .emp) Fx.none) := by
  rw [Std.star_emp]
  exact (BasePreservation.Endpoints.region (S := Weakening.specs N) (fun _ _ _ _ h => h.elim) (closed_equation N)).2

private theorem direct_replace :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqReg anyValue (forward (direct N)) (RTm.specTm .emp (result N)) .emp) := by
  have d := Der.sletReg relay_type (direct_type (N := N))
  have h := Der.replace (F := .emp) (Q := result N) (RTm.exit (.var .z)) private_return
    ⟨trivial, trivial⟩ (fun _ _ ha _ hb => ha.trans hb.symm)
    ⟨fun _ _ _ _ _ h k => h.2.trans k.2.symm, fun _ _ _ _ _ _ _ _ _ _ h k => h.1.trans k.1.symm⟩
    (fun a => ⟨a, rfl⟩) (.conseq d (by rw [Std.star_emp]; exact fun _ _ h => h)) statement
  rw [Std.star_emp] at h
  exact h

theorem pointer_eq :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqReg anyValue (forward (code N)) (direct N) .emp) := by
  have d := Der.sletReg relay_type (direct_type (N := N))
  have h : Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .part anyValue (.app (relay (Γ := [loc])) (ptr .z)) (.and .emp .fresh) Fx.one) :=
    .conseq (.app relay_type (ptr .z) (Fx.one_le _)) (fun _ _ _ => trivial)
  have eq := Der.stoupBetaReg d (.new (𝓔 := HeapTypicality.effects N) (ε := Fx.one) h)
  refine .transReg (closed_equation N) (.transReg (.symmReg direct_replace) (.transReg eq (.congNew ?_)))
  have t : Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .part (anyValue (Γ := [loc])) (.app .stoup (ptr .z)) (.and .emp .fresh) Fx.one) :=
    .conseq (.app .stoup (ptr .z) (Fx.one_le _)) (fun _ _ _ => trivial)
  have eq := Der.arrBeta (ε' := Fx.one) (𝓔 := HeapTypicality.effects N) h
    (by simpa only [RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Tm.up_pure] using t)
  change Der (Weakening.specs N) (HeapTypicality.effects N) (.eqReg (anyValue (Γ := [loc]))
    (.app relay (ptr .z)) (.app .stoup (ptr .z)) (.and .emp .fresh))
  simpa only [relay, RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Tm.up_pure] using eq

end SSA.BaseInsertion.Proofs
