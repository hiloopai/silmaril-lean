module

public import Silmaril.SSA.BaseInsertion.Defs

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

private theorem load_type (sp : Spec (model N) .alloc) (x : Var Γ loc) :
    Der (withAlloc sp) (HeapTypicality.effects N)
      (.reg .part anyValue (load x) (ptAny (.var x)) (Fx.one.both (Fx.detNb.both Fx.one))) := by
  refine .conseq (.exReg (A := value) (.op (Sg := withAlloc sp) (𝓔 := HeapTypicality.effects N)
    (f := .read) (F := .emp) (ε := Fx.detNb.both Fx.one) (.var (.s x)) (.var .z) ?_)) ?_
  · refine .conseq (.op (𝓔 := HeapTypicality.effects N) (Sg := withAlloc sp) (f := .free)
      (F := .emp) (ε := Fx.one) (.var (.s (.s x))) .unit ?_) ?_
    · exact .conseq (.app .stoup (.var (.s .z)) (Fx.one_le _)) (fun _ _ _ => trivial)
    · rintro γ w ⟨p, q, ⟨_, hp⟩, hq, hj⟩
      refine ⟨p, q, ⟨γ.1.2, ?_⟩, hq, hj⟩
      change p = Heap.single ((model N).val (.var (.s x)) γ.1) ((model N).val (.var .z) γ.1) at hp
      simpa only [Model.val, Model.var] using hp
  · rintro γ w ⟨v, hv⟩
    refine ⟨v, w, emp, ?_, rfl, join_emp w⟩
    change w = Heap.single ((model N).val (Γ := value :: Γ) (.var (.s x)) (γ, v))
      ((model N).val (Γ := value :: Γ) (.var .z) (γ, v))
    simpa only [Model.val, Model.var] using hv

theorem forward_type :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .part anyValue (forward (code N)) .emp Fx.none) := by
  refine .sletReg relay_type (.subEffectReg (.new (𝓔 := HeapTypicality.effects N)
    (ε := Fx.detNb.both (Fx.one.both (Fx.detNb.both Fx.one))) ?_) (Fx.le_none _))
  refine .conseq (.op (Sg := Weakening.specs N) (𝓔 := HeapTypicality.effects N)
    (f := .alloc) (F := .emp) (ε := Fx.one.both (Fx.detNb.both Fx.one)) (ptr .z) .unit ?_)
    (fun _ w hw => ⟨emp, w, rfl, hw.1, join_comm (join_emp w)⟩)
  refine .conseq (load_type alloc .z) ?_
  rintro γ w ⟨p, q, hp, rfl, hj⟩
  rw [join_func hj (join_emp p)]
  change ∃ v, p = Heap.single ((model N).val (.var .z) γ) v
  simp only [Model.val, Model.var]
  exact hp.elim (fun h => ⟨_, h⟩) (fun ⟨_, h⟩ => ⟨_, h⟩)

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
    Der (Weakening.specs N) (HeapTypicality.effects N) (.reg .part anyValue
      (RTm.specTm .emp (result N)) (.star .emp .emp) (Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.one)))) := by
  refine .exhale (𝓔 := HeapTypicality.effects N) (ε := Fx.detNb.both (Fx.none.both Fx.one)) .unit ?_ ?_
  · rintro γ w w₁ p₁ w₂ p₂ a b h₁ h₂ rfl rfl
    exact ⟨rfl, join_cancel h₁ h₂⟩
  · refine .new (𝓔 := HeapTypicality.effects N) (ε := Fx.none.both Fx.one) ?_
    refine .inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.one) ?_
    exact .conseq (.app .stoup (.var .z) (Fx.one_le _)) (fun _ _ _ => trivial)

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
