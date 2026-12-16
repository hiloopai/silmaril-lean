module

public import Silmaril.SSA.ResumptionModel.Closure.Thms

/-! Restrict the actual operations and reflect the laws along the subtype inclusion. -/

public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 P L X Y Z : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {K : Type*} [Infinite K] {E : Seg.NEnv 𝔸 P L} (h : WaitBound K E)

private abbrev Sub (K : Type*) (E : Seg.NEnv 𝔸 P L) (X : Type u) [Nominal 𝔸 X] :=
  {a : (Seg.segN 𝔸 E).T X // Within K E a}

private noncomputable def subRet (x : X) : Sub K E X :=
  ⟨(Seg.segN 𝔸 E).ret x, within_ret h x⟩

private noncomputable def subBind (a : Sub K E X) (f : X → Sub K E Y) : Sub K E Y :=
  ⟨(Seg.segN 𝔸 E).bind a.1 fun x => (f x).1, within_bind h a.2 fun x => (f x).2⟩

private noncomputable def subDagger (f : X → Sub K E (Y ⊕ X)) (x : X) : Sub K E Y :=
  ⟨(Seg.segN 𝔸 E).dagger (fun z => (f z).1) x, within_dagger h (fun z => (f z).2) x⟩

private theorem elim_val {A B T : Type u} {s : T → Prop}
    (f : A → Subtype s) (g : B → Subtype s) :
    (fun z => (Sum.elim f g z).1) = Sum.elim (fun x => (f x).1) (fun y => (g y).1) :=
  funext fun z => by cases z <;> rfl

noncomputable def submonad : ElgotMonad.{u,u,u} 𝔸 where
  T X _ := Sub K E X
  ret := subRet h
  bind := subBind h
  dagger := subDagger h
  Adm f := (Seg.segN 𝔸 E).Adm fun x => (f x).1
  adm_ret := (Seg.segN 𝔸 E).adm_ret
  adm_const m := (Seg.segN 𝔸 E).adm_const m.1
  adm_comp hf ht := by
    have key := (Seg.segN 𝔸 E).adm_comp hf ht
    exact key
  adm_elim hf hg := by
    rw [elim_val]
    exact (Seg.segN 𝔸 E).adm_elim hf hg
  adm_bind hf hg := (Seg.segN 𝔸 E).adm_bind hf hg
  adm_dagger hf := (Seg.segN 𝔸 E).adm_dagger hf
  ret_bind x hf := Subtype.ext ((Seg.segN 𝔸 E).ret_bind x hf)
  bind_ret m := Subtype.ext ((Seg.segN 𝔸 E).bind_ret m.1)
  bind_assoc m _ _ hf hg := Subtype.ext ((Seg.segN 𝔸 E).bind_assoc m.1 hf hg)
  dagger_fix x hf := by
    apply Subtype.ext
    simp only [subDagger, subBind, elim_val]
    exact (Seg.segN 𝔸 E).dagger_fix x hf
  dagger_nat x hf hg := by
    apply Subtype.ext
    simp only [subDagger, subBind, elim_val]
    exact (Seg.segN 𝔸 E).dagger_nat x hf hg
  dagger_codiag x hf := by
    apply Subtype.ext
    simp only [subDagger, subBind, elim_val]
    exact (Seg.segN 𝔸 E).dagger_codiag x hf
  dagger_unif hf hg ht he z := by
    apply Subtype.ext
    refine (Seg.segN 𝔸 E).dagger_unif hf hg ht ?_ z
    intro y
    have e := congrArg Subtype.val (he y)
    simp only [subBind, elim_val] at e
    exact e

noncomputable def inclusion : (submonad h).Hom (Seg.segN 𝔸 E) where
  app := Subtype.val
  adm hf := hf
  app_ret _ := rfl
  app_bind _ _ _ := rfl
  app_dagger _ _ := rfl

theorem inclusion_injective : Function.Injective ((inclusion h).app (X := X)) :=
  Subtype.val_injective

theorem inclusion_range (a : (Seg.segN 𝔸 E).T X) :
    a ∈ Set.range (inclusion h).app ↔ Within K E a := by
  exact ⟨fun ⟨x, e⟩ => e ▸ x.2, fun hx => ⟨⟨a, hx⟩, rfl⟩⟩

end Silmaril.SSA.ResumptionModel.Proofs
