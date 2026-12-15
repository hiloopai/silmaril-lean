module

public import Silmaril.SSA.Krishnaswami.Cat.FreydToIndexed.Thms
public import Silmaril.SSA.Krishnaswami.Cat.IndexedToFreyd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/FreydEquiv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

theorem Freyd.proof_ext_heq {F G : Freyd.{w} V} (hHom : F.Hom = G.Hom)
    (hcomp : HEq (@F.comp) (@G.comp)) (hJ : HEq (@F.J) (@G.J))
    (hact : HEq (@F.act) (@G.act)) (hcopair : HEq (@F.copair) (@G.copair)) : F = G := by
  cases F
  cases G
  dsimp only at hHom hcomp hJ hact hcopair
  subst hHom
  cases hcomp
  cases hJ
  cases hact
  cases hcopair
  rfl

theorem IndexedFreyd.proof_ext_heq {K L : IndexedFreyd.{w} V} (hHom : K.Hom = L.Hom)
    (hreidx : HEq (@K.reidx) (@L.reidx)) (hpure : HEq (@K.pure) (@L.pure))
    (hbind : HEq (@K.bind) (@L.bind)) (hcase : HEq (@K.case) (@L.case))
    (habort : HEq (@K.abort) (@L.abort)) : K = L := by
  cases K
  cases L
  dsimp only at hHom hreidx hpure hbind hcase habort
  subst hHom
  cases hreidx
  cases hpure
  cases hbind
  cases hcase
  cases habort
  rfl

theorem ElgotFreyd.proof_ext_heq {F G : ElgotFreyd.{w} V} (h : F.toFreyd = G.toFreyd)
    (hdagger : HEq (@F.dagger) (@G.dagger)) : F = G := by
  cases F
  cases G
  dsimp only at h hdagger
  subst h
  cases hdagger
  rfl

theorem IndexedElgotFreyd.proof_ext_heq {K L : IndexedElgotFreyd.{w} V}
    (h : K.toIndexedFreyd = L.toIndexedFreyd) (hiter : HEq (@K.iter) (@L.iter)) : K = L := by
  cases K
  cases L
  dsimp only at h hiter
  subst h
  cases hiter
  rfl

namespace Freyd

variable (F : Freyd.{w} V) {Δ A B C : V}

theorem proof_toIndexed_toFreyd_comp (f : F.Hom A B) (g : F.Hom B C) :
    F.toIndexed.toFreyd.comp f g = F.comp f g :=
  (F.comp_eq_bind f g).symm

theorem proof_toIndexed_toFreyd_act (Δ : V) (f : F.Hom A B) :
    F.toIndexed.toFreyd.act Δ f = F.act Δ f :=
  (F.act_eq_bind Δ f).symm

theorem proof_toIndexed_toFreyd_copair (f : F.Hom A C) (g : F.Hom B C) :
    F.toIndexed.toFreyd.copair f g = F.copair f g := by
  apply F.copair_ext
  · exact ((F.toIndexed.pure_comp _ _).symm.trans (F.toIndexed.inl_copair f g)).trans
      (F.inl_copair f g).symm
  · exact ((F.toIndexed.pure_comp _ _).symm.trans (F.toIndexed.inr_copair f g)).trans
      (F.inr_copair f g).symm

theorem proof_toIndexed_toFreyd : F.toIndexed.toFreyd = F := by
  refine Freyd.proof_ext_heq rfl (heq_of_eq ?_) HEq.rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · funext A B C f g
    exact F.proof_toIndexed_toFreyd_comp f g
  · funext Δ A B f
    exact F.proof_toIndexed_toFreyd_act Δ f
  · funext A B C f g
    exact F.proof_toIndexed_toFreyd_copair f g

end Freyd

namespace IndexedFreyd

variable (K : IndexedFreyd.{w} V) {Δ Δ' A B C : V}

theorem proof_toFreyd_toIndexed_reidx (u : Δ' ⟶ Δ) (f : K.Hom Δ A) :
    K.toFreyd.toIndexed.reidx u f = K.reidx u f :=
  K.pure_comp u f

theorem proof_toFreyd_toIndexed_bind (f : K.Hom Δ A) (g : K.Hom (Δ ⊗ A) B) :
    K.toFreyd.toIndexed.bind f g = K.bind f g := by
  change K.comp (K.pure (lift (𝟙 Δ) (𝟙 Δ))) (K.comp (K.act Δ f) g) = K.bind f g
  rw [K.pure_comp, K.act_comp_eq_bind, K.reidx_bind, reidx_reidx, reidx_reidx, lift_snd,
    ← comp_whiskerRight, lift_fst, id_whiskerRight, K.reidx_id, K.reidx_id]

theorem proof_toFreyd_toIndexed_case (g₁ : K.Hom (Δ ⊗ A) C) (g₂ : K.Hom (Δ ⊗ B) C) :
    K.toFreyd.toIndexed.case g₁ g₂ = K.case g₁ g₂ := by
  change K.comp (K.pure (Distributive.distl Δ A B)) (K.copair g₁ g₂) = K.case g₁ g₂
  rw [K.pure_comp]
  apply K.case_ext
  · rw [reidx_reidx, Distributive.whiskerLeft_inl_distl, K.inl_case, ← K.pure_comp,
      K.inl_copair]
  · rw [reidx_reidx, Distributive.whiskerLeft_inr_distl, K.inr_case, ← K.pure_comp,
      K.inr_copair]

theorem proof_toFreyd_toIndexed_abort :
    (K.toFreyd.toIndexed.abort : K.Hom (Δ ⊗ 𝟘_ V) C) = K.abort :=
  K.abort_ext _ _

theorem proof_toFreyd_toIndexed : K.toFreyd.toIndexed = K := by
  refine IndexedFreyd.proof_ext_heq rfl (heq_of_eq ?_) HEq.rfl (heq_of_eq ?_) (heq_of_eq ?_)
    (heq_of_eq ?_)
  · funext Δ' Δ A u f
    exact K.proof_toFreyd_toIndexed_reidx u f
  · funext Δ A B f g
    exact K.proof_toFreyd_toIndexed_bind f g
  · funext Δ A B C g₁ g₂
    exact K.proof_toFreyd_toIndexed_case g₁ g₂
  · funext Δ C
    exact K.proof_toFreyd_toIndexed_abort

end IndexedFreyd

namespace ElgotFreyd

open Distributive (inl inr desc)

variable (F : ElgotFreyd.{w} V) {A B : V}

theorem proof_hat_reidx_snd_comp (f : F.Hom A (B ⊕ₒ A)) :
    F.comp (F.hat (F.reidx (snd (𝟙_ V) A) f))
        (F.J (desc (inl B A) (snd (𝟙_ V) A ≫ inr B A))) =
      F.comp (F.J (snd (𝟙_ V) A)) f := by
  have e : Distributive.case
      (snd ((𝟙_ V) ⊗ A) B ≫ inl B ((𝟙_ V) ⊗ A) ≫ desc (inl B A) (snd (𝟙_ V) A ≫ inr B A))
      (fst (𝟙_ V) A ▷ A ≫ inr B ((𝟙_ V) ⊗ A) ≫ desc (inl B A) (snd (𝟙_ V) A ≫ inr B A)) =
      snd ((𝟙_ V) ⊗ A) (B ⊕ₒ A) := by
    apply Distributive.case_ext <;> simp
  rw [F.hat_J, e, F.bind_J_snd]
  rfl

theorem proof_toIndexed_toElgotFreyd_dagger (f : F.Hom A (B ⊕ₒ A)) :
    F.toIndexed.toElgotFreyd.dagger f = F.dagger f := by
  change F.comp (F.J (lift (toUnit A) (𝟙 A))) (F.dagger (F.hat (F.reidx (snd (𝟙_ V) A) f))) =
    F.dagger f
  rw [F.uniformity _ f (snd (𝟙_ V) A) (F.proof_hat_reidx_snd_comp f), F.J_comp_comp, lift_snd,
    F.id_comp]

end ElgotFreyd

end SSA
