module

public import Silmaril.SSA.SpawnLaws.Weakening.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Weakening.Names

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg Pointwise

attribute [local instance] Machine.instNominalPUnit

variable {Δ : Ctx S} {A : S.Ty} {s : STm I Γ l} {L : LTyR I Γ l}

theorem den_renS (s : STm I Γ l) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    (renS s ρ).den δ = s.den (I.renEnv ρ δ) := by
  induction s generalizing Δ with
  | par a b k ha hb hk =>
    simp only [renS, STm.den, ha, hb, hk]
    congr 1
    funext p
    rw [I.renEnv_lift, I.renEnv_lift]
  | _ => simp_all only [renS, STm.den, RTm.den_ren, Model.val_ren, Model.renEnv_lift]

theorem maySpawn_renS (s : STm I Γ l) (ρ : Ren Γ Δ) :
    maySpawn (renS s ρ) = maySpawn s := by
  induction s generalizing Δ <;> simp_all only [renS, maySpawn]

theorem local_renS (n : LocalThreads s) (ρ : Ren Γ Δ) : LocalThreads (renS s ρ) := by
  induction s generalizing Δ with
  | lift r =>
    exact ⟨(noInhale_ren r ρ).mpr n.1, fun δ => by rw [RTm.den_ren]; exact n.2 _⟩
  | spawn _ _ ha hb | seq _ _ ha hb | case _ _ _ ha hb => exact ⟨ha n.1 _, hb n.2 _⟩
  | par _ _ _ ha hb hk => exact ⟨ha n.1 _, hb n.2.1 _, hk n.2.2 _⟩
  | iter _ _ ha => exact ha n _

theorem serialS_ren (s : STm I Γ l) (ρ : Ren Γ Δ) (δ : I.env Δ) :
    (serialS (renS s ρ)).den δ = (serialS s).den (I.renEnv ρ δ) := by
  induction s generalizing Δ with
  | lift r => exact serial_ren r ρ δ
  | spawn a b ha hb =>
    simp only [renS, serialS, RTm.den, ha]
    congr 1
    funext u
    rw [RTm.den_wk, RTm.den_wk, hb]
  | par a b k ha hb hk =>
    simp only [renS, serialS, den_ordered, ha, hb, hk]
    congr 1
    funext x
    congr 1
    funext y
    rw [I.renEnv_lift, I.renEnv_lift]
  | _ => simp_all only [renS, serialS, RTm.den, Model.val_ren, Model.renEnv_lift]

theorem valid_wkS {P : Assn I Γ} (v : ValidS L s P) : ValidS (L.wk (A := A)) (wkS s) P.wk := by
  rintro ⟨γ, a⟩ h hh D hD
  rw [wkS, den_renS, Model.renEnv_wk, LTyR.post_wk]
  rw [supp_cons] at hD
  exact v γ h hh D (Finset.subset_union_left.trans hD)

theorem valid_exS (e : I.mach.Equivariant) (w : NomSepAlg.W1 𝔸 W) {P : Assn I (A :: Γ)}
    (v : ValidS L.wk (wkS s) P) : ValidS L s P.ex := by
  rintro γ h ⟨a, ha⟩ D hD
  have s' := v (γ, a) h ha _ Finset.Subset.rfl
  rw [wkS, den_renS, Model.renEnv_wk, LTyR.post_wk] at s'
  exact lower_region (Machine.withGhost_equivariant e) w (supports_mono hD (s.supports_den γ))
    (supports_mono hD (L.supports_post γ)) s'

theorem serial_exS {P : Assn I (A :: Γ)} (v : ClosedAgreement (wkS s) P) :
    ClosedAgreement s P.ex := by
  rintro γ h ⟨a, ha⟩
  have s' := v (γ, a) h ha
  rwa [wkS, den_renS, serialS_ren, Model.renEnv_wk] at s'

end Silmaril.SSA.SpawnLaws.Proofs
