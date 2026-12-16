module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EffRo.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffRo.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {Es : EffSemD16 I} {l k : S.LTy}
  {L : LTyRD16 T.parts Γ l}

theorem CEffLab9BA.proof_then_ {M : LTyRD16 T.parts Γ k} {t : CTm9BA T Γ ξ l (.lab k)} (h : CEffLab9BA Es L t M)
    (φ : Fx) : CEffLab9BA Es (L.seq φ) t (M.seq φ) := fun π γ e hπ q hq D hD hqD => by
  rw [LTyRD16.fx_seq_apply] at hπ
  rw [LTyRD16.at_seq] at hq
  exact (h π γ e (Fx.has_both.1 hπ).1 q hq D hD hqD).then_ (Fx.has_both.1 hπ).2

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

theorem proof_scPart_roInv : (scPart T).RoInv Es :=
  fun {Γ ξ l L P F' F r δ} hs he hro φ γ (q : LPart 𝔸 W T.Fml) hq D hD hqD => by
  change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
  change q ∈ _ at hq
  obtain ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ := hq
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_joinD16 hW1 hj).trans hqD
  have h1 : SafeAtD16 L γ D (r.den γ) q₁ := hs γ q₁ hP D hD hq₁D
  have h2 := he .ro hro γ q₁ hP D hD hq₁D
  have h4 : SafeAtD16 (L.and F') γ D (r.den γ) q₁ := by
    refine Machine.SafeDRev.conseq (Machine.SafeDRev.of_ends h1 (h2.ro_ends hq₁D)) (fun _ y hy => ?_)
      fun _ => subset_rfl
    obtain ⟨-, ⟨⟨⟨O, hO, hro'⟩, -⟩, h1'⟩, h2'⟩ := hy
    have hy2 : y.2 = q₁.1 := Prod.ext h1' h2'
    have hO' : ((y.2, q₁.2.set O) : LPart 𝔸 W T.Fml) ∈ L.at γ y.1 := by
      have e : y.2 = (y.2.1, q₁.1.2) := Prod.ext rfl h2'
      rw [e]
      exact hO
    refine ⟨O, ?_⟩
    rw [LTyRD16.at_and]
    refine ⟨hO', ?_⟩
    show ((y.2, q₁.2.set O) : LPart 𝔸 W T.Fml) ∈ F'.sat γ
    rw [hy2, hro' rfl]
    exact hF'
  exact ((h4.frame hf hj).narrow fun e => by rw [LTyRD16.at_seq] :
    SafeAtD16 (((L.and F').star F).seq φ) γ D (r.den γ) q)

theorem proof_scTot_roInv : (scTot T).RoInv Es :=
  fun {Γ ξ l L P F' F r δ} hs he hro φ γ (q : LPart 𝔸 W T.Fml) hq D hD hqD m O ha => by
    change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
    change q ∈ _ at hq
    obtain ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ := hq
    have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_joinD16 hW1 hj).trans hqD
    have ha₁ : q₁.2.Allows m O := ha.left hj.2
    have h1 : SafePT (L.at γ) D (r.den γ) q₁ m O := hs γ q₁ hP D hD hq₁D m O ha₁
    have h2 := he .ro hro γ q₁ hP D hD hq₁D
    have h4 : SafePT ((L.and F').at γ) D (r.den γ) q₁ m O := by
      refine Machine.SafeDTotRev.conseq (Machine.SafeDTotRev.of_ends h1 (h2.ro_ends hq₁D))
        (fun O' _ y hy => ?_) fun _ _ => subset_rfl
      obtain ⟨rfl, ⟨hO, hn⟩, ⟨-, h1'⟩, h2'⟩ := hy
      have hy2 : y.2 = q₁.1 := Prod.ext h1' h2'
      refine ⟨?_, hn⟩
      show _ ∈ (L.and F').at γ y.1
      rw [LTyRD16.at_and]
      refine ⟨hO, ?_⟩
      show ((y.2, q₁.2.set O') : LPart 𝔸 W T.Fml) ∈ F'.sat γ
      rw [hy2, ha₁.set_self]
      exact hF'
    show SafePT ((((L.and F').star F).seq φ).at γ) D (r.den γ) q m O
    exact Machine.SafeDTotRev.conseq (h4.frame hf hj ha)
      (fun _ _ y hy => ⟨by rw [LTyRD16.at_seq, LTyRD16.at_star]; exact hy.1, hy.2⟩) fun _ _ => subset_rfl

theorem CEffReg9BA.proof_roInv (hLoc : ∀ a, I.mach.LocalAct a) {P F' F : CAssnD16 T Γ}
    {r : CTm9BA T Γ ξ l .reg} {δ : Fx} (he : CEffReg9BA Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CEffReg9BA Es (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨hπδ, hπφ⟩ := Fx.has_both.1 hπ
    obtain ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ := hq
    have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_joinD16 hW1 hj).trans hqD
    have h1 := he π hπδ γ q₁ hP D hD hq₁D
    have h2 := he .ro hro γ q₁ hP D hD hq₁D
    have h4 : EffAtD16 Es π (L.and F') γ D (r.den γ) q₁ := by
      refine Machine.PiSafeRev.conseq (Machine.PiSafeRev.of_ends h1 (h2.ro_ends hq₁D))
        (fun _ y hy => ?_) fun _ => subset_rfl
      obtain ⟨⟨-, hfx⟩, ⟨⟨⟨O, hO, hro'⟩, -⟩, h1'⟩, h2'⟩ := hy
      have hy2 : y.2 = q₁.1 := Prod.ext h1' h2'
      have hO' : ((y.2, q₁.2.set O) : LPart 𝔸 W T.Fml) ∈ L.at γ y.1 := by
        have e : y.2 = (y.2.1, q₁.1.2) := Prod.ext rfl h2'
        rw [e]
        exact hO
      refine ⟨⟨O, ?_, fun _ => hro' rfl⟩, by rw [LTyRD16.fx_and]; exact hfx⟩
      rw [LTyRD16.at_and]
      refine ⟨hO', ?_⟩
      show ((y.2, q₁.2.set O) : LPart 𝔸 W T.Fml) ∈ F'.sat γ
      rw [hy2, hro' rfl]
      exact hF'
    exact (h4.frame hW1 hLoc hf hj).then_ hπφ

end Ref

end SSA
