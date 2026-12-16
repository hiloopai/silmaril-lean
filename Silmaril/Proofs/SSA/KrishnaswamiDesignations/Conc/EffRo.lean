module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffRo.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffRo.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {Es : EffSem I}
  {l k : S.LTy}
  {L : LTyR T.parts Γ l}

theorem _root_.SSA.Designated.SC.CEffLab.proof_then_ {M : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}
    (h : CEffLab Es L t M)
    (φ : Fx) : CEffLab Es (L.seq φ) t (M.seq φ) := fun π γ e hπ q hq D hD hqD => by
  rw [LTyR.fx_seq_apply] at hπ
  rw [LTyR.at_seq] at hq
  exact (h π γ e (Fx.has_both.1 hπ).1 q hq D hD hqD).then_ (Fx.has_both.1 hπ).2

theorem _root_.SSA.Designated.SC.EffAt.proof_ro_ends {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml}
    (h : EffAt Es .ro L γ D c q) (hqD : supp q.1 ⊆ D) :
    I.Mt.EndsIn (fun _ => {y : I.lab l × W |
      (y.1, ((y.2, q.1.2) : Part 𝔸 W T.Fml)) ∈ postE L γ q.2 .ro ∧ y.2 = q.1.1}) D c q.1.1 :=
  Machine.PiSafeRev.endsIn h (fun _ _ _ hg => thrGen_ro hg) fun D' e h' hx =>
    Es.ro_end h.unfold.seg (Tree.supports_cut h.unfold.sup)
      (by
        have : supp (𝔸 := 𝔸) q.1 = supp q.1.1 ∪ supp q.1.2 := supp_prod _ _
        rw [this] at hqD
        exact Finset.union_subset_left hqD) hx

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

theorem proof_scPart_roInv : (scPart T).RoInv Es :=
  fun {Γ ξ l L P F' F r δ} hs he hro φ γ (q : LPart 𝔸 W T.Fml) hq D hD hqD => by
  change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
  change q ∈ _ at hq
  obtain ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ := hq
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_join hW1 hj).trans hqD
  have h1 : SafeAt L γ D (r.den γ) q₁ := hs γ q₁ hP D hD hq₁D
  have h2 := he .ro hro γ q₁ hP D hD hq₁D
  have h4 : SafeAt (L.and F') γ D (r.den γ) q₁ := by
    refine Machine.SafeDRev.conseq (Machine.SafeDRev.of_ends h1 (h2.proof_ro_ends hq₁D)) (fun _ y hy => ?_)
      fun _ => subset_rfl
    obtain ⟨-, ⟨⟨⟨O, hO, hro'⟩, -⟩, h1'⟩, h2'⟩ := hy
    have hy2 : y.2 = q₁.1 := Prod.ext h1' h2'
    have hO' : ((y.2, q₁.2.set O) : LPart 𝔸 W T.Fml) ∈ L.at γ y.1 := by
      have e : y.2 = (y.2.1, q₁.1.2) := Prod.ext rfl h2'
      rw [e]
      exact hO
    refine ⟨O, ?_⟩
    rw [LTyR.at_and]
    refine ⟨hO', ?_⟩
    show ((y.2, q₁.2.set O) : LPart 𝔸 W T.Fml) ∈ F'.sat γ
    rw [hy2, hro' rfl]
    exact hF'
  exact ((h4.frame hf hj).narrow fun e => by rw [LTyR.at_seq] :
    SafeAt (((L.and F').star F).seq φ) γ D (r.den γ) q)

theorem proof_scTot_roInv : (scTot T).RoInv Es :=
  fun {Γ ξ l L P F' F r δ} hs he hro φ γ (q : LPart 𝔸 W T.Fml) hq D hD hqD m O ha => by
    change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
    change q ∈ _ at hq
    obtain ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ := hq
    have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_join hW1 hj).trans hqD
    have ha₁ : q₁.2.Allows m O := ha.left hj.2
    have h1 : SafePT (L.at γ) D (r.den γ) q₁ m O := hs γ q₁ hP D hD hq₁D m O ha₁
    have h2 := he .ro hro γ q₁ hP D hD hq₁D
    have h4 : SafePT ((L.and F').at γ) D (r.den γ) q₁ m O := by
      refine Machine.SafeDTotRev.conseq (Machine.SafeDTotRev.of_ends h1 (h2.proof_ro_ends hq₁D))
        (fun O' _ y hy => ?_) fun _ _ => subset_rfl
      obtain ⟨rfl, ⟨hO, hn⟩, ⟨-, h1'⟩, h2'⟩ := hy
      have hy2 : y.2 = q₁.1 := Prod.ext h1' h2'
      refine ⟨?_, hn⟩
      show _ ∈ (L.and F').at γ y.1
      rw [LTyR.at_and]
      refine ⟨hO, ?_⟩
      show ((y.2, q₁.2.set O') : LPart 𝔸 W T.Fml) ∈ F'.sat γ
      rw [hy2, ha₁.set_self]
      exact hF'
    show SafePT ((((L.and F').star F).seq φ).at γ) D (r.den γ) q m O
    exact Machine.SafeDTotRev.conseq (h4.frame hf hj ha)
      (fun _ _ y hy => ⟨by rw [LTyR.at_seq, LTyR.at_star]; exact hy.1, hy.2⟩) fun _ _ => subset_rfl

theorem _root_.SSA.Designated.SC.CEffReg.proof_roInv (hLoc : ∀ a, I.mach.LocalAct a) {P F' F : CAssn T Γ}
    {r : CTm T Γ ξ l .reg} {δ : Fx} (he : CEffReg Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CEffReg Es (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨hπδ, hπφ⟩ := Fx.has_both.1 hπ
    obtain ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ := hq
    have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_join hW1 hj).trans hqD
    have h1 := he π hπδ γ q₁ hP D hD hq₁D
    have h2 := he .ro hro γ q₁ hP D hD hq₁D
    have h4 : EffAt Es π (L.and F') γ D (r.den γ) q₁ := by
      refine Machine.PiSafeRev.conseq (Machine.PiSafeRev.of_ends h1 (h2.proof_ro_ends hq₁D))
        (fun _ y hy => ?_) fun _ => subset_rfl
      obtain ⟨⟨-, hfx⟩, ⟨⟨⟨O, hO, hro'⟩, -⟩, h1'⟩, h2'⟩ := hy
      have hy2 : y.2 = q₁.1 := Prod.ext h1' h2'
      have hO' : ((y.2, q₁.2.set O) : LPart 𝔸 W T.Fml) ∈ L.at γ y.1 := by
        have e : y.2 = (y.2.1, q₁.1.2) := Prod.ext rfl h2'
        rw [e]
        exact hO
      refine ⟨⟨O, ?_, fun _ => hro' rfl⟩, by rw [LTyR.fx_and]; exact hfx⟩
      rw [LTyR.at_and]
      refine ⟨hO', ?_⟩
      show ((y.2, q₁.2.set O) : LPart 𝔸 W T.Fml) ∈ F'.sat γ
      rw [hy2, hro' rfl]
      exact hF'
    exact (h4.frame hW1 hLoc hf hj).then_ hπφ

end Ref

end SSA.Designated
