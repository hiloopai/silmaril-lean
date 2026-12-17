module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelow.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Conc.RoRuns.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrder.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolValidStart.Thms
import Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Conc/TotBelowRo.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {Q : PostT 𝔸 W Fml X} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

theorem TotBelow.proof_not_le_bot (hst : HasStart S X sem D p) (h : TotBelow M sem lvl Q D c p m O) :
    ¬ LeRet M sem D c ⊥ p := by
  obtain ⟨D₁, w, hD, hw, ht⟩ := h
  intro hb
  obtain ⟨E, _, D₂, q, t, T, o, hD₂, hK, hF⟩ := (HasStart.any hst : HasStart S X sem D₁ p)
  have hdiv := LeRet.div_of_le_bot (hb.mono hD) hD₂ hK (fits_one_iff.1 hF)
  exact ht.not_divAt hD₂ T t o q q
    (hw.shows.divAt E D₂ q t T o hD₂ hK (stopOk_empty o) (fits_one_iff.1 hF) q
      ⟨D₂, _, Relation.ReflTransGen.refl, hdiv⟩)

theorem TotBelow.proof_ends_of_ro (hst : HasStart S X sem D p) (h : TotBelow M sem lvl Q D c p m O)
    (hro : RoR M sem D c p) : ∃ e : X, LeRet M sem D c (Tree.ret e) p :=
  hro.resolve_right (h.proof_not_le_bot hst)

end SC.Pool

namespace Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P F F' : CAssn T Γ}

theorem _root_.SSA.Ref.proof_roInv_mem_post {γ : I.env Γ} {D : Finset 𝔸} {q₁ f q : LPart 𝔸 W T.Fml} {x : I.lab l}
    (hL : NoLockset (L.at γ x)) (hst : Pool.HasStart I.sig (I.lab l) T.sem D q₁.1)
    (hv : ValidP (L.at γ) D (r.den γ) q₁)
    (hx : Pool.LeRet I.Mt T.sem D (r.den γ) (Tree.ret x) q₁.1)
    (hF' : q₁ ∈ F'.sat γ) (hf : f ∈ F.sat γ) (hj : Join q₁ f q) (φ : Fx) :
    q ∈ (((L.and F').star F).seq φ).at γ x := by
  obtain ⟨-, -, O', hO'⟩ := Pool.LeRet.mem_post hst hx hv
  have hLx : q₁ ∈ L.at γ x := by
    obtain ⟨O₁, hO₁⟩ : ∃ O₁ : Finset ℕ, q₁.2.set O₁ = q₁.2 := by
      cases q₁.2 with
      | none => exact ⟨∅, rfl⟩
      | obs m O₂ => exact ⟨O₂, rfl⟩
    have h2 := hL _ O₁ hO'
    rw [Obs.set_set] at h2
    have h3 : ((q₁.1, q₁.2.set O₁) : LPart 𝔸 W T.Fml) = q₁ := by rw [hO₁]
    rw [← h3]
    exact h2
  rw [LTyR.at_seq, LTyR.at_star, LTyR.at_and]
  exact ⟨q₁, f, ⟨hLx, hF'⟩, hf, hj⟩

theorem _root_.SSA.Ref.proof_scTotBelow_roInv (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ γ e, NoLockset (L.at γ e))
    (hst : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸,
      Pool.HasStart I.sig (I.lab l) T.sem D q.1)
    (hv : (scTotBelow T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      (∃ x : I.lab l, Pool.LeRet I.Mt T.sem D (r.den γ) (Tree.ret x) q.1) ∨
      Pool.LeRet I.Mt T.sem D (r.den γ) ⊥ q.1)
    (φ : Fx) : (scTotBelow T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  fun γ (q : LPart 𝔸 W T.Fml) hq D hD hqD => by
  have hvr : (scRuns T).ValidReg L r P := fun γ q hq D hD hK => (hv γ q hq D hD hK).1
  refine ⟨scRuns_roInv_leRet hW1 (.inr hL) hvr hro φ γ q hq D hD hqD, ?_⟩
  change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
  change q ∈ _ at hq
  obtain ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ := hq
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_join hW1 hj).trans hqD
  have h1 := hv γ q₁ hP D hD hq₁D
  obtain ⟨m₀, O₀, ha₀⟩ := exists_allows q₁.2
  obtain ⟨x, hx⟩ := (hro γ q₁ hP D hD hq₁D).resolve_right
    (SSA.SC.Pool.TotBelow.proof_not_le_bot (hst γ q₁ hP D) (scTotBelow_safe_totBelow h1 ha₀))
  exact ⟨D, Tree.ret x, subset_rfl, SSA.SC.Pool.LeRet.frame_runs hW1 T.sem_smul hx hj.1,
    scTot_ret hx.supp_ret hqD (proof_roInv_mem_post (hL γ x) (hst γ q₁ hP D) h1.1 hx hF' hf hj φ)⟩

theorem _root_.SSA.Ref.proof_scTotBelow_roInvAtR (hW1 : NomSepAlg.W1 𝔸 W) {δ : Fx}
    (hL : ∀ γ e, NoLockset (L.at γ e))
    (hst : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸,
      Pool.HasStart I.sig (I.lab l) T.sem D q.1)
    (hv : (scTotBelow T).ValidReg L r P) (he : V4b3f8f5b.SC.CEffRegR L r P δ) (hro : δ.ro) (φ : Fx) :
    (scTotBelow T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  proof_scTotBelow_roInv hW1 hL hst hv (fun γ q hq D hD hqD => (he .ro hro γ q hq D hD hqD).2) φ

theorem _root_.SSA.Ref.proof_scTotCl_roInv_of_ends (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ γ e, NoLockset (L.at γ e))
    (hst : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸,
      Pool.HasStart I.sig (I.lab l) T.sem D q.1)
    (hv : (scTotCl T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      ∃ x : I.lab l, Pool.LeRet I.Mt T.sem D (r.den γ) (Tree.ret x) q.1)
    (φ : Fx) : (scTotCl T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  fun γ (q : LPart 𝔸 W T.Fml) hq D hD hqD => by
  change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
  change q ∈ _ at hq
  obtain ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ := hq
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_join hW1 hj).trans hqD
  have h1 := scTotCl_safe_validP (hv γ q₁ hP D hD hq₁D)
  obtain ⟨x, hx⟩ := hro γ q₁ hP D hD hq₁D
  have hm := proof_roInv_mem_post (hL γ x) (hst γ q₁ hP D) h1 hx hF' hf hj φ
  refine scTotCl_sub_leRet hW1 hqD (SSA.SC.Pool.LeRet.frame_runs hW1 T.sem_smul hx hj.1) ?_
  exact scTot_validAt_cl (s := D) (A := {q})
    (fun ρ hρ D' hD' hK => by
      obtain rfl : ρ = q := hρ
      exact scTot_ret (hx.supp_ret.trans hD') hK hm) q rfl D subset_rfl hqD

end Designated.Ref

end SSA
