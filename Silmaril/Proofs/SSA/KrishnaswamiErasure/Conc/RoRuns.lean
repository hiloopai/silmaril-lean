module

public import Silmaril.SSA.KrishnaswamiErasure.Conc.RoRuns.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/RoRuns.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {L : LTyR T.parts Γ l} {P F' F : CAssn T Γ} {r : CTm T Γ ξ l .reg}

theorem proof_scRuns_roInv_of (hW1 : NomSepAlg.W1 𝔸 W)
    (hlk : (∀ γ, NoLockset (F'.sat γ)) ∨ ∀ γ e, NoLockset (L.at γ e))
    (hv : (scRuns T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      (∃ x : I.lab l, _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => {y | y = (x, q.1)}) (fun _ => ∅) D
        (r.den γ) q.1) ∨
      _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => ∅) (fun _ => ∅) D (r.den γ) q.1)
    (φ : Fx) : (scRuns T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  fun γ (q : LPart 𝔸 W T.Fml) hq D hD hqD => by
  change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
  change q ∈ _ at hq
  obtain ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ := hq
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := (supp_left_of_join hW1 hj).trans hqD
  have h1 : ValidP (L.at γ) D (r.den γ) q₁ := hv γ q₁ hP D hD hq₁D
  have h4 : ValidP ((L.and F').at γ) D (r.den γ) q₁ := by
    rcases hro γ q₁ hP D hD hq₁D with ⟨x, hx⟩ | hb
    · -- valid for `L`, and for the one result: for both
      refine _root_.SSA.Pool.ValidRuns.conseq (_root_.SSA.Pool.ValidRuns.inter h1 hx) (fun _ y hy => ?_)
        fun _ => subset_rfl
      obtain ⟨⟨O, hO⟩, rfl⟩ := hy
      rcases hlk with hF | hL
      · refine ⟨O, ?_⟩
        rw [LTyR.at_and]
        exact ⟨hO, hF γ q₁ O hF'⟩
      · obtain ⟨O₀, hO₀⟩ : ∃ O₀ : Finset ℕ, q₁.2.set O₀ = q₁.2 := by
          cases q₁.2 with
          | none => exact ⟨∅, rfl⟩
          | obs m O₁ => exact ⟨O₁, rfl⟩
        refine ⟨O₀, ?_⟩
        rw [LTyR.at_and]
        have h2 := hL γ x _ O₀ hO
        rw [Obs.set_set] at h2
        refine ⟨h2, ?_⟩
        show ((q₁.1, q₁.2.set O₀) : LPart 𝔸 W T.Fml) ∈ F'.sat γ
        rw [hO₀]
        exact hF'
    · exact _root_.SSA.Pool.ValidRuns.conseq hb (fun _ _ h => h.elim) fun _ => subset_rfl
  have h5 : ValidP (fun e => SepAlg.star ((L.and F').at γ e) (F.sat γ)) D (r.den γ) q :=
    ValidP.frame hW1 h4 hf hj
  exact scRuns_cons (fun e => by rw [LTyR.at_seq, LTyR.at_star]) h5

theorem proof_scRuns_roInv_leRet (hW1 : NomSepAlg.W1 𝔸 W)
    (hlk : (∀ γ, NoLockset (F'.sat γ)) ∨ ∀ γ e, NoLockset (L.at γ e))
    (hv : (scRuns T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      (∃ x : I.lab l, _root_.SSA.Pool.LeRet I.Mt T.sem D (r.den γ) (Tree.ret x) q.1) ∨
      _root_.SSA.Pool.LeRet I.Mt T.sem D (r.den γ) ⊥ q.1)
    (φ : Fx) : (scRuns T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  proof_scRuns_roInv_of hW1 hlk hv (fun γ q hq D hD hqD => (hro γ q hq D hD hqD).imp
    (fun ⟨x, hle⟩ => ⟨x, _root_.SSA.Pool.LeR.validRuns hW1 (fun _ _ _ _ _ _ h => h) hle
      (_root_.SSA.Pool.ValidRuns.ret hle.valid'.sup fun _ _ => rfl)⟩)
    fun hle => _root_.SSA.Pool.LeR.validRuns hW1 (fun _ _ _ _ _ _ h => h) hle
      (_root_.SSA.Pool.ValidRuns.bot _ _ _ _)) φ

theorem proof_scRuns_roInv_le (hW1 : NomSepAlg.W1 𝔸 W)
    (hlk : (∀ γ, NoLockset (F'.sat γ)) ∨ ∀ γ e, NoLockset (L.at γ e))
    (hv : (scRuns T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      (∃ x : I.lab l, _root_.SSA.Pool.LeRev I.Mt T.sem D (r.den γ) (Tree.ret x) q.1) ∨
      _root_.SSA.Pool.LeRev I.Mt T.sem D (r.den γ) ⊥ q.1)
    (φ : Fx) : (scRuns T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  proof_scRuns_roInv_of hW1 hlk hv (fun γ q hq D hD hqD => (hro γ q hq D hD hqD).imp
    (fun ⟨x, hle⟩ => ⟨x, _root_.SSA.Pool.LeSRev.validRuns hW1 (fun _ _ _ => Set.Subset.rfl)
      (fun _ _ _ _ _ _ h => h) hle (_root_.SSA.Pool.ValidRuns.ret hle.safe'.supports fun _ _ => rfl)⟩)
    fun hle => _root_.SSA.Pool.LeSRev.validRuns hW1 (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ _ _ _ h => h)
      hle (_root_.SSA.Pool.ValidRuns.bot _ _ _ _)) φ

theorem proof_not_validP_ret_lockset (hW1 : NomSepAlg.W1 𝔸 W) {x : I.lab l} {D : Finset 𝔸}
    {m : WithTop ℕ} {O O' : Finset ℕ} (hO : O ≠ O') :
    ¬ ValidP (T := T) (fun _ => {((emp, Obs.obs m O') : LPart 𝔸 W T.Fml)} ∩
      {((emp, Obs.obs m O) : LPart 𝔸 W T.Fml)}) D (Tree.ret x) (emp, Obs.obs m O) := by
  intro h
  obtain ⟨D', -, O'', h1, h2⟩ := _root_.SSA.Pool.ValidRuns.ret_mem (w := (emp : W)) hW1 h
  have e1 : Obs.obs m O'' = Obs.obs m O' := congrArg Prod.snd h1
  have e2 : Obs.obs m O'' = Obs.obs m O := congrArg Prod.snd h2
  exact hO (Obs.obs.inj (e2.symm.trans e1)).2

end Ref

end SSA.Designated
