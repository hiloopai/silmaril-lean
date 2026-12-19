module

public import Silmaril.Proofs.SSA.LoopConversion.TotalRound.Greatest
public import Silmaril.SSA.LoopConversion.Ranked.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Rank.Thms

/-! Infer the ordinal test on Neel Krishnaswami's label order from
absence of reachable autonomous divergence on its right. -/

@[expose] public section
namespace SSA.LoopConversion.TotalRound.Proofs
open Nom SepAlg Pool Designated.SC Designated.Ref Labels PoolTraces
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l m : S.LTy}
  {L : LTyR T.parts Γ l} {J : LTyR T.parts Γ m}
  {a b : CTm T Γ ξ l (.lab m)}

/-- Use a total certificate only to exclude divergence. It need not
prove a particular postcondition or inherit the original level. -/
def Certified (a : CTm T Γ ξ l (.lab m)) (γ : I.env Γ) (x : I.lab m)
    (p : Part A W T.Fml) (D : Finset A) : Prop :=
  ∃ Q Sp lvl n O, I.Mt.SafeDTotRev True T.sem lvl Q Sp D (a.den γ x) p n O

theorem no_drop (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
    (br : LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l))
    (ok : CValidLab L b J) (cmp : Ordered J a b)
    (bounds : ∀ γ x p, p ∈ J.at γ x → ∀ D, supp γ ∪ supp x ⊆ D → supp p.1 ⊆ D →
      Certified b γ x p.1 D ∨ (Certified a γ x p.1 D ∧ Ordered J b a)) :
    Designated.Ref.UniformSwap.NoRankDrop J a b := by
  intro γ x p mem D env E _ V i o q st fit l r _
  let t := (D, Cfg.one V i (b.den γ x) p.1 o, q)
  have right : Fits T.sem t.2.1 (E.part q) := fits_one_iff.mp fit
  have nd : ∀ y, (sys I.Mt T.sem E).Reach t y → ¬ (sys I.Mt T.sem E).Div y := by
    rintro ⟨U, σ, z⟩ path div
    have bad : DivAt I.Mt T.sem E D t.2.1 q z := ⟨U, σ, path, div⟩
    rcases bounds γ x p mem D env st.part with ⟨_, _, _, _, _, cert⟩ | ⟨⟨_, _, _, _, _, cert⟩, rev⟩
    · exact cert.not_divAt subset_rfl V i o q z bad
    have le := rev γ x p mem D env st.part
    exact cert.not_divAt subset_rfl V i o q z
      ((le.poolLeR_one E subset_rfl st (stopOk_empty o) right).le.divAt z bad)
  have safe : SafeRet I.Mt T.sem D (b.den γ x) p.1 :=
    (((ok γ x p mem D env st.part).names he hw (Finset.subset_union_left.trans env) st.part).conseq
      (fun _ => Set.subset_univ _) (fun _ => subset_rfl)).toPinned
  have good := good_one_of_safeD safe subset_rfl (stopOk_empty o) right
  have le := cmp γ x p mem D env st.part
  have incl := (History.shows_iff.mp le.shows E D _ _ _ _ subset_rfl st (stopOk_empty o) fit).1
  have cover : ∀ w y, History.Along I.Mt T.sem E w (D, Cfg.one V i (a.den γ x) p.1 o, q) y →
      ∃ z, History.Along I.Mt T.sem E w t z := by
    intro w y run
    obtain ⟨_, _, h⟩ := incl.covers _ _ _ _ run
    exact ⟨_, h⟩
  obtain ⟨z, path, yes⟩ := RoundHistory.Residual.includes_of_no_div hw (Model.mt_equivariant he)
    T.sem_smul br (st.known safe.supports) (fun _ r => Good.reach r good) nd cover _ (.refl _)
  exact (Sys.MarkRank.below_iff_rank l r).mp
    fun k h => Sys.MarkRank.pass_of_reach k (RoundHistory.forgetting path) (yes k h)

end SSA.LoopConversion.TotalRound.Proofs
