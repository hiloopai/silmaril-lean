module

public import Silmaril.SSA.RunEffects.ExitTags.Thms
public import Silmaril.SSA.Refinement.Outer.Progress.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.Conc.EffSafe.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.JudgSem.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyRuns.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRules.Thms

/-! Proof of (E5) in Neel Krishnaswami’s §7.2. The cut cases adapt
his proofs of `RoU.of_roSeg` and `DetU.of_piSafe` in
`lean/SSA/SC/Thread/UnitPred.lean`, using his five-observation
bridge and Silmaril’s progress theorem. -/

public section

namespace SSA.RunEffects.Reserved

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}
  {Q : Finset A → Set (X × Part A W F)}
  (hw : NomSepAlg.W1 A W) (he : M.Equivariant) (hi : M.NoInvent)
  (hp : ∀ a, M.PersAct a) (h0 : ∀ a w, M.step a w ≠ some ∅)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

namespace Proofs

include hw he hi hp h0 hs

theorem ro_segment (known : supp p.1 ⊆ D) (safe : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (eff : M.PiSafeRev sem M.psiRo (thrGen .ro) Q (fun _ => ∅) D c p) : RoR M sem D c p := by
  have seg : M.RoSeg D c p.1 := ⟨eff.unfold.seg, fun K e h exit => by
    obtain ⟨x, rfl, _⟩ := eff.ends_exits (fun _ _ _ hg => thrGen_ro hg) K e h exit
    exact ⟨x,rfl⟩⟩
  have v := safe.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
  rcases seg.cases he hw hp v.sup known with bot | ⟨x, ret⟩
  · exact .inr (EquivR.of_cut hw he hi hs h0 v (.bot _ _ _ _) (by rwa [Tree.cut_bot])).1
  · have hx : Supports (↑D : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) := fun π hπ => by
      rw [Tree.smul_ret, Machine.supports_of_agree_inl hi hw v.sup known ret π hπ]
    exact .inl ⟨x, (EquivR.of_cut hw he hi hs h0 v (.ret hx fun _ _ => Set.mem_univ _)
      (by rwa [Tree.cut_ret])).1⟩

theorem det_segment (known : supp p.1 ⊆ D) (safe : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (eff : M.PiSafeRev sem M.psiDet (thrGen .det) Q (fun _ => ∅) D c p) :
    Det M sem (fun _ => ∅) D c p := by
  have ends := eff.ends_exits fun _ _ _ hg => thrGen_det hg
  obtain ⟨det, agree⟩ := Outer.cut_representation hw he hi hp known safe eff.unfold.seg ends
  have v := safe.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
  have vb := (safeD_thrF_exits safe ends).validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
  exact ⟨Tree.exits c, Tree.supports_exits v.sup, det, (EquivR.of_cut hw he hi hs h0 v vb agree).1⟩

end Proofs
end SSA.RunEffects.Reserved
namespace SSA.RunEffects.Reserved

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {μ : Mode} {L L' : LTyR T.parts Γ l} {N : LTyR T.parts Γ k}
  {r r' : CTm T Γ ξ l .reg} {t t' : CTm T Γ ξ l (.lab k)} {P : CAssn T Γ}
  {δ δ' : Fx} {π : Pred} {γ : I.env Γ} {D : Finset A} {q : LPart A W T.Fml}
  {c d : T.Tr (I.lab l)}

  {he : I.mach.Equivariant} {hi : I.mach.NoInvent} {hw : NomSepAlg.W1 A W}
  {hl : ∀ a, I.mach.LocalAct a}

theorem Proofs.segment_at (h0 : ∀ a w, I.mach.step a w ≠ some ∅) (known : supp q.1 ⊆ D)
    (e : EffAt (EffSem.std he hi hw hl) π L γ D c q) : At π L γ D c q := by
  have hp := Model.mt_persAct hl hw
  have nb := Model.mt_not_blocked h0
  have ss := Machine.PiSafeRev.safeD ((EffSem.std he hi hw hl).laws π) hw hp e
  have safe := safeD_univ (e.safeAt hw hl)
  refine ⟨?_, ?_⟩
  · cases π with
    | ro => exact ro_segment hw (Model.mt_equivariant he) (Model.mt_noInvent hi hw) hp nb
              T.sem_smul (supp_state_sub known) safe e
    | det => exact det_segment hw (Model.mt_equivariant he) (Model.mt_noInvent hi hw) hp nb
               T.sem_smul (supp_state_sub known) safe e
    | nb =>
      rintro E _ K a t V o sub st ok fit _ rfl a' stuck
      exact Refinement.Outer.not_stuck_of_nb nb safe e sub st ok fit stuck
  · have v := ss.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
    exact v.conseq (fun _ _ h => ⟨⟨h.1.choose, h.1.choose_spec.1⟩, h.2⟩) (fun _ => subset_rfl)

theorem Proofs.typed_segment {𝓔 : CEffAlg T} {j : CJudg T 𝓔}
    (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (ty : j.IsTy) (h : j.Valid (EffSem.std he hi hw hl)) : Typed j := by
  cases j with
  | eqReg => exact ty.elim
  | eqLab => exact ty.elim
  | reg μ L r P ε =>
    refine ⟨?_, fun π hp γ q hq D hd hk => EffAtR.of_fixed (segment_at h0 hk
      (h.2 π hp γ q hq D hd hk))⟩
    cases μ with
    | part => exact fun γ => scPart_validAt_runs (h.1 γ)
    | tot => exact h.1
  | lab μ L t N =>
    refine ⟨?_, fun π γ e hp q hq D hd hk => EffAtR.of_fixed (segment_at h0 hk
      (h.2 π γ e hp q hq D hd hk))⟩
    cases μ with
    | part => exact fun γ e => scPart_validAt_runs (h.1 γ e)
    | tot => exact h.1

end SSA.RunEffects.Reserved
