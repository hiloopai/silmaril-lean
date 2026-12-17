module

public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderGen.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms
public import Silmaril.SSA.RunJudgments.Sequence.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyRuns.Thms

/-! Silmaril applications of Neel Krishnaswami's sequencing rules
in `lean/SSA/SC/Conc/EffOrderGen.lean` at `d3fc7e26`. -/

public section

namespace SSA.RunEffects.DetSeq.Proofs

open Nom Designated Designated.Ref Designated.SC
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A B W} {T : ThrModel I.toInterpretation N}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a)

include he hi hw hl

theorem bindLaw {π : Pred} (det : π = .det → SSA.SC.DetSeq T) : Judgment.BindLaw T π := by
  intro X Y _ _ c d D p Mid hp hd hc hu next
  -- Record the support of the returning part in the intermediate post.
  -- This lets the two validity proofs compose at the same reservation.
  have hv := Pool.ValidRuns.bind hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul hd subset_rfl (Pool.ValidRuns.names hw hc)
    (fun K z r sub hz hr => (next K z r sub (Machine.supported_ret_subset hz) hr.2 hr.1).1)
  rw [Reserved.unitR_eq] at hu ⊢
  apply unitR_bind he hi hw hl det hd subset_rfl hp hc hu _ hv
  rintro K z r sub hz hr ⟨_, _, mem⟩
  rw [← Reserved.unitR_eq]
  exact (next K z r sub (Machine.supported_ret_subset hz) hr mem).2

private theorem seq (μ : Mode) : (safety T μ).Seq := by
  cases μ with
  | part => exact scRuns_seq he hw hi hl
  | tot => exact scTot_seq he hw

variable (det : SSA.SC.DetSeq T) {μ : Mode} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)}

include det

theorem sletReg {P : CAssn T Γ} {δ : Fx} {r : CTm T Γ ξ k .reg}
    (ht : Reserved.Lab μ L t M) (hr : Reserved.Reg μ M r P δ) :
    Reserved.Reg μ L (.slet t r) P δ := by
  have v : (scRuns T).ValidReg M r P := by
    cases μ with
    | part => exact hr.1
    | tot => exact fun γ => scPart_validAt_runs (scTot_forget (hr.1 γ))
  exact Reserved.Reg.author_iff.mpr ⟨SafeRel.ValidReg.slet (seq he hi hw hl μ) ht.1 hr.1,
    CEffRegR.sletS he hi hw hl det (Reserved.CEffLab.author_iff.mp ht.2) (Reserved.CEffReg.author_iff.mp hr.2) v⟩

theorem sletLab {j : S.LTy} {K : LTyR T.parts Γ j} {s : CTm T Γ ξ k (.lab j)}
    (ht : Reserved.Lab μ L t M) (hs : Reserved.Lab μ M s K) :
    Reserved.Lab μ L (.slet t s) K := by
  have v : (scRuns T).ValidLab M s K := by
    cases μ with
    | part => exact hs.1
    | tot => exact fun γ e => scPart_validAt_runs (scTot_forget (hs.1 γ e))
  exact Reserved.Lab.author_iff.mpr ⟨SafeRel.ValidLab.slet (seq he hi hw hl μ) ht.1 hs.1,
    CEffLabR.sletS he hi hw hl det (Reserved.CEffLab.author_iff.mp ht.2) (Reserved.CEffLab.author_iff.mp hs.2) v⟩

end SSA.RunEffects.DetSeq.Proofs
