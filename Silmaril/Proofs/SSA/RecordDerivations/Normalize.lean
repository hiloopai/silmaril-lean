module

public import Silmaril.Proofs.SSA.RecordDerivations.Forms

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BasePreservation.Escape BaseStructure RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

def Normal : Site.J N → Prop
  | .eqLab L t u M => Form L t u M
  | i => Proven i

private theorem strip (d : Holds L t u (M.set .none)) : Holds L t u M :=
  d.effEqLab rfl (LTyR.set_set ..)

private theorem grades (h : M.set .none = V.set .none) : Below V M := by
  apply below
  intro γ x
  have a := congrArg (fun B => B.at γ x) h
  rw [LTyR.at_set, LTyR.at_set] at a
  exact a.ge

private theorem framed (F : Assn (model N) Γ) : Below (M.star F) M := by
  intro γ x
  rw [LTyR.at_star, close, LTyR.at_star]
  rintro _ ⟨w, f, h, _, j⟩
  exact ⟨w, f, h, trivial, j⟩

private theorem node {b : Rule} (ok : Direct b)
    (h : Step (specs N) (HeapTypicality.effects N) Normal b (.eqLab L t u M))
    (e : Holds L t u M) : Form L t u M := by
  cases h with
  | transLab => exact (ok.1 rfl).elim
  | fixUnique => exact (ok.2.1 rfl).elim
  | fixSim => exact (ok.2.2 rfl).elim
  | symmLab p => exact Form.swap p
  | subEq p x => exact Form.wrap p ⟨e, below x.sound.1⟩
  | narrowEqLab p _ => exact Form.wrap p (stop e)
  | frameEqLab p f => exact Form.wrap p ⟨e, framed f⟩
  | effEqLab p _ m => exact Form.wrap p ⟨e, grades m⟩
  | congFst p => exact .fst p (stop e)
  | congSnd p => exact .snd p (stop e)
  | congPair p q => exact .pair p q (stop e)
  | congLam p => exact .lam p (stop e)
  | congFix p q => exact .fix p q (stop e)
  | congSletLab p q => exact .slet p q (stop e)
  | reflLab => exact .any (fun a _ => strip (.reflLab a)) e
  | andBeta1 => exact .any (fun a b => strip (.andBeta1 a b)) e
  | andBeta2 => exact .any (fun a b => strip (.andBeta2 a b)) e
  | andEta => exact .any (fun a b => strip (.andEta a b)) e
  | topEta => exact .any (fun a b => strip (.topEta a b)) e
  | arrEta => exact .any (fun a b => strip (.arrEta a b)) e
  | stoupBetaLab => exact .any (fun a b => strip (.stoupBetaLab a b)) e
  | fixBeta => exact .any (fun a b => strip (.fixBeta a b)) e
  | fixNat => exact .any (fun a b => strip (.fixNat a b)) e
  | fixDiag => exact .any (fun a b => strip (.fixDiag a b)) e

theorem normalize {a : Site.J N} (d : Outer Direct a) : Normal a := by
  induction d with
  | reg p | lab p | eqReg p => exact p
  | eqLab ok hs h ih => exact node ok (step_mono ih hs) (derive (.eqLab ok hs h))

end SSA.RecordDerivations.Proofs
