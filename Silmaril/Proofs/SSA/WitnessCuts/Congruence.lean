module

public import Silmaril.Proofs.SSA.WitnessCuts.Scope

@[expose] public section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u v : RTm (model N) Γ l (.lab k)} {p q : Spine}

private def Check : Site.J N → Prop
  | .eqLab L t u M => spine t = spine u ∧ Path (spine t) L t u M
  | j => Proven j

private theorem node {b : Rule} (ok : Congruence b) (h : Step (specs N) (HeapTypicality.effects N)
    Check b (.eqLab L t u M)) : spine t = spine u ∧ Path (spine t) L t u M := by
  cases h with
  | andBeta1 | andBeta2 | andEta | topEta | arrEta | stoupBetaLab
    | fixBeta | fixNat | fixDiag | fixUnique | fixSim => exact ok.elim
  | reflLab a => exact ⟨rfl, .refl a⟩
  | symmLab a => exact ⟨a.1.symm, a.1 ▸ a.2.symm⟩
  | transLab a b => exact ⟨a.1.trans b.1, .trans a.2 (a.1.symm ▸ b.2)⟩
  | subEq a e => exact ⟨a.1, .sub a.2 e⟩
  | narrowEqLab a e => exact ⟨a.1, .narrow a.2 e⟩
  | frameEqLab a F => exact ⟨a.1, .frame a.2 F⟩
  | effEqLab a e f => exact ⟨a.1, .effects a.2 e f⟩
  | congFst a => exact ⟨congrArg Spine.fst a.1, .fst a.2⟩
  | congSnd a => exact ⟨congrArg Spine.snd a.1, .snd a.2⟩
  | congPair a b => exact ⟨congrArg₂ Spine.pair a.1 b.1, .pair a.2 b.2⟩
  | congSletLab a b => exact ⟨congrArg₂ Spine.slet a.1 b.1, .slet a.2 b.2⟩
  | congFix a b => exact ⟨congrArg₂ Spine.fix a.1 b.1, .fix a.2 b.2⟩
  | congLam a => exact ⟨rfl, .record (Outer.step (.congLam (.eqReg a)) trivial)⟩

private theorem check {j : Site.J N} (d : Outer Congruence j) : Check j := by
  induction d with
  | reg a | lab a | eqReg a => exact a
  | eqLab ok h _ ih => exact node ok (step_mono ih h)

theorem align (d : Outer Congruence (.eqLab L t u M)) : spine t = spine u ∧ Path (spine t) L t u M :=
  check d

theorem align_wk {Y : sig.Ty} {X : LTyR (model N) (Y :: Γ) l} {B : LTyR (model N) (Y :: Γ) k}
    (d : Outer Congruence (.eqLab X t.wk u.wk B)) :
    spine t = spine u ∧ Path (spine t) X t.wk u.wk B := by
  have e := align d
  rwa [show spine t.wk = spine t from spine_ren t Ren.wk,
    show spine u.wk = spine u from spine_ren u Ren.wk] at e

end SSA.WitnessCuts.Proofs
