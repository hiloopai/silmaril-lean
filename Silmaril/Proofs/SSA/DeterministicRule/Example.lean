module

public import Silmaril.SSA.DeterministicRule.Defs
public import Silmaril.SSA.Krishnaswami.Std.EqTEq.Thms
import Silmaril.Proofs.SSA.DeterministicRule.Derivation

/-! An inhabited instance of L3d in Neel Krishnaswami's standard model. -/

public section

namespace SSA.DeterministicRule.Proofs

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig}

private theorem returns (μ : Mode) (P : CAssn (thr 𝔸) Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg μ (unitExit (thr 𝔸) Γ) (CTm.retUnit (thr 𝔸) Γ) P Fx.one) :=
  .conseq μ (.app μ (.stoup μ) .unit (Fx.le_refl _)) (fun _ _ _ => trivial)

private theorem determinate (γ : (model 𝔸).env Γ) :
    ((Assn.emp : Assn (model 𝔸) (.unit :: Γ)).fam γ).Determinate := by
  rintro w w₁ p₁ w₂ p₂ ⟨⟩ ⟨⟩ hj₁ hj₂ rfl rfl
  exact ⟨rfl, join_cancel hj₁ hj₂⟩

private theorem exhales (P : CAssn (thr 𝔸) Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (unitExit (thr 𝔸) Γ) (exhaleEmp (thr 𝔸) Γ) P (Fx.both Fx.detNb Fx.one)) := by
  refine .conseq .part (.exhale .part (F := P) .unit determinate (returns .part _)) ?_
  exact fun γ p hp => ⟨emp, p, ⟨rfl, rfl, rfl⟩, hp, join_comm (join_emp _)⟩

private theorem inhaleExhaleTy (A : Std.sig.Ty) (P : CAssn (thr 𝔸) Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (unitExit (thr 𝔸) Γ) (.inhale A .emp (exhaleEmp (thr 𝔸) _)) P
        (Fx.both Fx.none (Fx.both Fx.detNb Fx.one))) :=
  .inhale (exhales _)

private theorem inhaleExhaleEq {A : Std.sig.Ty} (v : (model 𝔸).ty A) (P : CAssn (thr 𝔸) Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg false (unitExit (thr 𝔸) Γ)
      (.inhale A .emp (exhaleEmp (thr 𝔸) _)) (CTm.retUnit (thr 𝔸) Γ) P) :=
  .law' (.inhaleExhale (CTm.retUnit (thr 𝔸) Γ)
    (fun _ w => ⟨v, emp, rfl, w, join_emp _⟩) determinate) (inhaleExhaleTy A P) (returns .part P)

/-- To insert an empty exhale in the second branch, introduce a discarded fresh
name, express it as an inhale, and cancel the inhale/exhale pair. -/
private theorem insertExhale (P : CAssn (thr 𝔸) Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg false (unitExit (thr 𝔸) Γ)
      (CTm.retUnit (thr 𝔸) Γ) (exhaleEmp (thr 𝔸) Γ) P) := by
  let r := exhaleEmp (thr 𝔸) Γ
  have ht : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part (unitExit (thr 𝔸) Γ) (.new r.wk) P
      (Fx.both Fx.detNb (Fx.both Fx.detNb Fx.one))) := .new .part (exhales _)
  have hd := CDer.law' (.newDiscard (b := false) r) ht (exhales P)
  have hi := CDer.law' (.newInhale (b := false) r.wk (fun a => ⟨a, rfl⟩)) ht
    (inhaleExhaleTy (.base .loc) P)
  obtain ⟨a⟩ := (inferInstance : Nonempty 𝔸)
  exact .transReg (.symmReg (.transReg hi (inhaleExhaleEq (A := .base .loc) a P))) hd

/-- With the same empty exhale in both branches, sum-η eliminates the case. -/
private theorem caseEq (P : CAssn (thr 𝔸) Γ) (v : Tm Std.sig .pure Γ (.sum .unit .unit)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg false (unitExit (thr 𝔸) Γ)
      (.case v (exhaleEmp (thr 𝔸) _) (CTm.retUnit (thr 𝔸) _)) (exhaleEmp (thr 𝔸) Γ) P) := by
  refine .transReg (r' := .case v (exhaleEmp (thr 𝔸) _) (exhaleEmp (thr 𝔸) _))
    (.congCase (.reflReg (exhales _)) (insertExhale _)) ?_
  exact .sumEta (r := exhaleEmp (thr 𝔸) (.sum .unit .unit :: Γ)) (v := v)
    (.case .part (exhales _) (exhales _)) (exhales P)

/-- The entire refinement premise is derived in the original calculus. -/
theorem choiceEq (P : CAssn (thr 𝔸) Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg false (unitExit (thr 𝔸) Γ)
      (CTm.choice (exhaleEmp (thr 𝔸) Γ) (CTm.retUnit (thr 𝔸) Γ)) (CTm.retUnit (thr 𝔸) Γ) P) :=
  .transReg (.congInhale (caseEq _ (.var .z))) (inhaleExhaleEq (A := .sum .unit .unit) (.inl ⟨⟩) P)

theorem exhaleEq (P : CAssn (thr 𝔸) Γ) :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg false (unitExit (thr 𝔸) Γ)
      (exhaleEmp (thr 𝔸) Γ) (CTm.retUnit (thr 𝔸) Γ) P) :=
  .det (ofOn (exhales P).toOn) ⟨trivial, trivial⟩ (ofOn (returns .tot P).toOn)
    trivial trivial (ofOn (choiceEq P).toOn)

theorem exhaleEffect (P : CAssn (thr 𝔸) Γ) :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part (unitExit (thr 𝔸) Γ) (exhaleEmp (thr 𝔸) Γ) P Fx.one) :=
  .rule (X := Der (specs 𝔸) (eff 𝔸) (ax 𝔸))
    (.eqEffectReg .part (ofOn (exhales P).toOn) (exhaleEq P) (ofOn (returns .part P).toOn))
    (fun _ h => h)

/-- Effect weakening can forget nonblocking without losing determinism. -/
theorem detWithoutNb (P : CAssn (thr 𝔸) Γ) :
    ∃ ε : (eff 𝔸).E Γ, (eff 𝔸).pred .det ε ∧ ¬ (eff 𝔸).pred .nb ε ∧
      CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
        (.reg .tot (unitExit (thr 𝔸) Γ) (CTm.retUnit (thr 𝔸) Γ) P ε) :=
  ⟨⟨False, True, False⟩, trivial, id, .subEffectReg .tot (returns .tot P) (Fx.one_le _)⟩

end SSA.DeterministicRule.Proofs
