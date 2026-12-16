module

public import Silmaril.SSA.RestrictiveExits.Outer.Defs

/-! # Recovering both pinned calculi and weakening law selections -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Outer.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}

variable {Sg : Specs I} {E : CEffAlg T} {Ax : CAx T} {A B : Law → Prop}
  {b : Bool} {L : LTyR T.parts Γ l} {r s : CTm T Γ l .reg} {P : CAssn T Γ}
  {X : CJudg T E → Prop} {j : CJudg T E}

private theorem untag (h : LawOn E Ax X A b L r s P) : CLaw E Ax X b L r s P := by
  cases h <;> (rule_by_tag SSA.Ref.CLaw <;> assumption)

private theorem tag (h : CLaw E Ax X b L r s P) : LawOn E Ax X (fun _ => True) b L r s P := by
  cases h <;> (rule_by_tag Silmaril.SSA.RestrictiveExits.Outer.LawOn <;> trivial)

private theorem law_mono (le : ∀ i, A i → B i) (h : LawOn E Ax X A b L r s P) :
    LawOn E Ax X B b L r s P := by
  cases h <;> (rule_by_tag Silmaril.SSA.RestrictiveExits.Outer.LawOn <;> first | assumption | exact le _ ‹_›)

theorem mono (le : ∀ i, A i → B i) (h : Der Sg E Ax A j) : Der Sg E Ax B j := by
  induction h with
  | base t => exact .base t
  | step n d _ ih => exact .step n d ih
  | law h d e => exact .law (law_mono le h) d e

private theorem restore (h : CDer Sg E Ax (inner j)) : CDer Sg E Ax j := by
  cases j with
  | reg | lab => exact h
  | eqReg b | eqLab b => cases b <;> first | exact h | exact h.thr

theorem pinned (h : Der Sg E Ax A j) : CDer Sg E Ax j := by
  induction h with
  | base h => exact restore h
  | step _ d _ ih => exact (d.mono (fun i a => (ih i a).toOn)).toOn trivial |>.toCDer
  | law h d e => exact CDer.law' (untag h) d e

theorem all (h : CDer Sg E Ax j) : Der Sg E Ax (fun _ => True) j := by
  apply CDerOn.induction_step (motive := Der Sg E Ax (fun _ => True)) _ h.toOn
  intro c i _ a
  by_cases e : c = .law
  · subst c
    cases a with
    | @law b _ _ _ _ _ _ _ _ _ hl ht hr hs =>
      have law := hl.mono (fun k x => (ht k x).1.toCDer)
      cases b with
      | false => exact .base (CDer.law' law hr.1.toCDer hs.1.toCDer)
      | true => exact .law (tag law) hr.1.toCDer hs.1.toCDer
  · exact .step e a (fun _ p => p.2)

-- Non-law instances are polymorphic in the equation flag. The two
-- effect-transfer rules already ask for inner premises.
theorem lower {c : CRule} (ne : c ≠ .law)
    (h : CStep Sg E Ax (fun i => X (inner i)) c j) : CStep Sg E Ax X c (inner j) := by
  cases h with
  | law => exact (ne rfl).elim
  | _ => rule_by_tag SSA.Ref.CStep <;> assumption

theorem none (h : Der Sg E Ax (fun _ => False) j) : CDer Sg E Ax (inner j) := by
  induction h with
  | base d => exact d
  | step n d _ ih =>
    have t := lower n (d.mono (fun i a => (ih i a).toOn))
    exact (t.toOn trivial).toCDer
  | law h => cases h <;> contradiction

end Silmaril.SSA.RestrictiveExits.Outer.Arguments
