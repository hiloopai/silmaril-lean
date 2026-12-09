module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.ComposeStmts

@[expose] public section

/-! # Proofs: the staged-specialization profiles nest

Proofs of the inclusions in `Silmaril.Wasm.Wax.Full.Conditions.Thms`. The one lemma that
needs an induction is `ok_of_occ_nil`: an instruction holding no condition has no `#[if]`,
so it meets both `OkStmt` and `OkOperand`. Then each `StmtGuards` constructor gives an
`AttrGuards` constructor: a plain field (non-conditional, with `occField f = []` and
`occUnwalkedField f = []`, the latter recording a module annotation's attribute guards)
meets `FieldWalkOk` case by case, and empty attribute occurrences leave no guard to check. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.Profiles

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-! ## Syntax without conditions has no `#[if]` -/

theorem desc_ok {d : InstrDesc Loc} (hd : OkDesc d) (hnot : ∀ c t el, d ≠ .ifAnnotation c t el) :
    OkDesc d ∧ ∀ info hints, OkStmt (.mk d info hints) ∧ OkOperand (.mk d info hints) :=
  ⟨hd, fun info hints => ⟨by rw [ComposeStmts.okStmt_mk info hints hnot]; exact hd,
    by rw [ComposeStmts.okOperand_mk info hints hnot]; exact hd⟩⟩

/-- An instruction holding no condition has no `#[if]` anywhere, so it meets both the
statement and the operand premise. -/
theorem ok_of_occ_nil (y : Instr Loc) : occInstr y = [] → OkStmt y ∧ OkOperand y := by
  apply Instr.rec
    (motive_1 := fun d => occDesc d = [] →
      OkDesc d ∧ ∀ info hints, OkStmt (.mk d info hints) ∧ OkOperand (.mk d info hints))
    (motive_2 := fun y => occInstr y = [] → OkStmt y ∧ OkOperand y)
    (motive_3 := fun a => occArm a = [] → ∀ rest, OkArms rest → OkArms (a :: rest))
    (motive_4 := fun b => occBlock b = [] → OkBlock b)
    (motive_5 := fun o => occOptInstr o = [] → OkOptOperand o)
    (motive_6 := fun o => occOptBlock o = [] → OkOptBlock o)
    (motive_7 := fun bs => occNamedBlocks bs = [] → OkNamed bs)
    (motive_8 := fun as => occArms as = [] → OkArms as)
    (motive_9 := fun is => occInstrs is = [] → OkStmts is ∧ OkOperands is)
    (motive_10 := fun fs => occInits fs = [] → OkInits fs)
    (motive_11 := fun as => occMatchArms as = [] → OkMatchArms as)
    (motive_12 := fun p => occBlock p.2 = [] → OkBlock p.2)
    (motive_13 := fun p => occOptInstr p.2 = [] → OkOptOperand p.2)
    (motive_14 := fun p => occBlock p.2 = [] → OkBlock p.2)
  case ifAnnotation => intro c t el _ _ h; simp [occDesc] at h
  all_goals intros
  all_goals simp only [occDesc, occInstr, occArm, occBlock, occOptInstr, occOptBlock,
    occNamedBlocks, occArms, occInstrs, occInits, occMatchArms, List.append_eq_nil_iff] at *
  all_goals (try simp_all only [true_implies])
  all_goals try
    (refine desc_ok ?_ ?_
     · simp only [OkDesc] <;> simp_all
     · intros; simp)
  all_goals (try simp only [OkBlock, OkOptBlock, OkOptOperand, OkStmts, OkOperands, OkNamed,
    OkMatchArms, OkInits, OkArms])
  all_goals (try intros)
  all_goals (try simp only [OkArms])
  all_goals simp_all


theorem okStmts_of_nil (is : List (Instr Loc)) (h : occInstrs is = []) : OkStmts is := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    simp only [occInstrs, List.append_eq_nil_iff] at h
    exact ⟨(ok_of_occ_nil i h.1).1, ih h.2⟩

theorem guardsWF_of_attrs_nil {vs : Vars} {as : List Attribute} (h : occAttrs as = []) :
    GuardsWF vs as := by
  intro c hc
  simp [ComposeFields.attrGuards_nil h] at hc

/-! ## The profiles nest -/

/-- A non-conditional field with `occField f = []` and `occUnwalkedField f = []` (the form
`StmtGuards.plain` admits) meets `FieldWalkOk`. -/
theorem fieldWalkOk_of_plain {vs : Vars} {f : ModuleField Loc}
    (hnc : ∀ c th el, f ≠ .conditional c th el) (h0 : occField f = []) (hu : occUnwalkedField f = []) :
    FieldWalkOk vs f := by
  cases f with
  | func n t sg b a =>
    obtain ⟨l, body⟩ := b
    simp only [occField, List.append_eq_nil_iff] at h0
    exact ⟨fun c hc => by simp [h0.1] at hc, okStmts_of_nil body h0.1,
      guardsWF_of_attrs_nil h0.2⟩
  | global n mu t i a =>
    simp only [occField, List.append_eq_nil_iff] at h0
    exact ⟨fun c hc => by simp [h0.1] at hc, (ok_of_occ_nil i h0.1).2,
      guardsWF_of_attrs_nil h0.2⟩
  | tag n t sg a => simp only [occField] at h0; exact guardsWF_of_attrs_nil h0
  | memory n at_ l p sh d a =>
    simp only [occField, List.append_eq_nil_iff] at h0; exact guardsWF_of_attrs_nil h0.2
  | table n at_ r l i a =>
    simp only [occField, List.append_eq_nil_iff] at h0; exact guardsWF_of_attrs_nil h0.2
  | data _ _ _ _ => trivial
  | elem _ _ _ _ _ => trivial
  | import_ md d => simp only [occField, occDecl] at h0; exact guardsWF_of_attrs_nil h0
  | importGroup md ds =>
    simp only [occField] at h0
    intro d hd
    apply guardsWF_of_attrs_nil
    have : occDecl d = [] := by
      simp only [occDecls, List.flatMap_eq_nil_iff] at h0; exact h0 d hd
    simpa [occDecl] using this
  | moduleAnnotation a =>
    simp only [occUnwalkedField] at hu
    intro c hc; simp [hu] at hc
  | type_ r => trivial
  | typeAlias n t => trivial
  | conditional c th el => exact absurd rfl (hnc c th el)

/-- `StmtGuards` is included in `AttrGuards`. -/
theorem stmtGuards_attrGuards {vs : Vars} {m : Module Loc} (h : StmtGuards vs m) : AttrGuards vs m := by
  induction h with
  | nil => exact .nil
  | plain hnc h0 hu _ ih => exact .field (fieldWalkOk_of_plain hnc h0 hu) ih
  | func hw hok ha _ ih => exact .field ⟨hw, hok, guardsWF_of_attrs_nil ha⟩ ih
  | global hw hok ha _ ih => exact .field ⟨hw, hok, guardsWF_of_attrs_nil ha⟩ ih
  | cond hc _ _ _ iht ihe ihr => exact .cond hc iht ihe ihr

/-- `FieldGuards` is included in `AttrGuards`. -/
theorem fieldGuards_attrGuards {vs : Vars} {m : Module Loc} (h : FieldGuards vs m) : AttrGuards vs m :=
  stmtGuards_attrGuards (ComposeStmts.fieldGuards_stmtGuards h)

/-- The inclusion is strict: `exAttrModule` (guarded `export` attributes) is in
`AttrGuards` but not in `StmtGuards`. -/
theorem exAttrModule_not_stmtGuards : ¬ StmtGuards exVars exAttrModule := by
  intro h
  simp only [exAttrModule] at h
  cases h <;> simp_all [occField, occAttrs, occAttr, occInstrs, occInstr, occDesc, occBlock, occOptBlock]

/-- An inhabited instance through the inclusion: the statement-guard witness. -/
theorem exStmtModule_attrGuards : AttrGuards exVars exStmtModule :=
  stmtGuards_attrGuards ComposeStmts.exStmtModule_guards

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.Profiles
