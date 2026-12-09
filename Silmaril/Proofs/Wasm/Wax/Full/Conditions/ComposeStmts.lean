module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.ComposeFields
import Mathlib.Tactic.CasesM

@[expose] public section

/-! # Proofs: two specializations are one, with statement-level guards

Proofs of `Conditions.Thms.specialize_compose_stmts_ok`. One `Instr.rec` induction
(`compose_instr`) relates, for every walk of `Preprocess` (`specInstr`, `specOne`,
`specDesc`, `specBody`, …), the first pass, the second pass on its result, and the
combined pass (`Rel`), under `OkStmt`/`OkOperand`: statement lists (where a selected
branch's statements are spliced into the enclosing list) and operand positions (where an
`#[if]` is an internal error) are separate premises. A statement `#[if]` is decided, or left
residual, by `Compose.compose` on its guard; a non-`#[if]` instruction keeps its constructor
(`desc_combo`: the second pass of an `#[if]` would throw, so the first pass's result is
none). Fields extend `ComposeFields.fields_compose` with function bodies and global
initializers (`fields_compose_stmt`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.ComposeStmts

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions

/-- The first pass `x₁` succeeds with some `r`, the second pass `f₂ r` is the combined pass
`x`, and the combined pass succeeds. -/
abbrev Rel {α β : Type} (x₁ : SpecM α) (f₂ : α → SpecM β) (x : SpecM β) : Prop :=
  ∃ r, x₁ = pure r ∧ f₂ r = x ∧ ∃ r', x = pure r'

/-- Every condition of `l` is well-formed. -/
def AllWF (vs : Vars) (l : List Cond) : Prop := ∀ c ∈ l, WellFormed vs c

theorem allWF_append {vs : Vars} {a b : List Cond} : AllWF vs (a ++ b) ↔ AllWF vs a ∧ AllWF vs b := by
  simp only [AllWF, List.mem_append, or_imp, forall_and]

theorem allWF_cons {vs : Vars} {c : Cond} {l : List Cond} :
    AllWF vs (c :: l) ↔ WellFormed vs c ∧ AllWF vs l := by
  simp [AllWF]

theorem specInstrs_append (e : List (String × CondValue)) (a b : List (Instr Loc)) :
    specInstrs e (a ++ b) = (do let xs ← specInstrs e a; let ys ← specInstrs e b; pure (xs ++ ys)) := by
  induction a with
  | nil => simp [specInstrs]
  | cons x a ih =>
    simp only [List.cons_append, specInstrs, ih, bind_assoc, pure_bind]
    simp [List.append_assoc]

theorem throw_ne_pure {α : Type} (msg : String) (a : α) : (throw msg : SpecM α) ≠ pure a := by
  intro h
  have := congrArg (fun m => StateT.run m #[]) h
  change (Except.error msg : Except String (α × Array String)) = Except.ok (a, #[]) at this
  cases this

section
variable (e : List (String × CondValue)) {d : InstrDesc Loc} (info : Loc) (hints : Hints)
  (hnot : ∀ c t el, d ≠ .ifAnnotation c t el)
include hnot

theorem specInstr_mk : specInstr e (.mk d info hints) = (do let d' ← specDesc e d; pure [.mk d' info hints]) := by
  rw [specInstr.eq_def]
  split
  · simp_all
  · simp only [Instr.mk.injEq] at *; obtain ⟨rfl, rfl, rfl⟩ := ‹_ ∧ _ ∧ _›; rfl

theorem specOne_mk : specOne e (.mk d info hints) = (do let d' ← specDesc e d; pure (.mk d' info hints)) := by
  rw [specOne.eq_def]
  split
  · simp_all
  · simp only [Instr.mk.injEq] at *; obtain ⟨rfl, rfl, rfl⟩ := ‹_ ∧ _ ∧ _›; rfl

theorem okStmt_mk : OkStmt (.mk d info hints) = OkDesc d := by
  rw [OkStmt.eq_def]
  split
  · simp_all
  · simp only [Instr.mk.injEq] at *; obtain ⟨rfl, rfl, rfl⟩ := ‹_ ∧ _ ∧ _›; rfl

theorem okOperand_mk : OkOperand (.mk d info hints) = OkDesc d := by
  rw [OkOperand.eq_def]
  split
  · simp_all
  · simp only [Instr.mk.injEq] at *; obtain ⟨rfl, rfl, rfl⟩ := ‹_ ∧ _ ∧ _›; rfl

end

theorem specInstr_if (e : List (String × CondValue)) (c : Cond) (t : Located (List (Instr Loc)))
    (el : Option (Located (List (Instr Loc)))) (info : Loc) (hints : Hints) {r : CondResult}
    (hr : specEval e c = pure r) :
    specInstr e (.mk (.ifAnnotation c t el) info hints) = (match r with
      | .true_ => specBodyInstrs e t
      | .false_ => (match el with | some b => specBodyInstrs e b | none => pure [])
      | .residual c' => do
        let t' ← specBody e t
        let e' ← specBodyOpt e el
        pure [.mk (.ifAnnotation c' t' e') info hints]) := by
  rw [specInstr.eq_def]; simp only [hr, pure_bind]; cases r <;> rfl

theorem spec_pure_inj {α : Type} {a b : α} (h : (pure a : SpecM α) = pure b) : a = b := by
  have := congrArg (fun m => StateT.run m #[]) h
  change (Except.ok (a, #[]) : Except String (α × Array String)) = Except.ok (b, #[]) at this
  cases this; rfl

theorem spec_pure_eq_iff {α : Type} {a b : α} : (pure a : SpecM α) = pure b ↔ a = b :=
  ⟨spec_pure_inj, fun h => h ▸ rfl⟩

theorem specBody_eq (e : List (String × CondValue)) (tl : List (Instr Loc)) (tloc : Loc)
    {r : List (Instr Loc)} (h : specBodyInstrs e ⟨tl, tloc⟩ = pure r) :
    specBody e ⟨tl, tloc⟩ = pure ⟨r, tloc⟩ := by
  simp only [specBodyInstrs] at h; simp [specBody, h]

/-- A non-`#[if]` instruction: its statement and operand walks follow its description's. -/
theorem desc_combo {e₁ e₂ e : List (String × CondValue)} {d : InstrDesc Loc}
    (hnot : ∀ c t el, d ≠ .ifAnnotation c t el)
    (hd : OkDesc d → Rel (specDesc e₁ d) (specDesc e₂) (specDesc e d)) :
    (OkDesc d → Rel (specDesc e₁ d) (specDesc e₂) (specDesc e d)) ∧
    ∀ info hints,
      (OkStmt (.mk d info hints) →
        Rel (specInstr e₁ (.mk d info hints)) (specInstrs e₂) (specInstr e (.mk d info hints))) ∧
      (OkOperand (.mk d info hints) →
        Rel (specOne e₁ (.mk d info hints)) (specOne e₂) (specOne e (.mk d info hints))) := by
  refine ⟨hd, fun info hints => ⟨fun hs => ?_, fun ho => ?_⟩⟩
  all_goals
    obtain ⟨r, h1, h2, r', h3⟩ := hd (by first
      | (rw [okStmt_mk info hints hnot] at hs; exact hs)
      | (rw [okOperand_mk info hints hnot] at ho; exact ho))
    -- the first pass keeps the constructor: `specDesc e₂ r` succeeds, so `r` is no `#[if]`
    have hr : ∀ c t el, r ≠ .ifAnnotation c t el := by
      rintro c t el rfl
      rw [h3] at h2
      simp only [specDesc] at h2
      exact throw_ne_pure _ _ h2
  · refine ⟨[.mk r info hints], ?_, ?_, [.mk r' info hints], ?_⟩
    · simp [specInstr_mk e₁ info hints hnot, h1]
    · simp [specInstrs, specInstr_mk e₂ info hints hr, h2, specInstr_mk e info hints hnot]
    · simp [specInstr_mk e info hints hnot, h3]
  · refine ⟨.mk r info hints, ?_, ?_, .mk r' info hints, ?_⟩
    · simp [specOne_mk e₁ info hints hnot, h1]
    · simp [specOne_mk e₂ info hints hr, h2, specOne_mk e info hints hnot]
    · simp [specOne_mk e info hints hnot, h3]

theorem rel_intro {α β : Type} {x₁ : SpecM α} {f₂ : α → SpecM β} {x : SpecM β} {r : α} {r' : β}
    (h1 : x₁ = pure r) (h2 : f₂ r = x) (h3 : x = pure r') : Rel x₁ f₂ x := ⟨r, h1, h2, r', h3⟩

/-- One description case: discharge the statement/operand wrappers, split the
hypotheses, and close the three equations of `Rel` by the production equations. -/
macro "desc_case" : tactic => `(tactic| (
  refine desc_combo (fun _ _ _ => ?_) ?_
  · simp
  · intro hok
    simp only [OkDesc] at hok
    try casesm* _ ∧ _
    try simp_all only [true_implies]
    simp only [Rel] at *
    try casesm* _ ∧ _, ∃ _, _
    apply rel_intro
    · (try simp_all [specDesc]) <;> rfl
    · simp_all [specDesc]
    · (try simp_all [specDesc]) <;> rfl))

/-- A guard's three evaluations, abstracted: the first pass (`e₁`) answers `r₁`, the
combined bindings (`E`) answer `r`, and the second pass (`e₂`) on a residual `r₁` answers `r`
(`Compose.Sec`). Composition is the instance `E = e₁ ++ e₂` (`Compose.compose`), idempotence
the instance `e₁ = e₂ = E` (`Idem.fixed`). -/
def QGen (e₁ e₂ E : List (String × CondValue)) (c : Cond) : Prop :=
  ∃ r₁ r, (∀ d, (evalCondM e₁ c).run d = pure (r₁, d)) ∧
    (∀ d, (evalCondM E c).run d = pure (r, d)) ∧ Compose.Sec e₂ r₁ r ∧
    ∀ c', r₁ = .residual c' → isLiteral c' = false

section
variable {vs : Vars} {e₁ e₂ E : List (String × CondValue)}
  (hq : ∀ c, WellFormed vs c → QGen e₁ e₂ E c)
include hq

theorem compose_instr_gen (y : Instr Loc) : AllWF vs (occInstr y) →
    (OkStmt y → Rel (specInstr e₁ y) (specInstrs e₂) (specInstr E y)) ∧
    (OkOperand y → Rel (specOne e₁ y) (specOne e₂) (specOne E y)) := by
  apply Instr.rec
    (motive_1 := fun d => AllWF vs (occDesc d) →
      (OkDesc d → Rel (specDesc e₁ d) (specDesc e₂) (specDesc E d)) ∧
      ∀ info hints,
        (OkStmt (.mk d info hints) →
          Rel (specInstr e₁ (.mk d info hints)) (specInstrs e₂) (specInstr E (.mk d info hints))) ∧
        (OkOperand (.mk d info hints) →
          Rel (specOne e₁ (.mk d info hints)) (specOne e₂) (specOne E (.mk d info hints))))
    (motive_2 := fun y => AllWF vs (occInstr y) →
      (OkStmt y → Rel (specInstr e₁ y) (specInstrs e₂) (specInstr E y)) ∧
      (OkOperand y → Rel (specOne e₁ y) (specOne e₂) (specOne E y)))
    (motive_3 := fun a => AllWF vs (occArm a) → ∀ rest, OkArms (a :: rest) → OkArms rest ∧
      (Rel (specArms e₁ rest) (specArms e₂) (specArms E rest) →
        Rel (specArms e₁ (a :: rest)) (specArms e₂) (specArms E (a :: rest))))
    (motive_4 := fun b => AllWF vs (occBlock b) → OkBlock b →
      Rel (specBody e₁ b) (specBody e₂) (specBody E b) ∧
      Rel (specBodyInstrs e₁ b) (specInstrs e₂) (specBodyInstrs E b))
    (motive_5 := fun o => AllWF vs (occOptInstr o) → OkOptOperand o →
      Rel (specOneOpt e₁ o) (specOneOpt e₂) (specOneOpt E o))
    (motive_6 := fun o => AllWF vs (occOptBlock o) → OkOptBlock o →
      Rel (specBodyOpt e₁ o) (specBodyOpt e₂) (specBodyOpt E o) ∧
      Rel (match o with | some b => specBodyInstrs e₁ b | none => pure []) (specInstrs e₂)
        (match o with | some b => specBodyInstrs E b | none => pure []))
    (motive_7 := fun bs => AllWF vs (occNamedBlocks bs) → OkNamed bs →
      Rel (specLabelledBodies e₁ bs) (specLabelledBodies e₂) (specLabelledBodies E bs))
    (motive_8 := fun as => AllWF vs (occArms as) → OkArms as →
      Rel (specArms e₁ as) (specArms e₂) (specArms E as))
    (motive_9 := fun is => AllWF vs (occInstrs is) →
      (OkStmts is → Rel (specInstrs e₁ is) (specInstrs e₂) (specInstrs E is)) ∧
      (OkOperands is → Rel (specOnes e₁ is) (specOnes e₂) (specOnes E is)))
    (motive_10 := fun fs => AllWF vs (occInits fs) → OkInits fs →
      Rel (specStructFields e₁ fs) (specStructFields e₂) (specStructFields E fs))
    (motive_11 := fun as => AllWF vs (occMatchArms as) → OkMatchArms as →
      Rel (specMatchArms e₁ as) (specMatchArms e₂) (specMatchArms E as))
    (motive_12 := fun p => AllWF vs (occBlock p.2) → OkBlock p.2 →
      Rel (specBody e₁ p.2) (specBody e₂) (specBody E p.2))
    (motive_13 := fun p => AllWF vs (occOptInstr p.2) → OkOptOperand p.2 →
      Rel (specOneOpt e₁ p.2) (specOneOpt e₂) (specOneOpt E p.2))
    (motive_14 := fun p => AllWF vs (occBlock p.2) → OkBlock p.2 →
      Rel (specBody e₁ p.2) (specBody e₂) (specBody E p.2))
  case ifAnnotation =>
    intro c t el iht ihe hwf
    refine ⟨fun h => by simp [OkDesc] at h, fun info hints => ⟨fun hok => ?_, fun ho => by
      simp [OkOperand] at ho⟩⟩
    simp only [OkStmt] at hok
    simp only [occDesc, allWF_append, allWF_cons] at hwf
    have hc : WellFormed vs c := hwf.1.1.1
    obtain ⟨ht1, ⟨tr, htr1, htr2, tr', htr3⟩⟩ := iht hwf.1.2 hok.1
    obtain ⟨he1, ⟨er, her1, her2, er', her3⟩⟩ := ihe hwf.2 hok.2
    obtain ⟨tb, htb1, htb2, tb', htb3⟩ := ht1
    obtain ⟨eb, heb1, heb2, eb', heb3⟩ := he1
    obtain ⟨q₁, q, hq1, hq2, hqs, _⟩ := hq c hc
    have hs1 := ComposeFields.specEval_pure hq1
    have hs := ComposeFields.specEval_pure hq2
    obtain ⟨tl, tloc⟩ := t
    have htb : tb = ⟨tr, tloc⟩ := by
      rw [specBody_eq _ _ _ htr1] at htb1; exact (spec_pure_inj htb1).symm
    have htb' : tb' = ⟨tr', tloc⟩ := by
      rw [specBody_eq _ _ _ htr3] at htb3; exact (spec_pure_inj htb3).symm
    subst htb htb'
    cases q₁ with
    | true_ =>
      simp only [Compose.Sec] at hqs; subst hqs
      rw [specInstr_if _ _ _ _ _ _ hs1, specInstr_if _ _ _ _ _ _ hs]
      exact ⟨tr, htr1, htr2, tr', htr3⟩
    | false_ =>
      simp only [Compose.Sec] at hqs; subst hqs
      rw [specInstr_if _ _ _ _ _ _ hs1, specInstr_if _ _ _ _ _ _ hs]
      exact ⟨er, her1, her2, er', her3⟩
    | residual c' =>
      have hs2 := ComposeFields.specEval_pure hqs
      rw [specInstr_if _ _ _ _ _ _ hs1, specInstr_if _ _ _ _ _ _ hs]
      have hres : specInstrs e₂ [.mk (.ifAnnotation c' ⟨tr, tloc⟩ eb) info hints] =
          (do let ys ← specInstr e₂ (.mk (.ifAnnotation c' ⟨tr, tloc⟩ eb) info hints); pure (ys ++ [])) := by
        simp [specInstrs]
      cases q with
      | true_ =>
        refine ⟨[.mk (.ifAnnotation c' ⟨tr, tloc⟩ eb) info hints], by simp [htb1, heb1], ?_, tr', htr3⟩
        rw [hres, specInstr_if _ _ _ _ _ _ hs2]
        simp only [specBodyInstrs] at htr2 ⊢
        simp [htr2]
      | false_ =>
        refine ⟨[.mk (.ifAnnotation c' ⟨tr, tloc⟩ eb) info hints], by simp [htb1, heb1], ?_, er', her3⟩
        rw [hres, specInstr_if _ _ _ _ _ _ hs2]
        cases el with
        | none =>
          simp only [specBodyOpt] at heb1
          have := spec_pure_inj heb1; subst this
          simp only at her1 her2 her3
          have := spec_pure_inj her1; subst this
          simp
        | some b =>
          obtain ⟨bl, bloc⟩ := b
          simp only at her1 her2 her3
          simp only [specBodyOpt] at heb1
          rw [specBody_eq _ _ _ her1, pure_bind] at heb1
          have := spec_pure_inj heb1; subst this
          simp only [specBodyInstrs] at her2 ⊢
          simp [her2]
      | residual c'' =>
        refine ⟨[.mk (.ifAnnotation c' ⟨tr, tloc⟩ eb) info hints], by simp [htb1, heb1], ?_,
          [.mk (.ifAnnotation c'' ⟨tr', tloc⟩ eb') info hints], by simp [htb3, heb3]⟩
        rw [hres, specInstr_if _ _ _ _ _ _ hs2]
        simp [htb2, htb3, heb2, heb3]
  all_goals intros
  all_goals simp only [occDesc, occInstr, occArm, occBlock, occOptInstr, occOptBlock,
    occNamedBlocks, occArms, occInstrs, occInits, occMatchArms, allWF_append] at *
  all_goals (try simp_all only [true_implies])
  all_goals try desc_case
  -- lists, options and pairs
  all_goals (try simp only [OkBlock, OkOptBlock, OkOptOperand, OkStmts, OkOperands, OkNamed,
    OkMatchArms, OkInits, OkArms] at *)
  all_goals (try casesm* _ ∧ _)
  all_goals (try simp_all only [true_implies])
  all_goals simp only [Rel] at *
  all_goals (try casesm* _ ∧ _, ∃ _, _)
  all_goals (try refine And.intro ?_ ?_)
  all_goals (try intro)
  all_goals (try simp_all only [true_implies])
  all_goals (try casesm* _ ∧ _, ∃ _, _)
  all_goals (try casesm* _ × _)
  all_goals apply rel_intro
  all_goals first
    | rfl
    | (simp_all [specBody, specBodyInstrs, specBodyOpt, specOneOpt, specInstrs, specOnes,
        specLabelledBodies, specArms, specStructFields, specMatchArms, specInstrs_append]; done)
    | (simp_all [specBody, specBodyInstrs, specBodyOpt, specOneOpt, specInstrs, specOnes,
        specLabelledBodies, specArms, specStructFields, specMatchArms]; rfl)


theorem compose_instrs_gen (is : List (Instr Loc)) (hwf : AllWF vs (occInstrs is)) (hok : OkStmts is) :
    Rel (specInstrs e₁ is) (specInstrs e₂) (specInstrs E is) := by
  induction is with
  | nil => exact rel_intro (r := []) (r' := []) (by simp [specInstrs]) (by simp [specInstrs]) (by simp [specInstrs])
  | cons i is ih =>
    simp only [occInstrs, allWF_append] at hwf
    simp only [OkStmts] at hok
    obtain ⟨x₁, hx1, hx2, x', hx3⟩ := (compose_instr_gen hq i hwf.1).1 hok.1
    obtain ⟨xs₁, hxs1, hxs2, xs', hxs3⟩ := ih hwf.2 hok.2
    refine rel_intro (r := x₁ ++ xs₁) (r' := x' ++ xs') ?_ ?_ ?_
    · simp [specInstrs, hx1, hxs1]
    · rw [specInstrs_append]; simp [specInstrs, hx2, hxs2, hx3, hxs3]
    · simp [specInstrs, hx3, hxs3]

theorem fields_compose_stmt_gen
    {fs : List (Located (ModuleField Loc))} (h : StmtGuards vs fs) :
    ∃ fs₁ fs', specFields e₁ fs = pure fs₁ ∧ specFields e₂ fs₁ = pure fs' ∧
      specFields E fs = pure fs' := by
  induction h with
  | nil => exact ⟨[], [], by simp [specFields], by simp [specFields], by simp [specFields]⟩
  | @plain f loc rest hnc h0 hu _ ih =>
    obtain ⟨r₁, r', h1, h2, h3⟩ := ih
    refine ⟨⟨f, loc⟩ :: r₁, ⟨f, loc⟩ :: r', ?_, ?_, ?_⟩
    · simp [specFields, ComposeFields.spec_id_field e₁ f hnc h0 hu loc, h1]
    · simp [specFields, ComposeFields.spec_id_field e₂ f hnc h0 hu loc, h2]
    · simp [specFields, ComposeFields.spec_id_field _ f hnc h0 hu loc, h3]
  | @func n t sg l body a loc rest hwf hok ha _ ih =>
    obtain ⟨r₁, r', h1, h2, h3⟩ := ih
    obtain ⟨b₁, hb1, hb2, b', hb3⟩ := compose_instrs_gen hq body hwf hok
    have hsa := fun e => ComposeFields.spec_id_attrs e a ha
    refine ⟨⟨.func n t sg (l, b₁) a, loc⟩ :: r₁, ⟨.func n t sg (l, b') a, loc⟩ :: r', ?_, ?_, ?_⟩
    · simp [specFields, specField, hb1, hsa, h1]
    · simp [specFields, specField, hb2, hb3, hsa, h2]
    · simp [specFields, specField, hb3, hsa, h3]
  | @global n mu t init a loc rest hwf hok ha _ ih =>
    obtain ⟨r₁, r', h1, h2, h3⟩ := ih
    obtain ⟨i₁, hi1, hi2, i', hi3⟩ := (compose_instr_gen hq init hwf).2 hok
    have hsa := fun e => ComposeFields.spec_id_attrs e a ha
    refine ⟨⟨.global n mu t i₁ a, loc⟩ :: r₁, ⟨.global n mu t i' a, loc⟩ :: r', ?_, ?_, ?_⟩
    · simp [specFields, specField, hi1, hsa, h1]
    · simp [specFields, specField, hi2, hi3, hsa, h2]
    · simp [specFields, specField, hi3, hsa, h3]
  | @cond c th el loc rest hc _ _ _ iht ihe ihr =>
    obtain ⟨t₁, t', ht1, ht2, ht3⟩ := iht
    obtain ⟨tl, tloc⟩ := th
    simp only at ht1 ht3
    obtain ⟨r₁, r', hr1, hr2, hr3⟩ := ihr
    obtain ⟨q₁, q, hq1, hq2, hqs, _⟩ := hq c hc
    have he1 := ComposeFields.specEval_pure hq1
    have he := ComposeFields.specEval_pure hq2
    -- the else branch, if any
    have hel : ∃ b₁ b' el₁ el',
        (match el with | some b => specFieldsBody e₁ b | none => pure []) = pure b₁ ∧
        specFields e₂ b₁ = pure b' ∧
        (match el with | some b => specFieldsBody E b | none => pure []) = pure b' ∧
        specFieldsOpt e₁ el = pure el₁ ∧ specFieldsOpt e₂ el₁ = pure el' ∧
        specFieldsOpt E el = pure el' ∧
        (match el₁ with | some b => specFieldsBody e₂ b | none => pure []) = pure b' := by
      cases el with
      | none =>
        exact ⟨[], [], none, none, rfl, by simp [specFields], rfl, by simp [specFieldsOpt],
          by simp [specFieldsOpt], by simp [specFieldsOpt], rfl⟩
      | some b =>
        obtain ⟨b₁, b', hb1, hb2, hb3⟩ := ihe b rfl
        obtain ⟨bl, bloc⟩ := b
        simp only at hb1 hb3
        exact ⟨b₁, b', some ⟨b₁, bloc⟩, some ⟨b', bloc⟩, by simp [specFieldsBody, hb1], hb2,
          by simp [specFieldsBody, hb3], by simp [specFieldsOpt, specFieldsLocated, hb1],
          by simp [specFieldsOpt, specFieldsLocated, hb2], by simp [specFieldsOpt, specFieldsLocated, hb3],
          by simp [specFieldsBody, hb2]⟩
    obtain ⟨b₁, b', el₁, el', hb1, hb2, hb3, ho1, ho2, ho3, hb2'⟩ := hel
    cases q₁ with
    | true_ =>
      simp only [Compose.Sec] at hqs; subst hqs
      refine ⟨t₁ ++ r₁, t' ++ r', ?_, ?_, ?_⟩
      · simp [specFields, ComposeFields.spec_cond_true _ _ _ _ _ he1, specFieldsBody, ht1, hr1]
      · rw [ComposeFields.specFields_append]; simp [ht2, hr2]
      · simp [specFields, ComposeFields.spec_cond_true _ _ _ _ _ he, specFieldsBody, ht3, hr3]
    | false_ =>
      simp only [Compose.Sec] at hqs; subst hqs
      refine ⟨b₁ ++ r₁, b' ++ r', ?_, ?_, ?_⟩
      · rw [specFields, ComposeFields.spec_cond_false _ _ _ _ _ he1]
        cases el <;> simp_all [spec_pure_eq_iff]
      · rw [ComposeFields.specFields_append]; simp [hb2, hr2]
      · rw [specFields, ComposeFields.spec_cond_false _ _ _ _ _ he]
        cases el <;> simp_all [spec_pure_eq_iff]
    | residual c' =>
      have he2 := ComposeFields.specEval_pure hqs
      have hfirst : specFields e₁ (⟨.conditional c ⟨tl, tloc⟩ el, loc⟩ :: rest) =
          pure (⟨.conditional c' ⟨t₁, tloc⟩ el₁, loc⟩ :: r₁) := by
        simp [specFields, ComposeFields.spec_cond_res _ _ _ _ _ he1, specFieldsLocated, ht1, ho1, hr1]
      cases q with
      | true_ =>
        refine ⟨_, t' ++ r', hfirst, ?_, ?_⟩
        · simp [specFields, ComposeFields.spec_cond_true _ _ _ _ _ he2, specFieldsBody, ht2, hr2]
        · simp [specFields, ComposeFields.spec_cond_true _ _ _ _ _ he, specFieldsBody, ht3, hr3]
      | false_ =>
        refine ⟨_, b' ++ r', hfirst, ?_, ?_⟩
        · rw [specFields, ComposeFields.spec_cond_false _ _ _ _ _ he2]
          cases el₁ <;> simp_all [spec_pure_eq_iff]
        · rw [specFields, ComposeFields.spec_cond_false _ _ _ _ _ he]
          cases el <;> simp_all [spec_pure_eq_iff]
      | residual c'' =>
        refine ⟨_, ⟨.conditional c'' ⟨t', tloc⟩ el', loc⟩ :: r', hfirst, ?_, ?_⟩
        · simp [specFields, ComposeFields.spec_cond_res _ _ _ _ _ he2, specFieldsLocated, ht2, ho2, hr2]
        · simp [specFields, ComposeFields.spec_cond_res _ _ _ _ _ he, specFieldsLocated, ht3, ho3, hr3]


end


section
variable {vs : Vars} {e₁ e₂ : List (String × CondValue)}
  (hdis : Compose.Disjoint e₁ e₂) (hk : Compose.Kinded vs (e₁ ++ e₂))
include hdis hk

theorem qgen_compose : ∀ c, WellFormed vs c → QGen e₁ e₂ (e₁ ++ e₂) c :=
  fun _ hc => Compose.compose hdis hk hc

theorem compose_instr (y : Instr Loc) (hwf : AllWF vs (occInstr y)) :
    (OkStmt y → Rel (specInstr e₁ y) (specInstrs e₂) (specInstr (e₁ ++ e₂) y)) ∧
    (OkOperand y → Rel (specOne e₁ y) (specOne e₂) (specOne (e₁ ++ e₂) y)) :=
  compose_instr_gen (qgen_compose hdis hk) y hwf

theorem compose_instrs (is : List (Instr Loc)) (hwf : AllWF vs (occInstrs is)) (hok : OkStmts is) :
    Rel (specInstrs e₁ is) (specInstrs e₂) (specInstrs (e₁ ++ e₂) is) :=
  compose_instrs_gen (qgen_compose hdis hk) is hwf hok

theorem fields_compose_stmt {fs : List (Located (ModuleField Loc))} (h : StmtGuards vs fs) :
    ∃ fs₁ fs', specFields e₁ fs = pure fs₁ ∧ specFields e₂ fs₁ = pure fs' ∧
      specFields (e₁ ++ e₂) fs = pure fs' :=
  fields_compose_stmt_gen (qgen_compose hdis hk) h

end


/-- **Two specializations are one** with statement-level guards: every step succeeds, at
exact `Module Loc` equality. -/
theorem specialize_compose_stmts_ok {vs : Vars} {e₁ e₂ : List (String × CondValue)}
    (hdis : Compose.Disjoint e₁ e₂) (hk : Compose.Kinded vs (e₁ ++ e₂)) {m : Module Loc}
    (h : StmtGuards vs m) :
    ∃ m₁ m', specialize e₁ m = .ok m₁ ∧ specialize e₂ m₁ = .ok m' ∧
      specialize (e₁ ++ e₂) m = .ok m' := by
  by_cases h1 : e₁ = []
  · subst h1
    by_cases h2 : e₂ = []
    · subst h2; exact ⟨m, m, rfl, rfl, rfl⟩
    obtain ⟨_, fs', _, _, hp3⟩ := fields_compose_stmt hdis hk h
    have := ComposeFields.specialize_of_pure (by simpa using h2) hp3
    exact ⟨m, fs', rfl, by simpa using this, this⟩
  by_cases h2 : e₂ = []
  · subst h2
    obtain ⟨fs₁, _, hp, _, _⟩ := fields_compose_stmt hdis hk h
    refine ⟨fs₁, fs₁, ComposeFields.specialize_of_pure h1 hp, rfl, ?_⟩
    simpa using ComposeFields.specialize_of_pure h1 hp
  obtain ⟨fs₁, fs', hp1, hp2, hp3⟩ := fields_compose_stmt hdis hk h
  exact ⟨fs₁, fs', ComposeFields.specialize_of_pure h1 hp1, ComposeFields.specialize_of_pure h2 hp2,
    ComposeFields.specialize_of_pure (by simp [h1]) hp3⟩

/-- `FieldGuards` is included in `StmtGuards`: the same constructors. -/
theorem fieldGuards_stmtGuards {vs : Vars} {m : Module Loc} (h : FieldGuards vs m) :
    StmtGuards vs m := by
  induction h with
  | nil => exact .nil
  | plain hnc h0 hu _ ih => exact .plain hnc h0 hu ih
  | cond hc _ _ _ iht ihe ihr => exact .cond hc iht ihe ihr

/-! ## A concrete instance with nested statement guards -/

theorem exVars_a : List.lookup "a" exVars = some { kind := .bool } := by simp [exVars]
theorem exVars_b : List.lookup "b" exVars = some { kind := .bool } := by
  simp [exVars, List.lookup, show ("b" == "a") = false from by decide]

theorem exStmtModule_guards : StmtGuards exVars exStmtModule := by
  refine .func ?_ ?_ rfl .nil
  · intro c hc
    simp [occInstrs, occInstr, occDesc, occBlock, occOptBlock] at hc
    rcases hc with rfl | rfl
    · exact .var exVars_a rfl
    · exact .var exVars_b rfl
  · simp [OkStmts, OkStmt, OkBlock, OkOptBlock, OkDesc]

/-- The law on that module: `b := false`, then `a := true`. -/
theorem exStmtModule_compose :
    ∃ m₁ m', specialize [("b", .bool false)] exStmtModule = .ok m₁ ∧
      specialize [("a", .bool true)] m₁ = .ok m' ∧
      specialize ([("b", .bool false)] ++ [("a", .bool true)]) exStmtModule = .ok m' := by
  apply specialize_compose_stmts_ok _ _ exStmtModule_guards
  · intro x hx
    by_cases hb : x = "b"
    · subst hb; simp [lookupDefine]
    · simp [lookupDefine] at hx; exact absurd hx.symm hb
  · intro x i v hi hv
    have hv' : (x = "a" ∧ v = .bool true) ∨ (x = "b" ∧ v = .bool false) := by
      by_cases ha : x = "a"
      · subst ha; simp [lookupDefine] at hv; exact .inl ⟨rfl, hv.symm⟩
      · by_cases hb : x = "b"
        · subst hb; simp [lookupDefine] at hv; exact .inr ⟨rfl, hv.symm⟩
        · have h1 : ("a" = x) = False := by simp; exact fun h => ha h.symm
          have h2 : ("b" = x) = False := by simp; exact fun h => hb h.symm
          simp [lookupDefine, h1, h2] at hv
    rcases hv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [exVars_a] at hi; cases hi; rfl
    · rw [exVars_b] at hi; cases hi; rfl

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.ComposeStmts
