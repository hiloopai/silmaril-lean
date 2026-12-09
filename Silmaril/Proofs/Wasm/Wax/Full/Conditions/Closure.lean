module

public import Silmaril.Wasm.Wax.Full.Conditions.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Conditions.Idem
import Mathlib.Tactic.CasesM

@[expose] public section

/-! # Proofs: specialization maps `AttrGuards` into itself

Proofs of `Conditions.Thms.specialize_attrGuards` and `evalCond_residual_wf`.
`residual_wf`, by induction on `WellFormed` (as `Idem.fixed`): under well-kinded bindings a
residual answer is well-formed and non-literal. The walk is one `Instr.rec` induction
(`instr_cl`), with the same motives as `ComposeStmts.compose_instr_gen` but an output
invariant in place of the second pass: well-formed guards, and every `#[if]` in a statement
position (`OkStmt`/`OkOperand`). A decided statement `#[if]` splices a statement list
(`okStmts_append`, `occInstrs_append`); a residual one keeps its specialized branches; a
non-`#[if]` keeps its constructor (`desc_cl`). Attributes (`attrs_cl`), fields
(`field_cl`, one field meeting `FieldWalkOk` again) and the `AttrGuards` induction
(`fields_cl`, with `attrGuards_append` for a spliced branch) are parametric in the guard
hypothesis, instantiated by `guard_cl`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Conditions.Closure

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions
open Compose (andWith orWith resOf foldAnd foldOr evalAnd_with evalOr_with andWith_false orWith_true
  andWith_noFalse orWith_noTrue not_run combine_true_right combine_false_right)
open ComposeStmts (AllWF allWF_append allWF_cons spec_pure_eq_iff)

/-! ## Residual guards are well-formed -/

/-- A guard's evaluation under `e`: a result without diagnostic, and a residual result is a
well-formed, non-literal condition. -/
def RW (vs : Vars) (e : List (String × CondValue)) (c : Cond) : Prop :=
  ∃ r, (∀ d, (evalCondM e c).run d = pure (r, d)) ∧
    ∀ c', r = .residual c' → WellFormed vs c' ∧ isLiteral c' = false

/-- The residual part of `RW`. -/
def ResWF (vs : Vars) (r : CondResult) : Prop :=
  ∀ c', r = .residual c' → WellFormed vs c' ∧ isLiteral c' = false

theorem resWF_ofBool {vs : Vars} (b : Bool) : ResWF vs (.ofBool b) := by
  intro c' h; cases b <;> cases h

theorem resWF_neg {vs : Vars} {r : CondResult} (h : ResWF vs r) : ResWF vs r.neg := by
  intro c' hc
  cases r with
  | true_ => cases hc
  | false_ => cases hc
  | residual x => cases hc; exact ⟨.not (h x rfl).1, rfl⟩

theorem resWF_self {vs : Vars} {c : Cond} (hc : WellFormed vs c) (hl : isLiteral c = false) :
    ResWF vs (.residual c) := by
  intro c' h; cases h; exact ⟨hc, hl⟩

/-- The residual list of an `all`/`any` loop: each element is well-formed and non-literal. -/
theorem resWF_list {vs : Vars} (f : Cond → CondResult) (l : List Cond)
    (h : ∀ c ∈ l, ResWF vs (f c)) :
    ∀ x ∈ l.filterMap (resOf ∘ f), WellFormed vs x ∧ isLiteral x = false := by
  intro x hx
  obtain ⟨c, hcl, hfx⟩ := List.mem_filterMap.mp hx
  have hf' : f c = .residual x := by
    simp only [Function.comp_apply] at hfx
    cases h : f c <;> simp_all [resOf]
  exact h c hcl x hf'

theorem resWF_foldAnd {vs : Vars} {L : List Cond} (h : ∀ x ∈ L, WellFormed vs x ∧ isLiteral x = false) :
    ResWF vs (foldAnd L) := by
  intro c' hc
  rcases L with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · cases hc
  · simp only [foldAnd] at hc; cases hc; exact h _ (by simp)
  · simp only [foldAnd] at hc; cases hc; exact ⟨.and (fun z hz => (h z hz).1), rfl⟩

theorem resWF_foldOr {vs : Vars} {L : List Cond} (h : ∀ x ∈ L, WellFormed vs x ∧ isLiteral x = false) :
    ResWF vs (foldOr L) := by
  intro c' hc
  rcases L with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · cases hc
  · simp only [foldOr] at hc; cases hc; exact h _ (by simp)
  · simp only [foldOr] at hc; cases hc; exact ⟨.or (fun z hz => (h z hz).1), rfl⟩

theorem rw_of_ofBool {vs : Vars} {e : List (String × CondValue)} {c : Cond} (b : Bool)
    (h : ∀ d, (evalCondM e c).run d = pure (.ofBool b, d)) : RW vs e c :=
  ⟨_, h, resWF_ofBool b⟩

section
variable {vs : Vars} {e : List (String × CondValue)} (hk : Compose.Kinded vs e)
include hk

/-- **Residual guards are well-formed**: under well-kinded bindings, a well-formed guard
evaluates without diagnostic, and a residual is well-formed and non-literal. -/
theorem residual_wf (c : Cond) (hc : WellFormed vs c) : RW vs e c := by
  induction hc with
  | @var v i hl hki =>
    cases h1 : lookupDefine e v.desc with
    | some val =>
      have := hk _ _ _ hl h1
      cases val with
      | bool b => exact ⟨_, fun d => by simp [evalCondM, h1], resWF_ofBool b⟩
      | _ => simp [kindOf, hki] at this
    | none => exact ⟨_, fun d => by simp [evalCondM, h1], resWF_self (.var hl hki) rfl⟩
  | @verL op v x y z i hl hki hx =>
    cases h1 : lookupDefine e v.desc with
    | some val =>
      have := hk _ _ _ hl h1
      cases val with
      | version a b c =>
        exact rw_of_ofBool (op.applyOrder (compareVersion ((a : Int), (b : Int), (c : Int)) (x, y, z)))
          (fun d => by simp [evalCondM, evalCmpLit, cmpVersion, h1])
      | _ => simp [kindOf, hki] at this
    | none => exact ⟨_, fun d => by simp [evalCondM, evalCmpLit, cmpVersion, h1],
        resWF_self (.verL (op := op) hl hki hx) rfl⟩
  | @verR op v x y z i hl hki hx =>
    cases h1 : lookupDefine e v.desc with
    | some val =>
      have := hk _ _ _ hl h1
      cases val with
      | version a b c =>
        exact rw_of_ofBool (op.swap.applyOrder (compareVersion ((a : Int), (b : Int), (c : Int)) (x, y, z)))
          (fun d => by simp [evalCondM, evalCmpLit, cmpVersion, h1])
      | _ => simp [kindOf, hki] at this
    | none => exact ⟨_, fun d => by simp [evalCondM, evalCmpLit, cmpVersion, h1],
        resWF_self (.verR (op := op) hl hki hx) rfl⟩
  | @strL op v s i hop hl hki hs =>
    cases h1 : lookupDefine e v.desc with
    | some val =>
      have := hk _ _ _ hl h1
      cases val with
      | string t =>
        rcases hop with rfl | rfl
        · exact rw_of_ofBool (t == s.desc) (fun d => by simp [evalCondM, evalCmpLit, cmpString, h1])
        · exact rw_of_ofBool (t != s.desc) (fun d => by simp [evalCondM, evalCmpLit, cmpString, h1])
      | _ => simp [kindOf, hki] at this
    | none =>
      refine ⟨_, fun d => ?_, resWF_self (.strL hop hl hki hs) rfl⟩
      rcases hop with rfl | rfl <;> simp [evalCondM, evalCmpLit, cmpString, h1]
  | @strR op v s i hop hl hki hs =>
    cases h1 : lookupDefine e v.desc with
    | some val =>
      have := hk _ _ _ hl h1
      cases val with
      | string t =>
        rcases hop with rfl | rfl
        · exact rw_of_ofBool (t == s.desc) (fun d => by simp [evalCondM, evalCmpLit, cmpString, CmpOp.swap, h1])
        · exact rw_of_ofBool (t != s.desc) (fun d => by simp [evalCondM, evalCmpLit, cmpString, CmpOp.swap, h1])
      | _ => simp [kindOf, hki] at this
    | none =>
      refine ⟨_, fun d => ?_, resWF_self (.strR hop hl hki hs) rfl⟩
      rcases hop with rfl | rfl <;> simp [evalCondM, evalCmpLit, cmpString, h1]
  | @verVer op x1 y1 z1 x2 y2 z2 =>
    exact rw_of_ofBool (op.applyOrder (compareVersion (x1, y1, z1) (x2, y2, z2)))
      (fun d => by simp [evalCondM, evalCmpLit])
  | @strStr op s1 s2 hop =>
    rcases hop with rfl | rfl
    · exact rw_of_ofBool (s1.desc == s2.desc) (fun d => by simp [evalCondM, evalCmpLit])
    · exact rw_of_ofBool (s1.desc != s2.desc) (fun d => by simp [evalCondM, evalCmpLit])
  | not _ ih =>
    obtain ⟨r, h, hf⟩ := ih
    exact ⟨r.neg, not_run e _ r h, resWF_neg hf⟩
  | @bool op a b hop ha hb _ _ iha ihb =>
    obtain ⟨ra, ha1, haf⟩ := iha
    obtain ⟨rb, hb1, hbf⟩ := ihb
    have hop' : (op == .eq || op == .ne) = true := by rcases hop with rfl | rfl <;> rfl
    have hl : Cond.isLiteral a = false ∧ Cond.isLiteral b = false := by
      cases a <;> cases b <;> simp_all [isLiteral, Cond.isLiteral]
    refine ⟨combineBool op ra rb, fun d => ?_, ?_⟩
    · simp only [evalCondM, Complete.evalCmpLit_none e _ op ha hb, hop', hl.1, hl.2,
        Bool.not_false, Bool.and_self, ite_true, StateT.run_bind, hb1 d, ha1 d, pure_bind,
        StateT.run_pure]
    cases ra with
    | true_ =>
      rcases hop with rfl | rfl
      · exact hbf
      · exact resWF_neg hbf
    | false_ =>
      rcases hop with rfl | rfl
      · exact resWF_neg hbf
      · exact hbf
    | residual ca =>
      cases rb with
      | true_ =>
        rw [combine_true_right]
        rcases hop with rfl | rfl
        · exact haf
        · exact resWF_neg haf
      | false_ =>
        rw [combine_false_right]
        rcases hop with rfl | rfl
        · exact resWF_neg haf
        · exact haf
      | residual cb =>
        intro c' hc
        cases hc
        obtain ⟨hca, hcan⟩ := haf ca rfl
        obtain ⟨hcb, hcbn⟩ := hbf cb rfl
        exact ⟨.bool hop hcan hcbn hca hcb, rfl⟩
  | @and l _ ih =>
    let f : Cond → CondResult := fun c => ((evalCondM e c).run #[]).1
    have hQ : ∀ c ∈ l, (∀ d, (evalCondM e c).run d = pure (f c, d)) ∧ ResWF vs (f c) := by
      intro c hc
      obtain ⟨r, h, hf⟩ := ih c hc
      have e1 : f c = r := by simp only [f, h #[]]; rfl
      rw [e1]; exact ⟨h, hf⟩
    refine ⟨andWith f [] l, fun d => by
      simp only [evalCondM]; exact evalAnd_with e f l (fun c hc => (hQ c hc).1) [] d, ?_⟩
    by_cases hstop : ∃ c ∈ l, f c = .false_
    · rw [andWith_false f l hstop]; intro c' hc; cases hc
    · rw [andWith_noFalse f l (fun c hc h => hstop ⟨c, hc, h⟩) []]
      simp only [List.reverse_nil, List.nil_append]
      exact resWF_foldAnd (resWF_list f l (fun c hc => (hQ c hc).2))
  | @or l _ ih =>
    let f : Cond → CondResult := fun c => ((evalCondM e c).run #[]).1
    have hQ : ∀ c ∈ l, (∀ d, (evalCondM e c).run d = pure (f c, d)) ∧ ResWF vs (f c) := by
      intro c hc
      obtain ⟨r, h, hf⟩ := ih c hc
      have e1 : f c = r := by simp only [f, h #[]]; rfl
      rw [e1]; exact ⟨h, hf⟩
    refine ⟨orWith f [] l, fun d => by
      simp only [evalCondM]; exact evalOr_with e f l (fun c hc => (hQ c hc).1) [] d, ?_⟩
    by_cases hstop : ∃ c ∈ l, f c = .true_
    · rw [orWith_true f l hstop]; intro c' hc; cases hc
    · rw [orWith_noTrue f l (fun c hc h => hstop ⟨c, hc, h⟩) []]
      simp only [List.reverse_nil, List.nil_append]
      exact resWF_foldOr (resWF_list f l (fun c hc => (hQ c hc).2))

end

/-! ## The walk keeps well-formed guards in statement positions -/

theorem occInstrs_append (a b : List (Instr Loc)) : occInstrs (a ++ b) = occInstrs a ++ occInstrs b := by
  induction a with
  | nil => simp [occInstrs]
  | cons x a ih => simp [occInstrs, ih]

theorem okStmts_append (a b : List (Instr Loc)) : OkStmts (a ++ b) ↔ OkStmts a ∧ OkStmts b := by
  induction a with
  | nil => simp [OkStmts]
  | cons x a ih => simp [OkStmts, ih, and_assoc]

theorem okDesc_not_if {d : InstrDesc Loc} (h : OkDesc d) : ∀ c t el, d ≠ .ifAnnotation c t el := by
  rintro c t el rfl; simp [OkDesc] at h

/-- The output invariant of a statement list: well-formed guards, every `#[if]` in a
statement position. -/
abbrev Stmts (vs : Vars) (is : List (Instr Loc)) : Prop := AllWF vs (occInstrs is) ∧ OkStmts is

section
variable {vs : Vars} {e : List (String × CondValue)}

theorem attrGuards_append {a b : List (Located (ModuleField Loc))} (ha : AttrGuards vs a)
    (hb : AttrGuards vs b) : AttrGuards vs (a ++ b) := by
  induction ha with
  | nil => exact hb
  | field hf _ ih => exact .field hf ih
  | cond hc ht he _ _ _ ih => exact .cond hc ht he ih

/-- A non-`#[if]` instruction: its statement and operand walks follow its description's. -/
theorem desc_cl {d : InstrDesc Loc} (hnot : ∀ c t el, d ≠ .ifAnnotation c t el)
    (hd : OkDesc d → ∃ r, specDesc e d = pure r ∧ AllWF vs (occDesc r) ∧ OkDesc r) :
    (OkDesc d → ∃ r, specDesc e d = pure r ∧ AllWF vs (occDesc r) ∧ OkDesc r) ∧
    ∀ info hints,
      (OkStmt (.mk d info hints) →
        ∃ r, specInstr e (.mk d info hints) = pure r ∧ Stmts vs r) ∧
      (OkOperand (.mk d info hints) →
        ∃ r, specOne e (.mk d info hints) = pure r ∧ AllWF vs (occInstr r) ∧ OkOperand r) := by
  refine ⟨hd, fun info hints => ⟨fun hs => ?_, fun ho => ?_⟩⟩
  · rw [ComposeStmts.okStmt_mk info hints hnot] at hs
    obtain ⟨r, h1, h2, h3⟩ := hd hs
    refine ⟨[.mk r info hints], by simp [ComposeStmts.specInstr_mk e info hints hnot, h1], ?_, ?_⟩
    · simpa [occInstrs, occInstr] using h2
    · simp only [OkStmts, ComposeStmts.okStmt_mk info hints (okDesc_not_if h3)]; exact ⟨h3, trivial⟩
  · rw [ComposeStmts.okOperand_mk info hints hnot] at ho
    obtain ⟨r, h1, h2, h3⟩ := hd ho
    refine ⟨.mk r info hints, by simp [ComposeStmts.specOne_mk e info hints hnot, h1], ?_, ?_⟩
    · simpa [occInstr] using h2
    · rw [ComposeStmts.okOperand_mk info hints (okDesc_not_if h3)]; exact h3

/-- One description case of the closure induction. -/
macro "cl_case" : tactic => `(tactic| (
  refine desc_cl (fun _ _ _ => ?_) ?_
  · simp
  · intro hok
    simp only [OkDesc] at hok
    try casesm* _ ∧ _
    try simp_all only [true_implies]
    try casesm* _ ∧ _, ∃ _, _
    simp_all [specDesc, occDesc, OkDesc, allWF_append, spec_pure_eq_iff]))

variable (hg : ∀ c, WellFormed vs c → ∃ r, specEval e c = pure r ∧
  ∀ c', r = .residual c' → WellFormed vs c')
include hg

theorem instr_cl (y : Instr Loc) : AllWF vs (occInstr y) →
    (OkStmt y → ∃ r, specInstr e y = pure r ∧ Stmts vs r) ∧
    (OkOperand y → ∃ r, specOne e y = pure r ∧ AllWF vs (occInstr r) ∧ OkOperand r) := by
  apply Instr.rec
    (motive_1 := fun d => AllWF vs (occDesc d) →
      (OkDesc d → ∃ r, specDesc e d = pure r ∧ AllWF vs (occDesc r) ∧ OkDesc r) ∧
      ∀ info hints,
        (OkStmt (.mk d info hints) →
          ∃ r, specInstr e (.mk d info hints) = pure r ∧ Stmts vs r) ∧
        (OkOperand (.mk d info hints) →
          ∃ r, specOne e (.mk d info hints) = pure r ∧ AllWF vs (occInstr r) ∧ OkOperand r))
    (motive_2 := fun y => AllWF vs (occInstr y) →
      (OkStmt y → ∃ r, specInstr e y = pure r ∧ Stmts vs r) ∧
      (OkOperand y → ∃ r, specOne e y = pure r ∧ AllWF vs (occInstr r) ∧ OkOperand r))
    (motive_3 := fun a => AllWF vs (occArm a) → ∀ rest, OkArms (a :: rest) → OkArms rest ∧
      ((∃ r, specArms e rest = pure r ∧ AllWF vs (occArms r) ∧ OkArms r) →
        ∃ r, specArms e (a :: rest) = pure r ∧ AllWF vs (occArms r) ∧ OkArms r))
    (motive_4 := fun b => AllWF vs (occBlock b) → OkBlock b →
      (∃ r, specBody e b = pure r ∧ AllWF vs (occBlock r) ∧ OkBlock r) ∧
      (∃ r, specBodyInstrs e b = pure r ∧ Stmts vs r))
    (motive_5 := fun o => AllWF vs (occOptInstr o) → OkOptOperand o →
      ∃ r, specOneOpt e o = pure r ∧ AllWF vs (occOptInstr r) ∧ OkOptOperand r)
    (motive_6 := fun o => AllWF vs (occOptBlock o) → OkOptBlock o →
      (∃ r, specBodyOpt e o = pure r ∧ AllWF vs (occOptBlock r) ∧ OkOptBlock r) ∧
      (∃ r, (match o with | some b => specBodyInstrs e b | none => pure []) = pure r ∧
        Stmts vs r))
    (motive_7 := fun bs => AllWF vs (occNamedBlocks bs) → OkNamed bs →
      ∃ r, specLabelledBodies e bs = pure r ∧ AllWF vs (occNamedBlocks r) ∧ OkNamed r)
    (motive_8 := fun as => AllWF vs (occArms as) → OkArms as →
      ∃ r, specArms e as = pure r ∧ AllWF vs (occArms r) ∧ OkArms r)
    (motive_9 := fun is => AllWF vs (occInstrs is) →
      (OkStmts is → ∃ r, specInstrs e is = pure r ∧ Stmts vs r) ∧
      (OkOperands is → ∃ r, specOnes e is = pure r ∧ AllWF vs (occInstrs r) ∧ OkOperands r))
    (motive_10 := fun fs => AllWF vs (occInits fs) → OkInits fs →
      ∃ r, specStructFields e fs = pure r ∧ AllWF vs (occInits r) ∧ OkInits r)
    (motive_11 := fun as => AllWF vs (occMatchArms as) → OkMatchArms as →
      ∃ r, specMatchArms e as = pure r ∧ AllWF vs (occMatchArms r) ∧ OkMatchArms r)
    (motive_12 := fun p => AllWF vs (occBlock p.2) → OkBlock p.2 →
      ∃ r, specBody e p.2 = pure r ∧ AllWF vs (occBlock r) ∧ OkBlock r)
    (motive_13 := fun p => AllWF vs (occOptInstr p.2) → OkOptOperand p.2 →
      ∃ r, specOneOpt e p.2 = pure r ∧ AllWF vs (occOptInstr r) ∧ OkOptOperand r)
    (motive_14 := fun p => AllWF vs (occBlock p.2) → OkBlock p.2 →
      ∃ r, specBody e p.2 = pure r ∧ AllWF vs (occBlock r) ∧ OkBlock r)
  case ifAnnotation =>
    intro c t el iht ihe hwf
    refine ⟨fun h => by simp [OkDesc] at h, fun info hints => ⟨fun hok => ?_, fun ho => by
      simp [OkOperand] at ho⟩⟩
    simp only [OkStmt] at hok
    simp only [occDesc, allWF_append, allWF_cons] at hwf
    obtain ⟨⟨tb, htb1, htb2, htb3⟩, ⟨tr, htr1, htr2⟩⟩ := iht hwf.1.2 hok.1
    obtain ⟨⟨eb, heb1, heb2, heb3⟩, ⟨er, her1, her2⟩⟩ := ihe hwf.2 hok.2
    obtain ⟨q, hq1, hq2⟩ := hg c hwf.1.1.1
    rw [ComposeStmts.specInstr_if _ _ _ _ _ _ hq1]
    cases q with
    | true_ => exact ⟨tr, htr1, htr2⟩
    | false_ => exact ⟨er, her1, her2⟩
    | residual c' =>
      refine ⟨[.mk (.ifAnnotation c' tb eb) info hints], by simp [htb1, heb1], ?_, ?_⟩
      · simp only [occInstrs, occInstr, occDesc, List.append_nil, allWF_append, allWF_cons]
        exact ⟨⟨⟨hq2 c' rfl, fun _ h => by simp at h⟩, htb2⟩, heb2⟩
      · simp only [OkStmts, OkStmt]; exact ⟨⟨htb3, heb3⟩, trivial⟩
  all_goals intros
  all_goals simp only [occDesc, occInstr, occArm, occBlock, occOptInstr, occOptBlock,
    occNamedBlocks, occArms, occInstrs, occInits, occMatchArms, allWF_append, Stmts] at *
  all_goals (try simp_all only [true_implies])
  all_goals try cl_case
  -- lists, options and pairs
  all_goals (try simp only [OkBlock, OkOptBlock, OkOptOperand, OkStmts, OkOperands, OkNamed,
    OkMatchArms, OkInits, OkArms] at *)
  all_goals (try casesm* _ ∧ _)
  all_goals (try simp_all only [true_implies])
  all_goals (try casesm* _ ∧ _, ∃ _, _)
  all_goals (try refine And.intro ?_ ?_)
  all_goals (try intro)
  all_goals (try simp_all only [true_implies])
  all_goals (try casesm* _ ∧ _, ∃ _, _)
  all_goals (try casesm* _ × _)
  all_goals simp_all [specBody, specBodyInstrs, specBodyOpt, specOneOpt, specInstrs, specOnes,
    specLabelledBodies, specArms, specStructFields, specMatchArms, spec_pure_eq_iff,
    occInstrs_append, okStmts_append, occBlock, occOptBlock, occOptInstr, occNamedBlocks, occArms,
    occArm, occInstrs, occInits, occMatchArms, OkBlock, OkOptBlock, OkOptOperand, OkStmts,
    OkOperands, OkNamed, OkMatchArms, OkInits, OkArms, allWF_append]


theorem instrs_cl (is : List (Instr Loc)) (hwf : AllWF vs (occInstrs is)) (hok : OkStmts is) :
    ∃ r, specInstrs e is = pure r ∧ Stmts vs r := by
  induction is with
  | nil => exact ⟨[], by simp [specInstrs], by simp [Stmts, occInstrs, OkStmts, AllWF]⟩
  | cons i is ih =>
    simp only [occInstrs, allWF_append] at hwf
    simp only [OkStmts] at hok
    obtain ⟨x, hx1, hx2, hx3⟩ := (instr_cl hg i hwf.1).1 hok.1
    obtain ⟨xs, hxs1, hxs2, hxs3⟩ := ih hwf.2 hok.2
    exact ⟨x ++ xs, by simp [specInstrs, hx1, hxs1],
      by simp only [occInstrs_append, allWF_append]; exact ⟨hx2, hxs2⟩,
      (okStmts_append _ _).2 ⟨hx3, hxs3⟩⟩

/-! ## Attributes and fields -/

theorem attrs_cl (as : List Attribute) (h : GuardsWF vs as) :
    ∃ r, specAttrs e as = pure r ∧ GuardsWF vs r := by
  induction as with
  | nil => exact ⟨[], by simp [specAttrs], by simp [GuardsWF, occAttrGuards]⟩
  | cons a as ih =>
    have hrest : GuardsWF vs as := fun c hc => h c (by simp [occAttrGuards] at hc ⊢; exact .inr hc)
    obtain ⟨r, hr1, hr2⟩ := ih hrest
    cases hga : a.guard with
    | none =>
      refine ⟨a :: r, by simp [ComposeAttrs.specAttrs_unguarded _ _ _ hga, hr1], ?_⟩
      intro c hc
      simp only [occAttrGuards, List.flatMap_cons, hga, Option.map_none, Option.toList_none,
        List.nil_append] at hc
      exact hr2 c hc
    | some g =>
      obtain ⟨q, hq1, hq2⟩ := hg g.desc (h g.desc (by simp [occAttrGuards, hga]))
      rw [ComposeAttrs.specAttrs_guard _ _ _ _ hga hq1, hr1, pure_bind]
      cases q with
      | true_ =>
        refine ⟨_, rfl, fun c hc => ?_⟩
        simp only [occAttrGuards, List.cons_append, List.nil_append, List.flatMap_cons,
          Option.map_none, Option.toList_none] at hc
        exact hr2 c hc
      | false_ => exact ⟨_, rfl, by simpa using hr2⟩
      | residual c' =>
        refine ⟨_, rfl, fun c hc => ?_⟩
        simp only [occAttrGuards, List.flatMap_cons, Option.map_some, Option.toList_some,
          List.cons_append, List.nil_append, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact hq2 _ rfl
        · exact hr2 c hc

theorem decl_cl (d : Located ImportDecl) (h : GuardsWF vs d.desc.attributes) :
    ∃ r, specDecl e d = pure r ∧ GuardsWF vs r.desc.attributes := by
  obtain ⟨⟨x, k, as⟩, l⟩ := d
  obtain ⟨r, h1, h2⟩ := attrs_cl hg as h
  exact ⟨⟨⟨x, k, r⟩, l⟩, by simp [specDecl, h1], h2⟩

theorem decls_cl (ds : List (Located ImportDecl)) (h : ∀ d ∈ ds, GuardsWF vs d.desc.attributes) :
    ∃ r, ds.mapM (specDecl e) = pure r ∧ ∀ d ∈ r, GuardsWF vs d.desc.attributes := by
  induction ds with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons d ds ih =>
    obtain ⟨x, hx1, hx2⟩ := decl_cl hg d (h d (by simp))
    obtain ⟨r, h1, h2⟩ := ih (fun d' hd' => h d' (by simp [hd']))
    refine ⟨x :: r, by simp [hx1, h1], ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨hx2, h2⟩

/-- Every field case of `specField` other than a conditional gives one field meeting
`FieldWalkOk` again. -/
theorem field_cl (f : ModuleField Loc) (h : FieldWalkOk vs f) (loc : Loc) :
    ∃ f', specField e ⟨f, loc⟩ = pure [⟨f', loc⟩] ∧ FieldWalkOk vs f' := by
  cases f with
  | func n t sg b a =>
    obtain ⟨l, body⟩ := b
    obtain ⟨hw, hok, ha⟩ := h
    obtain ⟨b₁, hb1, hb2, hb3⟩ := instrs_cl hg body hw hok
    obtain ⟨a₁, ha1, ha2⟩ := attrs_cl hg a ha
    exact ⟨.func n t sg (l, b₁) a₁, by simp [specField, hb1, ha1], hb2, hb3, ha2⟩
  | global n mu t i a =>
    obtain ⟨hw, hok, ha⟩ := h
    obtain ⟨i₁, hi1, hi2, hi3⟩ := (instr_cl hg i hw).2 hok
    obtain ⟨a₁, ha1, ha2⟩ := attrs_cl hg a ha
    exact ⟨.global n mu t i₁ a₁, by simp [specField, hi1, ha1], hi2, hi3, ha2⟩
  | tag n t sg a =>
    obtain ⟨a₁, ha1, ha2⟩ := attrs_cl hg a h
    exact ⟨.tag n t sg a₁, by simp [specField, ha1], ha2⟩
  | memory n at_ l p sh d a =>
    obtain ⟨a₁, ha1, ha2⟩ := attrs_cl hg a h
    exact ⟨.memory n at_ l p sh d a₁, by simp [specField, ha1], ha2⟩
  | table n at_ r l i a =>
    obtain ⟨a₁, ha1, ha2⟩ := attrs_cl hg a h
    exact ⟨.table n at_ r l i a₁, by simp [specField, ha1], ha2⟩
  | data n md i a => exact ⟨.data n md i a, by simp [specField], trivial⟩
  | elem n r md i a => exact ⟨.elem n r md i a, by simp [specField], trivial⟩
  | import_ md d =>
    obtain ⟨d₁, hd1, hd2⟩ := decl_cl hg d h
    exact ⟨.import_ md d₁, by simp [specField, hd1], hd2⟩
  | importGroup md ds =>
    obtain ⟨d₁, hd1, hd2⟩ := decls_cl hg ds h
    exact ⟨.importGroup md d₁, by simp [specField, hd1], hd2⟩
  | moduleAnnotation a =>
    obtain ⟨a₁, ha1, ha2⟩ := attrs_cl hg a h
    exact ⟨.moduleAnnotation a₁, by simp [specField, ha1], ha2⟩
  | type_ r => exact ⟨.type_ r, by simp [specField], trivial⟩
  | typeAlias n t => exact ⟨.typeAlias n t, by simp [specField], trivial⟩
  | conditional c th el => exact h.elim

/-- **Closure of `AttrGuards`** under the walk: a selected branch's fields are spliced in,
a residual conditional keeps its well-formed residual guard and its specialized branches. -/
theorem fields_cl {fs : List (Located (ModuleField Loc))} (h : AttrGuards vs fs) :
    ∃ r, specFields e fs = pure r ∧ AttrGuards vs r := by
  induction h with
  | nil => exact ⟨[], by simp [specFields], .nil⟩
  | @field f loc rest hf _ ih =>
    obtain ⟨r, h1, h2⟩ := ih
    obtain ⟨f', hf1, hf2⟩ := field_cl hg f hf loc
    exact ⟨⟨f', loc⟩ :: r, by simp [specFields, hf1, h1], .field hf2 h2⟩
  | @cond c th el loc rest hc _ _ _ iht ihe ihr =>
    obtain ⟨t₁, ht1, ht2⟩ := iht
    obtain ⟨r, hr1, hr2⟩ := ihr
    obtain ⟨tl, tloc⟩ := th
    simp only at ht1
    have hel : ∃ b₁ el₁,
        (match el with | some b => specFieldsBody e b | none => pure []) = pure b₁ ∧
        AttrGuards vs b₁ ∧ specFieldsOpt e el = pure el₁ ∧ ∀ b ∈ el₁, AttrGuards vs b.desc := by
      cases el with
      | none => exact ⟨[], none, rfl, .nil, by simp [specFieldsOpt], by simp⟩
      | some b =>
        obtain ⟨b₁, hb1, hb2⟩ := ihe b rfl
        obtain ⟨bl, bloc⟩ := b
        simp only at hb1
        exact ⟨b₁, some ⟨b₁, bloc⟩, by simp [specFieldsBody, hb1], hb2,
          by simp [specFieldsOpt, specFieldsLocated, hb1], by simpa using hb2⟩
    obtain ⟨b₁, el₁, hb1, hb2, ho1, ho2⟩ := hel
    obtain ⟨q, hq1, hq2⟩ := hg c hc
    cases q with
    | true_ =>
      exact ⟨t₁ ++ r, by simp [specFields, ComposeFields.spec_cond_true _ _ _ _ _ hq1,
        specFieldsBody, ht1, hr1], attrGuards_append ht2 hr2⟩
    | false_ =>
      refine ⟨b₁ ++ r, ?_, attrGuards_append hb2 hr2⟩
      rw [specFields, ComposeFields.spec_cond_false _ _ _ _ _ hq1]
      cases el <;> simp_all [spec_pure_eq_iff]
    | residual c' =>
      exact ⟨⟨.conditional c' ⟨t₁, tloc⟩ el₁, loc⟩ :: r,
        by simp [specFields, ComposeFields.spec_cond_res _ _ _ _ _ hq1, specFieldsLocated, ht1, ho1, hr1],
        .cond (hq2 c' rfl) ht2 ho2 hr2⟩

end

/-! ## Instances -/

section
variable {vs : Vars} {e : List (String × CondValue)} (hk : Compose.Kinded vs e)
include hk

theorem evalCond_residual_wf {c : Cond} (hc : WellFormed vs c) :
    ∃ r, evalCond e c = .ok r ∧ ∀ c', r = .residual c' → WellFormed vs c' ∧ isLiteral c' = false := by
  obtain ⟨r, h, hf⟩ := residual_wf hk c hc
  exact ⟨r, Idem.evalCond_of_run h, hf⟩

/-- The walk's guard hypothesis, from `residual_wf`. -/
theorem guard_cl : ∀ c, WellFormed vs c → ∃ r, specEval e c = pure r ∧
    ∀ c', r = .residual c' → WellFormed vs c' := by
  intro c hc
  obtain ⟨r, h, hf⟩ := residual_wf hk c hc
  exact ⟨r, ComposeFields.specEval_pure h, fun c' hc' => (hf c' hc').1⟩

/-- **Closure**: `specialize e` of an `AttrGuards` module succeeds, with an `AttrGuards`
result. -/
theorem specialize_attrGuards {m : Module Loc} (h : AttrGuards vs m) :
    ∃ m₁, specialize e m = .ok m₁ ∧ AttrGuards vs m₁ := by
  by_cases he : e = []
  · subst he; exact ⟨m, rfl, h⟩
  obtain ⟨fs₁, h1, h2⟩ := fields_cl (guard_cl hk) h
  exact ⟨fs₁, ComposeFields.specialize_of_pure he h1, h2⟩

end

/-! ## A concrete instance -/

/-- `b := true` on `exAttrModule`, computed by the production equations. -/
theorem exAttrModule_specialized :
    specialize [("b", .bool true)] exAttrModule = .ok exAttrSpecialized := by
  simp [specialize, exAttrModule, exAttrSpecialized, specFields, specField, specInstrs, specInstr,
    specAttrs, specEval, evalCondM, evalAnd, lookupDefine, specBodyInstrs, specDesc, specOne,
    CondResult.ofBool]
  rfl

theorem exB_kinded : Compose.Kinded exVars [("b", .bool true)] := by
  intro x i v hi hv
  by_cases hb : x = "b"
  · subst hb; simp [lookupDefine] at hv; subst hv
    rw [ComposeStmts.exVars_b] at hi; cases hi; rfl
  · have h : ("b" = x) = False := by simp; exact fun h => hb h.symm
    simp [lookupDefine, h] at hv

/-- The closure law on that instance: the output is in `AttrGuards exVars`. -/
theorem exAttrSpecialized_attrGuards : AttrGuards exVars exAttrSpecialized := by
  obtain ⟨m₁, h1, h2⟩ := specialize_attrGuards exB_kinded ComposeAttrs.exAttrModule_guards
  rw [exAttrModule_specialized] at h1
  cases h1; exact h2

end Silmaril.Proofs.Wasm.Wax.Full.Conditions.Closure
