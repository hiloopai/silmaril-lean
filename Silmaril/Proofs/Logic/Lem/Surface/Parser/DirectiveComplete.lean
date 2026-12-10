module

public import Silmaril.Logic.Lem.Surface.Parser.Directives.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Modules.Thms
public import Silmaril.Logic.Lem.Surface.Parser.TypeGroups.Thms
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.BinderComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.TypeComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.GroupsComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Sequences
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Modules
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Targets
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.TypeGroups
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.ExprContext
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.DelimitedLists

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

-- Discharge a whole sequence of keyword alternatives from a single token.
private theorem dispatch {α a} (ht : SymbolAt ts i a) (b : String) (f : Bool → P α) :
    (accept b >>= f).run ⟨ts,i⟩ =
      if a = b then (f true).run ⟨ts,i+1⟩ else (f false).run ⟨ts,i⟩ := by
  by_cases h : a = b
  · subst b; exact (run_bind_ok (accept_yes ht)).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right h,run_bind_ok (accept_no (excludes ht.choose_spec (by simp [h])))]

private theorem component_read {c} (h : SymbolAt ts i (componentWord c)) : Reads component ts i c (i+1) := by
  cases c <;> simp +decide only [Reads,component,dispatch h,↓reduceIte] <;> rfl

private theorem priority_read {n} (h : PriorityAt ts i n) : Reads precedence ts i n (i+1) := by
  obtain ⟨⟨_,_,⟨_,ht⟩,hd⟩,hn⟩ := h
  have hv : Reads decimal ts i n (i+1) := by
    simp only [Reads,decimal,run_bind_ok peek_run,ht,Option.getD_some,hd,↓reduceIte,run_bind_ok next_run]; rfl
  simp only [Reads,precedence,run_bind_ok current_run,run_bind_ok hv,Nat.not_lt.mpr hn,↓reduceIte]
  rfl

private theorem fixity_read {f x k} (h : FixitySyntax ts i f j) (he : BackendSyntax ts j x k) :
    Reads fixity ts i f j := by
  cases h with
  | default =>
    obtain ⟨⟨_,ht⟩,_⟩ := he
    have no (s : String) := accept_no (excludes ht (op := s) (by simp))
    simp only [Reads,fixity,run_bind_ok (no "left_assoc"),run_bind_ok (no "right_assoc"),
      run_bind_ok (no "non_assoc"),Bool.false_eq_true,↓reduceIte]
    rfl
  | left ht hn | right ht hn | nonAssoc ht hn =>
    simp +decide only [Reads,fixity,dispatch ht,↓reduceIte,run_bind_ok (priority_read hn)]; rfl

private theorem raw_read {x} (h : RawStringAt ts i x) : Reads stringVal ts i x (i+1) := by
  obtain ⟨_,_,_,ht⟩ := h
  simp only [Reads,stringVal,run_bind_ok peek_run,ht,Option.getD_some,run_bind_ok next_run]; rfl

private theorem termRep_read {x} (h : TermRepSyntax ts i x j) (hf : DirectiveEnd ts j) :
    Reads termRep ts i x j := by
  cases h with
  | operator ht hfix hb =>
    simp only [Reads,termRep,run_bind_ok (accept_yes ht),↓reduceIte,run_bind_ok (fixity_read hfix hb),
      run_bind_ok (backend_read hb)]; rfl
  | special ht hs hx =>
    simp +decide only [Reads,termRep,dispatch ht,↓reduceIte,run_bind_ok (raw_read hs),
      run_bind_ok (fieldArgs_complete hx hf.2.1.1)]; rfl
  | replacement he =>
    have ht := expr_excludes (op := "infix") he rfl rfl
    have hs := expr_excludes (op := "special") he rfl rfl
    have hv : (FieldFirst (here ts i) || RightFirst (here ts i)) = true := by
      rcases expr_first he with hh | ⟨_,hh⟩ <;> simp [hh]
    simp only [Reads,termRep,run_bind_ok (accept_no ht),run_bind_ok (accept_no hs),Bool.false_eq_true,↓reduceIte,
      run_bind_ok exprStart_eq,hv,run_bind_ok (expr_complete he hf.2.1)]; rfl
  | undefined hn =>
    have ht := delimited_exclude (op := "infix") hf.2.2 (by simp)
    have hs := delimited_exclude (op := "special") hf.2.2 (by simp)
    have hv := (application_end hf.2.1.1).2
    have hr : RightFirst (here ts i) = false := by
      rcases hf.2.2 with ⟨_,he⟩ | ⟨op,he,hh⟩
      · rw [here_at he]; rfl
      · have hl : op ≠ "let" := by rintro rfl; exact hn he
        simp at hh
        simp [here_at he.choose_spec,RightFirst,hh,hl]
    simp only [Reads,termRep,run_bind_ok (accept_no ht),run_bind_ok (accept_no hs),Bool.false_eq_true,↓reduceIte,
      run_bind_ok exprStart_eq,hv,hr]; rfl

private theorem sorts_read {xs} (h : Series Eq (SortSyntax ts) i xs j) (hf : TypeEnd ts j) :
    Reads (many sortTest sortP) ts i xs j := by
  have ht : Reads sortTest ts j false j := by
    rcases hf with ⟨_,_,ht⟩ | ⟨op,⟨_,_,ht⟩,hn⟩
    · simp only [Reads,sortTest,run_bind_ok peek_run,ht,Option.getD_some]; rfl
    · have : op ≠ "_" := by intro e; simp [e] at hn
      simp only [Reads,sortTest,run_bind_ok peek_run,ht,Option.getD_some]
      simp [this]; rfl
  refine many_complete ?_ h (delimited_bound hf) ht
  rintro _ _ _ _ rfl hx
  cases hx with
  | wild ha =>
    refine ⟨by omega,?_,by rw [Reads,sortP,run_bind_ok (accept_yes ha)]; rfl⟩
    obtain ⟨_,_,ht⟩ := ha
    simp only [Reads,sortTest,run_bind_ok peek_run,ht,Option.getD_some]; rfl
  | named hb =>
    have hv := backend_read hb
    obtain ⟨⟨_,ht⟩,rfl⟩ := hb
    have he := excludes (op := "_") ht (by simp)
    obtain ⟨_,ht⟩ := ht
    refine ⟨by omega,?_,?_⟩
    · simp only [Reads,sortTest,run_bind_ok peek_run,ht,Option.getD_some]; rfl
    · simp only [Reads,sortP,run_bind_ok (accept_no he),Bool.false_eq_true,↓reduceIte,run_bind_ok hv]; rfl

private theorem rep_names_read {xs} (h : Series Eq (RepParam ts) i xs j) (he : SymbolAt ts j "=") :
    AtomEnd ts i ∧ Reads (many repTest name) ts i xs j := by
  constructor
  · cases h with
    | nil => exact ⟨in_bounds he.choose_spec,excludes he.choose_spec (by simp)⟩
    | cons hh hx _ => cases hh; exact ⟨in_bounds hx.1,excludes hx.1 (by simp)⟩
  have ht : Reads repTest ts j false j := by
    obtain ⟨_,_,ht⟩ := he
    simp only [Reads,repTest,run_bind_ok peek_run,ht,Option.getD_some]; rfl
  refine many_complete ?_ h (in_bounds he.choose_spec) ht
  rintro _ _ ⟨s,x⟩ _ rfl ⟨hx,rfl⟩
  refine ⟨by omega,?_,name_complete (.plain hx)⟩
  obtain ⟨_,ht⟩ := hx
  simp only [Reads,repTest,run_bind_ok peek_run,ht,Option.getD_some]; rfl

private theorem path_not_sym {p op} (hp : PathSyntax ts i p j) (hn : op ≠ "(") : ¬ SymbolAt ts i op :=
  at_exclude (by rcases name_first hp.choose_spec.1 with ⟨_,he⟩ | he <;> simp [he,Ne.symm hn])

private theorem path_before_eq {p} (h : PathSyntax ts i p j) (he : SymbolAt ts j "=") :
    Reads path ts i p j :=
  path_complete h (in_bounds he.choose_spec) (excludes he.choose_spec (by simp))

private theorem path_before_params {p ps k} (h : PathSyntax ts i p j) (hs : Series Eq (ParamSyntax ts) j ps k)
    (he : SymbolAt ts k "=") : Reads path ts i p j := by
  cases hs with
  | nil => exact path_before_eq h he
  | cons hh hx _ =>
    cases hh
    cases hx with
    | ty ht | length ht => exact path_complete h (in_bounds ht) (excludes ht (by simp))

private theorem single_read {t d k} (ht : TargetSyntax ts i t j)
    (hd : TargetDirective ts t j d k) (hf : DirectiveEnd ts k) : Reads singleTarget ts i d k := by
  rw [Reads,singleTarget,run_bind_ok (target_complete ht)]
  cases hd with
  | sorts hl hp he hs =>
    have hr := sorts_read hs hf.1
    simp only [run_bind_ok (accept_yes hl),↓reduceIte,run_bind_ok (path_before_eq hp he),
      run_bind_ok (expect_yes he)]
    change ((many sortTest sortP >>= _).run _) = _
    rw [run_bind_ok hr]; rfl
  | typeRep hl ha hp hs he ht =>
    have hv := params_read hs (.inr ⟨_,he,by simp⟩)
    simp +decide only [dispatch hl,↓reduceIte,run_bind_ok (expect_yes hl),run_bind_ok (accept_yes ha),
      run_bind_ok (path_before_params hp hs he),run_bind_ok hv,run_bind_ok (expect_yes he),
      run_bind_ok (ty_complete ht hf.1)]; rfl
  | termRep hl ha hp hs he ht =>
    obtain ⟨hs',hv⟩ := rep_names_read hs he
    have hn := excludes (op := "type") ha.choose_spec (by split <;> simp)
    simp +decide only [dispatch hl,↓reduceIte,run_bind_ok (expect_yes hl),run_bind_ok (accept_no hn),
      run_bind_ok (either_read ha (by simp)),run_bind_ok (path_complete hp hs'.1 hs'.2)]
    change ((many repTest name >>= _).run _) = _
    rw [run_bind_ok hv,run_bind_ok (expect_yes he),run_bind_ok (termRep_read ht hf)]; rfl

private theorem ctor_paths {xs} (hs : Semis ts (PathSyntax ts) i xs j) (he : SymbolAt ts j "]") :
    Reads (semiList "]" path true) ts i xs j := by
  refine semis_read hs (by simp) he (by simp) (fun _ _ _ h => h.covers.choose_spec.1) ?_
  intro _ _ _ h _ _ hf
  refine ⟨path_not_sym h (by simp),?_⟩
  rcases hf with hf | hf <;> exact path_complete h (in_bounds hf.choose_spec) (excludes hf.choose_spec (by simp))

private theorem no_path (hf : TypeEnd ts i) : Reads nameStart ts i false i := by
  rcases hf with ⟨_,ht⟩ | ⟨_,⟨_,ht⟩,hh⟩
  · exact nameStart_no ht (by simp) (by simp)
  · exact nameStart_no ht (by simp) (by simp_all)

private theorem filter_read {f d k} (ht : TargetsSyntax ts i f j) (hd : FilteredDirective ts f j d k) :
    Reads targets ts i f j ∧ ∃ op, SymbolAt ts i op ∧ op ≠ "set_flag" := by
  have start : ∃ op, SymbolAt ts j op ∧ op ∉ ["non_exec","{","~{","set_flag"] := by
    cases hd with
    | currentModule h | rename h | ascii h | message h | termination h | patterns h => exact ⟨_,h,by decide⟩
  obtain ⟨op,h,hv⟩ := start
  simp at hv
  refine ⟨targets_complete ht (excludes h.choose_spec (by simp [hv])) (excludes h.choose_spec (by simp [hv]))
    (excludes h.choose_spec (by simp [hv])),?_⟩
  cases ht with
  | all => exact ⟨_,h,hv.2.2.2⟩
  | nonExec ht | empty ht | only ht | except ht => exact ⟨_,ht,by decide⟩

theorem directive_complete {d} (h : DirectiveSyntax ts i d j) (hf : DirectiveEnd ts j) :
    Reads directive ts i d j := by
  cases h with
  | flag he hx ha hy =>
    simp only [Reads,directive,run_bind_ok (accept_yes he),↓reduceIte,run_bind_ok (name_complete hx),
      run_bind_ok (expect_yes ha),run_bind_ok (name_complete hy)]; rfl
  | single ht hd =>
    have hr := single_read ht hd hf
    obtain ⟨⟨_,ht⟩,_⟩ := ht
    have hn := excludes (op := "set_flag") ht (by simp)
    obtain ⟨_,ht⟩ := ht
    simp only [Reads,directive,run_bind_ok (accept_no hn),Bool.false_eq_true,↓reduceIte,run_bind_ok peek_run,
      ht,Option.getD_some]
    exact hr
  | filtered ht hd =>
    obtain ⟨hr,op,ha,hb⟩ := filter_read ht hd
    have hn := excludes (op := "set_flag") ha.choose_spec (by simp [hb])
    obtain ⟨_,_,ha⟩ := ha
    simp only [Reads,directive,run_bind_ok (accept_no hn),Bool.false_eq_true,↓reduceIte,run_bind_ok peek_run,
      ha,Option.getD_some,run_bind_ok hr]
    cases hd with
    | currentModule hl hc he hx =>
      have hv := component_read (c := .mod) hc
      simp +decide only [dispatch hl,↓reduceIte,run_bind_ok hv,run_bind_ok (test_yes he),
        run_bind_ok next_run,run_bind_ok (name_complete hx)]; rfl
    | rename hl hc hp he hx =>
      have hv := test_no (op := "=") (path_not_sym hp (by simp))
      simp +decide only [dispatch hl,↓reduceIte,run_bind_ok (component_read hc),run_bind_ok hv,Bool.and_false,
        run_bind_ok (path_before_eq hp he),run_bind_ok (expect_yes he),run_bind_ok (name_complete hx)]; rfl
    | ascii hl hc hp he hx =>
      simp +decide only [dispatch hl,↓reduceIte,run_bind_ok (component_read hc),run_bind_ok (path_before_eq hp he),
        run_bind_ok (expect_yes he),run_bind_ok (backend_read hx)]; rfl
    | message hl hp he hx =>
      simp +decide only [dispatch hl,↓reduceIte,run_bind_ok (path_before_eq hp he),
        run_bind_ok (expect_yes he),run_bind_ok (raw_read hx)]; rfl
    | termination hl hp he hx =>
      simp +decide only [dispatch hl,↓reduceIte,run_bind_ok (path_before_eq hp he),
        run_bind_ok (expect_yes he),run_bind_ok (either_read hx (by simp))]; rfl
    | patterns hl ha hp hs he ho hx hc hy =>
      have hv := params_read hs (.inr ⟨_,he,by simp⟩)
      simp +decide only [dispatch hl,↓reduceIte,run_bind_ok (either_read ha (by simp)),
        run_bind_ok (path_before_params hp hs he),run_bind_ok hv,run_bind_ok (expect_yes he),
        run_bind_ok (expect_yes ho),run_bind_ok (ctor_paths hx hc),run_bind_ok (expect_yes hc)]
      cases hy with
      | none => rw [run_bind_ok (no_path hf.1)]; rfl
      | some hp =>
        have hv := path_complete hp (delimited_bound hf.1) (delimited_exclude hf.1 (by simp))
        simp only [run_bind_ok (nameStart_yes hp.choose_spec.1),↓reduceIte,run_bind_ok hv]
        rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser
