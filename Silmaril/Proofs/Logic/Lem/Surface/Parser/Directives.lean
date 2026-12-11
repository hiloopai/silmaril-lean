module

public import Silmaril.Logic.Lem.Surface.Parser.Directives.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Modules.Thms
public import Silmaril.Logic.Lem.Surface.Parser.TypeGroups.Thms
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Patterns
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

private theorem component_sound : Sound ts component (fun i c j => SymbolAt ts i (componentWord c) ∧ j = i+1) := by
  intro i c u h
  unfold component at h
  by_cases hf : SymbolAt ts i "function"
  · rw [run_bind_ok (accept_yes hf)] at h; cases h; exact ⟨rfl,hf,rfl⟩
  simp only [run_bind_ok (accept_no hf),Bool.false_eq_true,↓reduceIte] at h
  by_cases hf : SymbolAt ts i "field"
  · rw [run_bind_ok (accept_yes hf)] at h; cases h; exact ⟨rfl,hf,rfl⟩
  simp only [run_bind_ok (accept_no hf),Bool.false_eq_true,↓reduceIte] at h
  by_cases hf : SymbolAt ts i "type"
  · rw [run_bind_ok (accept_yes hf)] at h; cases h; exact ⟨rfl,hf,rfl⟩
  simp only [run_bind_ok (accept_no hf),Bool.false_eq_true,↓reduceIte] at h
  by_cases hf : SymbolAt ts i "module"
  · rw [run_bind_ok (accept_yes hf)] at h; cases h; exact ⟨rfl,hf,rfl⟩
  · rw [run_bind_ok (accept_no hf)] at h; cases h

private theorem priority_sound : Sound ts precedence (fun i n j => PriorityAt ts i n ∧ j = i+1) := by
  intro i n u h
  rw [precedence,run_bind_ok current_run] at h
  obtain ⟨_,_,⟨_,_,ht,hd,rfl⟩,h⟩ := step decimalStep h
  split at h <;> cases h
  exact ⟨rfl,⟨⟨_,_,ht,hd⟩,by omega⟩,rfl⟩

private theorem fixity_sound : Sound ts fixity (FixitySyntax ts) := by
  intro i x u h
  unfold fixity at h
  by_cases hf : SymbolAt ts i "left_assoc"
  · simp only [run_bind_ok (accept_yes hf),↓reduceIte] at h
    obtain ⟨_,_,⟨hp,rfl⟩,h⟩ := step priority_sound h
    cases h; exact ⟨rfl,.left hf hp⟩
  simp only [run_bind_ok (accept_no hf),Bool.false_eq_true,↓reduceIte] at h
  by_cases hf : SymbolAt ts i "right_assoc"
  · simp only [run_bind_ok (accept_yes hf),↓reduceIte] at h
    obtain ⟨_,_,⟨hp,rfl⟩,h⟩ := step priority_sound h
    cases h; exact ⟨rfl,.right hf hp⟩
  simp only [run_bind_ok (accept_no hf),Bool.false_eq_true,↓reduceIte] at h
  by_cases hf : SymbolAt ts i "non_assoc"
  · simp only [run_bind_ok (accept_yes hf),↓reduceIte] at h
    obtain ⟨_,_,⟨hp,rfl⟩,h⟩ := step priority_sound h
    cases h; exact ⟨rfl,.nonAssoc hf hp⟩
  · rw [run_bind_ok (accept_no hf)] at h; cases h; exact ⟨rfl,.default⟩

private theorem exprStart_eq : Reads exprStart ts i (FieldFirst (here ts i) || RightFirst (here ts i)) i := by
  rw [Reads,exprStart,run_bind_ok fieldStart_eq,run_bind_ok rightStart_eq]; rfl

private theorem termRep_sound : Sound ts termRep (TermRepSyntax ts) := by
  intro i x u h
  unfold termRep at h
  by_cases hf : SymbolAt ts i "infix"
  · simp only [run_bind_ok (accept_yes hf),↓reduceIte] at h
    obtain ⟨_,_,hp,h⟩ := step fixity_sound h
    obtain ⟨_,_,hb,h⟩ := step (fun _ _ _ => backend_sound) h
    cases h; exact ⟨rfl,.operator hf hp hb⟩
  simp only [run_bind_ok (accept_no hf),Bool.false_eq_true,↓reduceIte] at h
  by_cases hf : SymbolAt ts i "special"
  · simp only [run_bind_ok (accept_yes hf),↓reduceIte] at h
    obtain ⟨_,_,⟨hs,rfl⟩,h⟩ := step raw_string h
    obtain ⟨_,_,ha,h⟩ := step (fun _ _ _ => fieldArgs_sound) h
    cases h; exact ⟨rfl,.special hf hs ha⟩
  simp only [run_bind_ok (accept_no hf),Bool.false_eq_true,↓reduceIte,run_bind_ok exprStart_eq] at h
  split at h
  · obtain ⟨_,_,he,h⟩ := step (r := Full ts) (fun _ _ _ h => ⟨(expr_sound h).1,(expr_sound h).2.1⟩) h
    cases h; exact ⟨rfl,.replacement he⟩
  · rename_i no
    cases h
    exact ⟨rfl,.undefined (fun hl => no (by rw [here_at hl.choose_spec]; rfl))⟩

private abbrev sortTest : P Bool := do return (← peek) matches .sym "_" | .backend _
private abbrev sortP : P (Option String) := do
  if ← accept "_" then return none
  return some (← backend)

private theorem sorts_sound : Sound ts (many sortTest sortP) (Series Eq (SortSyntax ts)) := by
  have hh : Sound ts sortP (SortSyntax ts) := by
    intro i x u h
    by_cases ht : SymbolAt ts i "_"
    · rw [sortP,run_bind_ok (accept_yes ht)] at h
      cases h; exact ⟨rfl,.wild ht⟩
    · simp only [sortP,run_bind_ok (accept_no ht),Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨_,_,hb,h⟩ := step (fun _ _ _ => backend_sound) h
      cases h; exact ⟨rfl,.named hb⟩
  intro i xs u h
  obtain ⟨he,hs,_⟩ := many_test (test := sortTest) (ts := ts) (fun _ => ⟨_,rfl⟩) hh _ _ _ h
  exact ⟨he,hs⟩

private abbrev repTest : P Bool := do return (← peek) matches .name _

private theorem rep_names : Sound ts (many repTest name) (Series Eq (RepParam ts)) := by
  intro i xs u h
  let sep := fun i j => i = j ∧ Reads repTest ts i true j
  obtain ⟨he,hs,_⟩ := many_series (sep := sep) (by
    intro i b u h
    have ht : u = ⟨ts,i⟩ := by cases h; rfl
    subst u; cases b
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl,h⟩) (fun _ _ _ => name_sound) h
  have go {i xs j} (h : Series sep (NameSyntax ts) i xs j) : Series Eq (RepParam ts) i xs j := by
    induction h with
    | nil => exact .nil
    | cons hh hx _ ih =>
      obtain ⟨rfl,ht⟩ := hh
      cases hx with
      | plain hx => exact .cons rfl ⟨hx,rfl⟩ ih
      | infixName hx =>
        obtain ⟨_,hx⟩ := hx
        simp only [Reads,repTest,run_bind_ok peek_run,hx,Option.getD_some] at ht
        cases ht
  exact ⟨he,go hs⟩

private theorem single_sound : Sound ts singleTarget (DirectiveSyntax ts) := by
  intro i x u h
  obtain ⟨_,k,ht,h⟩ := step target_sound h
  by_cases he : SymbolAt ts k "target_sorts"
  · simp only [run_bind_ok (accept_yes he),↓reduceIte] at h
    obtain ⟨_,_,hp,h⟩ := step (fun _ _ _ => path_sound) h
    obtain ⟨hs,h⟩ := expectedStep h
    obtain ⟨_,_,hv,h⟩ := step sorts_sound h
    cases h; exact ⟨rfl,.single ht (.sorts he hp hs hv)⟩
  simp only [run_bind_ok (accept_no he),Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨hr,h⟩ := expectedStep h
  by_cases he : SymbolAt ts (k+1) "type"
  · simp only [run_bind_ok (accept_yes he),↓reduceIte] at h
    obtain ⟨_,_,hp,h⟩ := step (fun _ _ _ => path_sound) h
    obtain ⟨_,_,hv,h⟩ := step params_sound h
    obtain ⟨hs,h⟩ := expectedStep h
    obtain ⟨_,_,hx,h⟩ := step tyStep h
    cases h; exact ⟨rfl,.single ht (.typeRep hr he hp hv hs hx)⟩
  simp only [run_bind_ok (accept_no he),Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨b,_,⟨he,rfl⟩,h⟩ := step either_sound h
  obtain ⟨_,_,hp,h⟩ := step (fun _ _ _ => path_sound) h
  obtain ⟨_,_,hv,h⟩ := step rep_names h
  obtain ⟨hs,h⟩ := expectedStep h
  obtain ⟨_,_,hx,h⟩ := step termRep_sound h
  cases h; exact ⟨rfl,.single ht (.termRep hr he hp hv hs hx)⟩

theorem directive_sound {d} (h : directive.run ⟨ts,i⟩ = .ok (d,u)) :
    u.tokens = ts ∧ DirectiveSyntax ts i d u.index := by
  unfold directive at h
  by_cases hf : SymbolAt ts i "set_flag"
  · simp only [run_bind_ok (accept_yes hf),↓reduceIte] at h
    obtain ⟨_,_,hx,h⟩ := step (fun _ _ _ => name_sound) h
    obtain ⟨he,h⟩ := expectedStep h
    obtain ⟨_,_,hy,h⟩ := step (fun _ _ _ => name_sound) h
    cases h; exact ⟨rfl,.flag hf hx he hy⟩
  simp only [run_bind_ok (accept_no hf),Bool.false_eq_true,↓reduceIte,run_bind_ok peek_run] at h
  split at h
  · exact single_sound _ _ _ h
  obtain ⟨_,k,ht,h⟩ := step (fun _ _ _ => targets_sound) h
  by_cases he : SymbolAt ts k "rename"
  · simp only [run_bind_ok (accept_yes he),↓reduceIte] at h
    obtain ⟨c,_,⟨hc,rfl⟩,h⟩ := step component_sound h
    rw [run_bind_ok atSym_run] at h
    split at h
    · rename_i hh
      obtain ⟨hc',ha⟩ := Bool.and_eq_true_iff.mp hh
      have e : c = .mod := by cases c <;> first | rfl | contradiction
      subst c
      have hs := symbol_of_peek ((sym_test _ _).mp ha)
      rw [run_bind_ok next_run] at h
      obtain ⟨_,_,hx,h⟩ := step (fun _ _ _ => name_sound) h
      cases h; exact ⟨rfl,.filtered ht (.currentModule he hc hs hx)⟩
    · obtain ⟨_,_,hp,h⟩ := step (fun _ _ _ => path_sound) h
      obtain ⟨hs,h⟩ := expectedStep h
      obtain ⟨_,_,hx,h⟩ := step (fun _ _ _ => name_sound) h
      cases h; exact ⟨rfl,.filtered ht (.rename he hc hp hs hx)⟩
  simp only [run_bind_ok (accept_no he),Bool.false_eq_true,↓reduceIte] at h
  by_cases he : SymbolAt ts k "ascii_rep"
  · simp only [run_bind_ok (accept_yes he),↓reduceIte] at h
    obtain ⟨c,_,⟨hc,rfl⟩,h⟩ := step component_sound h
    obtain ⟨_,_,hp,h⟩ := step (fun _ _ _ => path_sound) h
    obtain ⟨hs,h⟩ := expectedStep h
    obtain ⟨_,_,hx,h⟩ := step (fun _ _ _ => backend_sound) h
    cases h; exact ⟨rfl,.filtered ht (.ascii he hc hp hs hx)⟩
  simp only [run_bind_ok (accept_no he),Bool.false_eq_true,↓reduceIte] at h
  by_cases he : SymbolAt ts k "compile_message"
  · simp only [run_bind_ok (accept_yes he),↓reduceIte] at h
    obtain ⟨_,_,hp,h⟩ := step (fun _ _ _ => path_sound) h
    obtain ⟨hs,h⟩ := expectedStep h
    obtain ⟨_,_,⟨hx,rfl⟩,h⟩ := step raw_string h
    cases h; exact ⟨rfl,.filtered ht (.message he hp hs hx)⟩
  simp only [run_bind_ok (accept_no he),Bool.false_eq_true,↓reduceIte] at h
  by_cases he : SymbolAt ts k "termination_argument"
  · simp only [run_bind_ok (accept_yes he),↓reduceIte] at h
    obtain ⟨_,_,hp,h⟩ := step (fun _ _ _ => path_sound) h
    obtain ⟨hs,h⟩ := expectedStep h
    obtain ⟨_,_,⟨hx,rfl⟩,h⟩ := step either_sound h
    cases h; exact ⟨rfl,.filtered ht (.termination he hp hs hx)⟩
  simp only [run_bind_ok (accept_no he),Bool.false_eq_true,↓reduceIte] at h
  by_cases he : SymbolAt ts k "pattern_match"
  case neg => rw [run_bind_ok (accept_no he)] at h; cases h
  simp only [run_bind_ok (accept_yes he),↓reduceIte] at h
  obtain ⟨_,_,⟨ha,rfl⟩,h⟩ := step either_sound h
  obtain ⟨_,_,hp,h⟩ := step (fun _ _ _ => path_sound) h
  obtain ⟨_,_,hv,h⟩ := step params_sound h
  obtain ⟨hs,h⟩ := expectedStep h
  obtain ⟨hl,h⟩ := expectedStep h
  obtain ⟨_,l,⟨_,hx⟩,h⟩ := step (semiList_sound (fun _ _ _ => path_sound)) h
  obtain ⟨hr,h⟩ := expectedStep h
  obtain ⟨b,hb,_⟩ := nameStart_run ts (l+1)
  rw [run_bind_ok hb] at h
  cases b
  · cases h; exact ⟨rfl,.filtered ht (.patterns he ha hp hv hs hl hx hr .none)⟩
  · obtain ⟨_,_,hm,h⟩ := step (fun _ _ _ => path_sound) h
    cases h; exact ⟨rfl,.filtered ht (.patterns he ha hp hv hs hl hx hr (.some hm))⟩

private theorem sym_cover {op} (h : SymbolAt ts i op) : Covers ts i (i+1) h.choose :=
  covers_one h.choose_spec (by simp)

private theorem backend_cover {x} (h : BackendSyntax ts i x j) : ∃ s, Covers ts i j s := by
  obtain ⟨⟨_,ht⟩,rfl⟩ := h
  exact ⟨_,covers_one ht (by simp)⟩

private theorem rep_cover {s x k} (hc : Covers ts i j s) (h : TermRepSyntax ts j x k) :
    ∃ s, Covers ts i k s := by
  cases h with
  | undefined => exact ⟨_,hc⟩
  | replacement he => exact ⟨_,covers_join hc he.covers (by omega)⟩
  | operator _ hh hb =>
    exact ⟨_,covers_join hc (backend_cover hb).choose_spec (by cases hh <;> omega)⟩
  | special _ ht hs =>
    obtain ⟨_,_,ht⟩ := ht
    exact series_extend (covers_join hc (covers_one ht (by simp)) (by omega)) hs (fun _ _ _ h => ⟨_,h.covers⟩)

private theorem single_cover {d t} (h : TargetDirective ts t i d j) : ∃ s, Covers ts i j s := by
  cases h with
  | sorts hl hp he hs =>
    have hc := covers_join (sym_cover hl) (sym_cover he) (by have := hp.covers.choose_spec.1; omega)
    exact series_extend hc hs (by
      intro _ _ _ h
      cases h with
      | wild ht => exact ⟨_,sym_cover ht⟩
      | named hb => exact backend_cover hb)
  | typeRep hl _ hp hs _ ht =>
    have := (params_cover hp.covers.choose_spec hs).choose_spec.1
    exact ⟨_,covers_join (sym_cover hl) ht.covers (by omega)⟩
  | termRep hl _ hp hs he ht =>
    have := series_le hs (fun _ _ => Nat.le_of_eq) (by rintro _ _ _ ⟨_,rfl⟩; omega)
    have := hp.covers.choose_spec.1
    exact rep_cover (covers_join (sym_cover hl) (sym_cover he) (by omega)) ht

private theorem filtered_cover {d f} (h : FilteredDirective ts f i d j) : ∃ s, Covers ts i j s := by
  cases h with
  | currentModule hl _ _ hx => exact ⟨_,covers_join (sym_cover hl) hx.covers (by omega)⟩
  | rename hl _ hp _ hx =>
    exact ⟨_,covers_join (sym_cover hl) hx.covers (by have := hp.covers.choose_spec.1; omega)⟩
  | ascii hl _ hp _ hb =>
    exact ⟨_,covers_join (sym_cover hl) (backend_cover hb).choose_spec (by have := hp.covers.choose_spec.1; omega)⟩
  | message hl hp _ ht =>
    obtain ⟨_,_,ht⟩ := ht
    exact ⟨_,covers_join (sym_cover hl) (covers_one ht (by simp)) (by have := hp.covers.choose_spec.1; omega)⟩
  | termination hl hp _ he =>
    exact ⟨_,covers_join (sym_cover hl) (sym_cover he) (by have := hp.covers.choose_spec.1; omega)⟩
  | patterns hl _ hp hs _ _ hx hr he =>
    have := (params_cover hp.covers.choose_spec hs).choose_spec.1
    have := semis_le hx (fun _ _ _ h => h.covers.choose_spec.1)
    have hc := covers_join (sym_cover hl) (sym_cover hr) (by omega)
    cases he with
    | none => exact ⟨_,hc⟩
    | some hp => exact ⟨_,covers_join hc hp.covers.choose_spec (by omega)⟩

theorem directive_cover {d} (h : DirectiveSyntax ts i d j) : ∃ s, Covers ts i j s := by
  cases h with
  | flag hl hx _ hy =>
    exact ⟨_,covers_join (sym_cover hl) hy.covers (by have := hx.covers.1; omega)⟩
  | single ht hd =>
    obtain ⟨⟨_,ht⟩,rfl⟩ := ht
    exact ⟨_,covers_join (covers_one ht (by simp)) (single_cover hd).choose_spec (by omega)⟩
  | filtered ht hd =>
    obtain ⟨_,hc⟩ := filtered_cover hd
    cases ht with
    | all => exact ⟨_,hc⟩
    | nonExec h | empty h => exact ⟨_,covers_join (sym_cover h) hc (by omega)⟩
    | only h hs _ | except h hs _ =>
      have := (separated_covers hs (by
        rintro _ _ _ ⟨⟨_,ht⟩,rfl⟩; exact ⟨_,covers_one ht (by simp)⟩)).choose_spec.1
      exact ⟨_,covers_join (sym_cover h) hc (by omega)⟩

end Silmaril.Proofs.Logic.Lem.Surface.Parser
