module

public import Silmaril.Logic.Lem.Surface.Parser.Program.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Modules.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Schemes.Thms
import all Silmaril.Logic.Lem.Surface.Defs
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Modules
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Targets
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Relations
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.RelationsComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Classes
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Values
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Program
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.ExprContext
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.ProgramContext
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.TypeComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Expressions

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private abbrev BlockReader (ts : Array Token) (n : Nat) :=
  ∀ i ds j, Series Eq (ProgramItem ts) i ds j → ds ≠ [] → j-i ≤ n → BlockEnd ts j →
    Reads (declarations n) ts i ds j

theorem series_program {ds} (hs : Series Eq (ModuleItem ts) i ds j) :
    Series Eq (ProgramItem ts) i ds j := by
  induction hs with
  | nil => exact .nil
  | cons he hd _ ih => exact .cons he (.moduleItem hd) ih

private theorem module_read {n k l s x ds} (ih : BlockReader ts n)
    (ht : SymbolAt ts i "module") (hx : NameSyntax ts (i+1) x j) (hu : x.val.toList.head?.any Char.isUpper = true)
    (he : SymbolAt ts j "=") (hb : SymbolAt ts (j+1) "struct") (hne : ds ≠ [])
    (hs : Series Eq (ProgramItem ts) (j+2) ds k) (hr : SymbolAt ts k "end") (hd : DeclRange ts i (k+1) l s)
    (hn : l-i ≤ n+1) (hf : NextDecl ts l) : Reads (itemP n) ts i ⟨s,.moduleDef x ds⟩ l := by
  refine finish_item hf hd (fun _ => ?_)
  have hle := range_le hd
  have hv := ih _ _ _ hs hne (by have := hx.covers.1; omega) (.inr hr)
  simp only [Reads,declaration,located,bind_assoc,run_bind_ok current_run,current_start hd.1,run_bind_ok peek_run]
  obtain ⟨_,_,ht⟩ := ht
  simp only [ht,Option.getD_some,bind_assoc,run_bind_ok next_run,run_bind_ok (name_complete hx),hu,↓reduceIte,
    run_bind_ok (expect_yes he),run_bind_ok (accept_yes hb),run_bind_ok hv,run_bind_ok (expect_yes hr),
    pure_bind,finish_cover hd.1]

private theorem backend_item {n k l m s act f xs} (ha : ActionSyntax ts i act j) (ht : TargetsSyntax ts j f k)
    (hne : xs ≠ []) (hs : Series Eq (BackendSyntax ts) k xs l) (hd : DeclRange ts i l m s) (hf : NextDecl ts m) :
    Reads (itemP n) ts i ⟨s,.backendModules act f xs⟩ m := by
  refine finish_item hf hd (fun he => ?_)
  obtain ⟨hb,hr⟩ := backends_read (act := act) ht hs hne (decl_end he).2.1
  exact action_read ha hd.1 hb hr

private theorem spec_item {n k l m s x a t} (ht : SymbolAt ts i "val") (hx : NameSyntax ts (i+1) x j)
    (ha : AsciiSyntax ts j a k) (hc : SymbolAt ts k ":") (hy : SchemeSyntax ts (k+1) t l)
    (hd : DeclRange ts i l m s) (hf : NextDecl ts m) : Reads (itemP n) ts i ⟨s,.spec x a t⟩ m := by
  refine finish_item hf hd (fun he => ?_)
  have hv := spec_read hx ha hc
  have hr := scheme_complete hy (decl_end he).2.1
  simp only [Reads,declaration,located,bind_assoc,run_bind_ok current_run,current_start hd.1,run_bind_ok peek_run]
  obtain ⟨_,_,ht⟩ := ht
  simp only [ht,Option.getD_some,bind_assoc,run_bind_ok next_run,run_bind_ok hv,run_bind_ok hr,pure_bind,finish_cover hd.1]

private theorem old_read {d n} (ih : BlockReader ts n) (h : ModuleItem ts i d j)
    (hn : j-i ≤ n+1) (hf : NextDecl ts j) : Reads (itemP n) ts i d j := by
  cases h with
  | body ht hx hu he hb hne hs hr hd =>
    exact module_read ih ht hx hu he hb hne (series_program hs) hr hd hn hf
  | backends ha hne hs hd => exact backend_item ha .all hne hs hd hf
  | paths ha hne hs hd =>
    refine finish_item hf hd (fun he => ?_)
    apply action_read ha hd.1
    · exact (paths_read (act := .openOnly) hs hne (decl_end he).2.1).1
    · exact (paths_read hs hne (decl_end he).2.1).2
  | alias ht hx hu he hp hd =>
    rename_i b _ _ _ _
    refine finish_item hf hd (fun he' => ?_)
    have hj := (decl_end he').2.1
    have hv := path_complete hp (delimited_bound hj) (delimited_exclude hj (by simp))
    have hs : ¬ SymbolAt ts (b+1) "struct" := at_exclude (by
      rcases name_first hp.choose_spec.1 with ⟨_,hf⟩ | hf <;> simp [hf])
    simp only [Reads,declaration,located,bind_assoc,run_bind_ok current_run,current_start hd.1,run_bind_ok peek_run]
    obtain ⟨_,_,ht⟩ := ht
    simp only [ht,Option.getD_some,bind_assoc,run_bind_ok next_run,run_bind_ok (name_complete hx),hu,↓reduceIte,
      run_bind_ok (expect_yes he),run_bind_ok (accept_no hs),Bool.false_eq_true,run_bind_ok hv,
      pure_bind,finish_cover hd.1]
  | spec ht hx ha hc hy hd => exact spec_item ht hx ha hc (.body .none hy) hd hf

private theorem program_read {d n} (ih : BlockReader ts n) (h : ProgramItem ts i d j)
    (hn : j-i ≤ n+1) (hf : NextDecl ts j) : Reads (itemP n) ts i d j := by
  cases h with
  | moduleItem h => exact old_read ih h hn hf
  | body ht hx hu he hb hne hs hr hd => exact module_read ih ht hx hu he hb hne hs hr hd hn hf
  | backends ha ht hne hs hd => exact backend_item ha ht hne hs hd hf
  | spec ht hx ha hc hy hd => exact spec_item ht hx ha hc hy hd hf
  | relations ht hg hr hs hd =>
    refine finish_item hf hd (fun he => ?_)
    have hv := separated_read (p := rule) hs (delimited_bound (decl_end he).2.1) (decl_end he).2.2
      (fun _ _ _ hx => (rule_covers hx).choose_spec.1) (by
        rintro _ _ _ hx (ha | rfl)
        · exact rule_read hx (expr_end_symbol ha (by decide) (by decide)).1
        · exact rule_read hx (decl_end he).1.1)
    obtain ⟨_,_,_,_,hx,_⟩ := hs
    cases hx with
    | clause hn =>
      obtain ⟨_,_,_,_,_,ha,_⟩ := hn.covers
      have hh := separated_read (p := relation) hr (in_bounds ha)
        (at_exclude (by rcases name_first hn with ⟨_,hv⟩ | hv <;> simp [hv]))
        (fun _ _ _ hx => (relation_covers hx).choose_spec.1) (fun _ _ _ hx _ => relation_read hx)
      obtain ⟨_,_,_,_,hx,_⟩ := hr
      have hs := relation_first hx
      have hf := targets_complete hg (excludes hs.choose_spec (by simp)) (excludes hs.choose_spec (by simp))
        (excludes hs.choose_spec (by simp))
      simp only [Reads,declaration,located,bind_assoc,run_bind_ok current_run,current_start hd.1,run_bind_ok peek_run]
      obtain ⟨_,_,ht⟩ := ht
      simp only [ht,Option.getD_some,bind_assoc,run_bind_ok next_run,run_bind_ok hf,run_bind_ok hh,run_bind_ok hv,
        pure_bind,finish_cover hd.1]
  | directive ht hg hd =>
    refine finish_item hf hd (fun he => ?_)
    have hv := directive_complete hg (directive_end he)
    simp only [Reads,declaration,located,bind_assoc,run_bind_ok current_run,current_start hd.1,run_bind_ok peek_run]
    obtain ⟨_,_,ht⟩ := ht
    simp only [ht,Option.getD_some,bind_assoc,run_bind_ok next_run,run_bind_ok hv,pure_bind,finish_cover hd.1]
  | classItem hc hd => exact finish_item hf hd (fun _ => classBlock_read hc hd.1)
  | types ht hs hd =>
    refine finish_item hf hd (fun he => ?_)
    have hr := separated_read (p := typeDef) hs (delimited_bound (decl_end he).2.1) (decl_end he).2.2
      (fun _ _ _ hx => hx.covers.choose_spec.1) (by
        rintro _ _ _ hx (ha | rfl)
        · apply typeDef_complete hx
          exact ⟨.inr ⟨_,ha,by simp⟩,excludes ha.choose_spec (by simp),excludes ha.choose_spec (by simp),
            excludes ha.choose_spec (by simp),excludes ha.choose_spec (by simp)⟩
        · exact typeDef_complete hx (group_end he))
    simp only [Reads,declaration,located,bind_assoc,run_bind_ok current_run,current_start hd.1,run_bind_ok peek_run]
    obtain ⟨_,_,ht⟩ := ht
    simp only [ht,Option.getD_some,bind_assoc,run_bind_ok next_run,run_bind_ok hr,pure_bind,finish_cover hd.1]
  | value hv hd =>
    refine finish_item hf hd (fun he => ?_)
    have hr := value_read hv (decl_end he).1 (decl_end he).2.2
    have ht : SymbolAt ts i "let" := by cases hv <;> assumption
    simp only [Reads,declaration,located,bind_assoc,run_bind_ok current_run,current_start hd.1,run_bind_ok peek_run]
    obtain ⟨_,_,ht⟩ := ht
    simp only [ht,Option.getD_some,bind_assoc,run_bind_ok hr,pure_bind,finish_cover hd.1]
  | claim ht hg hx hc hy hd =>
    refine finish_item hf hd (fun he => ?_)
    have hv := targets_pat hg (name_patFirst hx)
    have hr := expr_complete hy (decl_end he).1
    simp only [Reads,declaration,located,bind_assoc,run_bind_ok current_run,current_start hd.1,run_bind_ok peek_run]
    obtain ⟨_,_,ht⟩ := ht
    cases ‹ClaimKind› <;> simp only [ht,claimWord,Option.getD_some,bind_assoc,run_bind_ok next_run,claim,
      run_bind_ok hv,run_bind_ok (name_complete hx),run_bind_ok (expect_yes hc),run_bind_ok hr,pure_bind,finish_cover hd.1]

private theorem block_fuel (n : Nat) : BlockReader ts n := by
  induction n with
  | zero =>
    intro _ _ _ hs hne hn
    have := (series_covers (fun _ _ _ => program_covers) hs hne).choose_spec.1
    omega
  | succ n ih =>
    intro i ds j hs hne hn he
    obtain ⟨_,_,hr⟩ := series_context (boundary := NextDecl ts)
      (next := fun a x b => a < b ∧ Reads moreDecl ts a true a ∧ Reads (itemP n) ts a x b) hs
      (by rintro _ _ _ _ rfl hx
          exact ⟨by omega,(program_covers hx).choose_spec.1,.inr (program_first hx)⟩)
      (.inl he) (fun _ _ _ hx ha hb hf =>
        ⟨(program_covers hx).choose_spec.1,decl_more (program_first hx),program_read ih hx (by omega) hf⟩)
    cases hr with
    | nil => contradiction
    | cons hh hx hr =>
      cases hh
      have hj := delimited_bound (decl_end (.inl (.inl he))).2.1
      have ht := many_complete (test := moreDecl) (p := itemP n)
        (by rintro _ _ _ _ rfl h; exact h) hr hj (decl_stop he)
      change Reads (someItems moreDecl (itemP n)) ts _ _ _
      rw [Reads,someItems,run_bind_ok hx.2.2,run_bind_ok ht]
      rfl

theorem program_complete {ds s} (h : Series Eq (ProgramItem ts) i ds j) (hne : ds ≠ [])
    (he : At ts j .eof s) : Reads file ts i ds j := by
  have hr := block_fuel (ts.size-i) i ds j h hne (by have := in_bounds he; omega) (.inl ⟨_,he⟩)
  obtain ⟨_,he⟩ := he
  simp only [Reads,file,run_bind_ok remaining_run,run_bind_ok hr,run_bind_ok peek_run,he,Option.getD_some]
  rfl

theorem parseFileNamed_complete {filename source ds} (hl : tokenize filename source = .ok ts)
    (h : Series Eq (ProgramItem ts) 0 ds (ts.size-1)) (hne : ds ≠ []) :
    parseFileNamed filename source = .ok ⟨filename,source,ds⟩ := by
  obtain ⟨_,he,_⟩ := last_eof (tokenize_stream hl)
  have hr := program_complete h hne he
  unfold Reads at hr
  simp only [parseFileNamed,hl,bind,Except.bind,hr]
  rfl

theorem parseFileNamed_iff {filename source f} (hl : tokenize filename source = .ok ts) :
    parseFileNamed filename source = .ok f ↔ f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      Series Eq (ProgramItem ts) 0 f.decls (ts.size-1) := by
  constructor
  · intro h
    obtain ⟨hn,hs,hne,ts',u,he,hr⟩ := parseFileNamed_output h
    cases he.symm.trans hl
    exact ⟨hn,hs,hne,(program_sound (tokenize_stream hl) hr).2.2⟩
  · rintro ⟨rfl,rfl,hne,hs⟩
    exact parseFileNamed_complete hl hs hne

theorem parseFileNamed_grammar {filename source f} :
    parseFileNamed filename source = .ok f ↔ f.filename = filename ∧ f.source = source ∧ f.decls ≠ [] ∧
      ∃ ts, tokenize filename source = .ok ts ∧ Series Eq (ProgramItem ts) 0 f.decls (ts.size-1) := by
  constructor
  · intro h
    obtain ⟨hn,hs,hne,_,_,hl,hp⟩ := parseFileNamed_output h
    exact ⟨hn,hs,hne,_,hl,(program_sound (tokenize_stream hl) hp).2.2⟩
  · rintro ⟨rfl,rfl,hne,_,hl,hg⟩
    exact parseFileNamed_complete hl hg hne

theorem parseFileNamed_error_iff {filename source} (hl : tokenize filename source = .ok ts) :
    (∃ d, parseFileNamed filename source = .error d) ↔
      ¬ ∃ ds, ds ≠ [] ∧ Series Eq (ProgramItem ts) 0 ds (ts.size-1) := by
  constructor
  · rintro ⟨_,he⟩ ⟨_,hn,hs⟩
    rw [parseFileNamed_complete hl hs hn] at he
    cases he
  · intro hn
    cases h : parseFileNamed filename source with
    | error d => exact ⟨d,rfl⟩
    | ok f => exact (hn ⟨_,((parseFileNamed_iff hl).mp h).2.2⟩).elim

end Silmaril.Proofs.Logic.Lem.Surface.Parser
