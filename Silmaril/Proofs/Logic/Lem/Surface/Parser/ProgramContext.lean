module

public import Silmaril.Logic.Lem.Surface.Parser.Program.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Complete.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Modules.Thms
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Modules
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Targets
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Program
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.ExprContext

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}

private abbrev keywords := ["let","val","type","module","open","include","import","assert","lemma","theorem"]
private def DeclStart (ts : Array Token) (i : Nat) := ∃ s ∈ keywords, SymbolAt ts i s

private theorem action_first {a} (h : ActionSyntax ts i a j) : DeclStart ts i := by
  cases h with
  | openOnly ht | importOnly ht | includeOnly ht | openImport ht | includeImport ht => exact ⟨_,by decide,ht⟩

private theorem program_first {d} (h : ProgramItem ts i d j) : DeclStart ts i := by
  cases h with
  | moduleItem h =>
    cases h with
    | spec ht | alias ht | body ht => exact ⟨_,by decide,ht⟩
    | paths h | backends h => exact action_first h
  | value h => cases h <;> exact ⟨"let",by decide,by assumption⟩
  | claim ht =>
    have hc (c : ClaimKind) : claimWord c ∈ keywords := by cases c <;> decide
    exact ⟨_,hc _,ht⟩
  | types ht | body ht => exact ⟨_,by decide,ht⟩
  | backends h => exact action_first h

private abbrev BlockEnd (ts : Array Token) (i : Nat) := (∃ s, At ts i .eof s) ∨ SymbolAt ts i "end"
private abbrev NextDecl (ts : Array Token) (i : Nat) := BlockEnd ts i ∨ DeclStart ts i
private abbrev DeclEnd (ts : Array Token) (i : Nat) := NextDecl ts i ∨ SymbolAt ts i ";;"
private abbrev moreDecl : P Bool := do return !((← peek) matches .eof | .sym "end")
private abbrev itemP (n : Nat) : P Decl := do
  let d ← declaration (declarations n)
  let _ ← accept ";;"
  return d

private theorem decl_more (h : DeclStart ts i) : Reads moreDecl ts i true i := by
  obtain ⟨s,hs,_,_,ht⟩ := h
  have hf : s ≠ "end" := by intro e; subst s; contradiction
  simp only [Reads,moreDecl,run_bind_ok peek_run,ht,Option.getD_some]
  simp [hf]
  rfl

private theorem decl_stop (h : BlockEnd ts i) : Reads moreDecl ts i false i := by
  rcases h with ⟨_,_,ht⟩ | ⟨_,_,ht⟩ <;> simp only [Reads,moreDecl,run_bind_ok peek_run,ht,Option.getD_some] <;> rfl

private theorem no_sep (h : NextDecl ts i) : ¬ SymbolAt ts i ";;" := by
  rcases h with (⟨_,ht⟩ | ⟨_,ht⟩) | ⟨s,hs,_,ht⟩
  · exact excludes ht (by simp)
  · exact excludes ht (by simp)
  · exact excludes ht (by intro e; cases e; contradiction)

private theorem decl_end (h : DeclEnd ts i) : ExprEnd ts i ∧ TypeEnd ts i ∧ ¬ SymbolAt ts i "and" := by
  have go {s} (ht : SymbolAt ts i s) (hh : s ∈ "end"::";;"::keywords) :
      ExprEnd ts i ∧ TypeEnd ts i ∧ ¬ SymbolAt ts i "and" := by
    have info : s ∉ applicationContinuations ∧ infixInfo s = none ∧
        s ∉ [".","(","_","*","->"] ∧ s ≠ "and" := by
      simp only [keywords,List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
    exact ⟨expr_end_symbol ht info.1 info.2.1,.inr ⟨_,ht,info.2.2.1⟩,excludes ht.choose_spec (by simp [info.2.2.2])⟩
  rcases h with ((⟨_,ht⟩ | ht) | ⟨_,hm,ht⟩) | ht
  · exact ⟨expr_end_eof ht,.inl ⟨_,ht⟩,excludes ht (by simp)⟩
  · exact go ht (by simp)
  · exact go ht (by simp [hm])
  · exact go ht (by simp)

private theorem group_end (h : DeclEnd ts i) : TypeDefEnd ts i := by
  have no {op} (hne : op ∉ "end"::";;"::keywords) : ¬ SymbolAt ts i op := by
    rcases h with ((⟨_,ht⟩ | ⟨_,ht⟩) | ⟨_,hm,_,ht⟩) | ⟨_,ht⟩
    all_goals exact excludes ht (by intro e; cases e <;> simp_all)
  exact ⟨(decl_end h).2.1,no (by decide),no (by decide),no (by decide),no (by decide)⟩

private theorem finish_item {k n d} (he : NextDecl ts k) (hh : DeclRange ts i j k d.span)
    (hp : DeclEnd ts j → Reads (declaration (declarations n)) ts i d j) : Reads (itemP n) ts i d k := by
  rcases hh.2 with rfl | ⟨hs,rfl⟩
  · rw [Reads,itemP,run_bind_ok (hp (.inl he)),run_bind_ok (accept_no (no_sep he))]
    rfl
  · rw [Reads,itemP,run_bind_ok (hp (.inr hs)),run_bind_ok (accept_yes hs)]
    rfl

private theorem backend_read {x} (h : BackendSyntax ts i x j) : Reads backend ts i x j := by
  obtain ⟨⟨_,_,ht⟩,rfl⟩ := h
  simp only [Reads,backend,run_bind_ok peek_run,ht,Option.getD_some,run_bind_ok next_run]; rfl

private theorem spec_read {x a k} (hn : NameSyntax ts i x j) (ha : AsciiSyntax ts j a k)
    (hc : SymbolAt ts k ":") : Reads specName ts i (x,a) (k+1) := by
  rw [Reads,specName,run_bind_ok (name_complete hn)]
  cases ha with
  | none =>
    have hv := excludes (op := "[") hc.choose_spec (by simp)
    simp only [run_bind_ok (accept_no hv),Bool.false_eq_true,↓reduceIte,pure_bind,run_bind_ok (expect_yes hc)]
    rfl
  | some hl hx hr =>
    have hv := backend_read ⟨⟨_,hx⟩,rfl⟩
    simp only [run_bind_ok (accept_yes hl),↓reduceIte,run_bind_ok hv,run_bind_ok (expect_yes hr),
      pure_bind,run_bind_ok (expect_yes hc)]
    rfl

private theorem action_read {n act y k s} (h : ActionSyntax ts i act j) (hc : Covers ts i k s)
    (hf : ¬ SymbolAt ts j "import") (hp : Reads (modules act) ts j y k) :
    Reads (declaration (declarations n)) ts i ⟨s,y⟩ k := by
  simp only [Reads,declaration,located,bind_assoc,run_bind_ok current_run,current_start hc,run_bind_ok peek_run]
  cases h with
  | importOnly ht =>
    obtain ⟨_,_,ht⟩ := ht
    simp only [ht,Option.getD_some,bind_assoc,run_bind_ok next_run,run_bind_ok hp,finish_cover hc]
  | openOnly ht | includeOnly ht =>
    obtain ⟨_,_,ht⟩ := ht
    simp only [ht,Option.getD_some,bind_assoc,run_bind_ok next_run,run_bind_ok (accept_no hf),
      Bool.false_eq_true,↓reduceIte,run_bind_ok hp,finish_cover hc]
  | openImport ht hi | includeImport ht hi =>
    obtain ⟨_,_,ht⟩ := ht
    simp only [ht,Option.getD_some,bind_assoc,run_bind_ok next_run,run_bind_ok (accept_yes hi),
      ↓reduceIte,run_bind_ok hp,finish_cover hc]

private theorem paths_read {act ps} (hs : Series Eq (PathSyntax ts) i ps j) (hne : ps ≠ [])
    (hf : TypeEnd ts j) : ¬ SymbolAt ts i "import" ∧ Reads (modules act) ts i (.modules act ps) j := by
  let cut := fun i => i < ts.size ∧ ¬ SymbolAt ts i "."
  have endCut : cut j := ⟨delimited_bound hf,delimited_exclude hf (by simp)⟩
  have ht : Reads nameStart ts j false j := by
    rcases hf with ⟨_,ht⟩ | ⟨_,⟨_,ht⟩,hh⟩
    · exact nameStart_no ht (by simp) (by simp)
    · exact nameStart_no ht (by simp) (by simp_all)
  obtain ⟨_,_,hs⟩ := series_context (boundary := cut)
    (next := fun a x b => a < b ∧ Reads nameStart ts a true a ∧ Reads path ts a x b ∧ ¬ SymbolAt ts a "import")
    hs (by
      rintro _ _ _ _ rfl hx
      obtain ⟨_,hc⟩ := hx.covers
      obtain ⟨hi,_,_,_,_,ha,_⟩ := hc
      refine ⟨by omega,hi,in_bounds ha,at_exclude ?_⟩
      rcases name_first hx.choose_spec.1 with ⟨_,he⟩ | he <;> simp [he]) endCut (by
      intro _ _ _ hx _ _ hb
      refine ⟨hx.covers.choose_spec.1,nameStart_yes hx.choose_spec.1,path_complete hx hb.1 hb.2,at_exclude ?_⟩
      rcases name_first hx.choose_spec.1 with ⟨_,he⟩ | he <;> simp [he])
  cases hs with
  | nil => contradiction
  | cons he hx hs =>
    cases he
    have hr := many_complete (test := nameStart) (p := path)
      (by rintro _ _ _ _ rfl ⟨ha,hb,hc,_⟩; exact ⟨ha,hb,hc⟩) hs (delimited_bound hf) ht
    refine ⟨hx.2.2.2,?_⟩
    simp only [Reads,modules,run_bind_ok hx.2.1,↓reduceIte,someItems,bind_assoc,run_bind_ok hx.2.2.1,
      run_bind_ok hr,pure_bind]
    rfl

private abbrev backendTest : P Bool := do return (← peek) matches .backend _

private theorem backends_read {act f k xs} (hg : TargetsSyntax ts i f k)
    (hs : Series Eq (BackendSyntax ts) k xs j) (hne : xs ≠ []) (hf : TypeEnd ts j) :
    ¬ SymbolAt ts i "import" ∧ Reads (modules act) ts i (.backendModules act f xs) j := by
  have ht : Reads backendTest ts j false j := by
    rcases hf with ⟨_,_,ht⟩ | ⟨_,⟨_,_,ht⟩,_⟩ <;>
      simp only [Reads,backendTest,run_bind_ok peek_run,ht,Option.getD_some] <;> rfl
  cases hs with
  | nil => contradiction
  | cons he hx hs =>
    cases he
    have hm := many_complete (test := backendTest) (p := backend) (by
      rintro _ _ _ _ rfl h
      have hv := backend_read h
      obtain ⟨⟨_,_,he⟩,rfl⟩ := h
      exact ⟨by omega,by simp only [Reads,backendTest,run_bind_ok peek_run,he,Option.getD_some]; rfl,hv⟩)
      hs (delimited_bound hf) ht
    obtain ⟨_,hh⟩ := hx.1
    have hr := targets_complete hg (excludes hh (by simp)) (excludes hh (by simp)) (excludes hh (by simp))
    have hb : ¬ SymbolAt ts i "import" ∧ Reads nameStart ts i false i := by
      cases hg with
      | all => exact ⟨excludes hh (by simp),nameStart_no hh (by simp) (by simp)⟩
      | nonExec h | empty h | only h | except h =>
        exact ⟨excludes h.choose_spec (by simp),nameStart_no h.choose_spec (by simp) (by simp)⟩
    refine ⟨hb.1,?_⟩
    rename_i k' x xs _
    simp only [Reads,modules,run_bind_ok hb.2,Bool.false_eq_true,↓reduceIte,run_bind_ok hr,
      someItems,bind_assoc,run_bind_ok (backend_read hx),pure_bind]
    change Reads (do let ys ← many backendTest backend; return DeclNode.backendModules act f (x::ys)) ts k' _ j
    rw [Reads,run_bind_ok hm]
    rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser
