module

public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Complete.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Boundary.Thms
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.DelimitedLists
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Names
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Sequences
import all Silmaril.Logic.Lem.Surface.Lexer.Defs

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser
open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat}


private def PatFirst (k : Kind) : Bool :=
  k matches .name _ | .literal _ | .sym "_" | .sym "(" | .sym "<|" | .sym "[" | .sym "[|"

private theorem pat_first {l x} (h : PatternSyntax ts l i x j) : PatFirst (here ts i) := by
  induction h using PatternSyntax.rec
    (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ => True)
    (motive_6 := fun _ _ _ _ => True)
    (motive_7 := fun _ _ _ _ => True) with
  | id hp _ | apply hp _ _ _ =>
    rcases name_first hp.choose_spec.1 with ⟨_,he⟩ | he <;> rw [he] <;> rfl
  | add hn _ _ _ =>
    rcases name_first hn with ⟨_,he⟩ | he <;> rw [he] <;> rfl
  | wild ht | lit ht | unit ht | paren ht | alias ht | typed ht | tuple ht
  | list ht | record ht | vector ht | concat ht => rw [here_at ht]; rfl
  | simple _ ih | pat _ ih | cons _ _ _ ih _ => exact ih
  | _ => intros; trivial

private theorem pat_nonop {k} (h : PatFirst k) : NonOp k := by
  rintro op rfl
  unfold PatFirst at h
  split at h <;> first | contradiction | rename_i e; cases e; decide

private theorem pat_test : Reads patternStart ts i (PatFirst (here ts i)) i := by
  simp only [Reads,patternStart,run_bind_ok peek_run,PatFirst,here]
  rfl

private theorem pat_excludes {l x op} (h : PatternSyntax ts l i x j) (he : PatFirst (.sym op) = false) :
    ¬ SymbolAt ts i op := by
  intro ht
  have hh := pat_first h
  rw [here_at ht.choose_spec,he] at hh
  cases hh

private abbrev PatAtomEnd (ts : Array Token) (i : Nat) :=
  i < ts.size ∧ ¬ SymbolAt ts i "." ∧ ¬ SymbolAt ts i "+"
private abbrev PatAppEnd (ts : Array Token) (i : Nat) :=
  PatAtomEnd ts i ∧ PatFirst (here ts i) = false

private theorem pat_end (h : PatternEnd ts i) : PatAppEnd ts i ∧ ¬ SymbolAt ts i "::" := by
  refine ⟨⟨⟨delimited_bound h,delimited_exclude h (by simp),delimited_exclude h (by simp)⟩,?_⟩,
    delimited_exclude h (by simp)⟩
  rcases h with ⟨_,ht⟩ | ⟨op,⟨_,ht⟩,hne⟩
  · rw [here_at ht]; rfl
  · simp at hne
    simp [here_at ht,PatFirst,hne]

private theorem pat_starts {l x} (h : PatternSyntax ts l i x j) : PatAtomEnd ts i := by
  obtain ⟨_,_,_,_,_,ht,_⟩ := h.covers
  exact ⟨in_bounds ht,pat_excludes h rfl,pat_excludes h rfl⟩

private abbrev AtomReader (ts : Array Token) (p : P Pattern) (n : Nat) :=
  ∀ i x j, PatternSyntax ts .atom i x j → j-i ≤ n → PatAtomEnd ts j → Reads p ts i x j

private theorem pat_args {xs n p} (ih : AtomReader ts p n) (h : Series Eq (PatternSyntax ts .atom) i xs j)
    (hn : j-i ≤ n) (hf : PatAppEnd ts j) :
    i ≤ j ∧ PatAtomEnd ts i ∧ Reads (many patternStart p) ts i xs j := by
  obtain ⟨hi,ht,hs⟩ := series_context (boundary := PatAtomEnd ts)
    (next := fun a x b => a < b ∧ Reads patternStart ts a true a ∧ Reads p ts a x b)
    h (by rintro _ _ _ _ rfl hx; exact ⟨by omega,hx.covers.1,pat_starts hx⟩) hf.1
    (fun _ _ _ hx ha hb he => ⟨hx.covers.1,pat_first hx ▸ pat_test,ih _ _ _ hx (by omega) he⟩)
  exact ⟨hi,ht,many_complete (by rintro _ _ _ _ rfl h; exact h) hs hf.1.1 (hf.2 ▸ pat_test)⟩

private abbrev PatReader (ts : Array Token) (n : Nat) :=
  ∀ i x j, PatternSyntax ts .pat i x j → j-i ≤ n → PatternEnd ts j → Reads (patternP n false) ts i x j

private theorem pattern_id {n p s} (hp : PathSyntax ts i p j) (hc : Covers ts i j s)
    (hf : PatAtomEnd ts j) :
    Reads (patternAtom (patternP n false) (patternP n true)) ts i ⟨s,.app p []⟩ j := by
  have h := nameStart_yes hp.choose_spec.1
  simp only [Reads,patternAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok h,↓reduceIte,
    run_bind_ok (path_complete hp hf.1 hf.2.1),run_bind_ok (test_no hf.2.2),Bool.and_false,Bool.false_eq_true,
    pure_bind,current_start hc,finish_cover hc]

private theorem pattern_atom {n} (ih : PatReader ts n) (ia : AtomReader ts (patternP n true) n) :
    AtomReader ts (patternAtom (patternP n false) (patternP n true)) (n+1) := by
  intro i x j hx hn hf
  cases hx with
  | id hp hc => exact pattern_id hp hc hf
  | wild ht | lit ht =>
    have hb := nameStart_no ht (by simp) (by simp)
    obtain ⟨_,he⟩ := ht
    simp only [Reads,patternAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,he,Option.getD_some,run_bind_ok next_run,pure_bind,finish_run _ _ he]
  | add hx ha hr hd =>
    have hp := path_complete (x := ⟨_,[]⟩) ⟨_,hx,.nil⟩ (in_bounds ha.choose_spec) (excludes ha.choose_spec (by simp))
    obtain ⟨g,hr⟩ := hr
    simp only [Reads,patternAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok (nameStart_yes hx),
      ↓reduceIte,run_bind_ok hp,run_bind_ok (test_yes ha),List.isEmpty_nil,Bool.true_and,current_start hx.covers,
      run_bind_ok next_run,decimal,run_bind_ok peek_run,hr,Option.getD_some,hd,pure_bind,finish_run _ _ hr]
  | unit hl hr =>
    have hb := nameStart_paren hl (by rw [here_at hr]; rintro _ h; cases h; decide)
    obtain ⟨g,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,patternAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok (accept_yes ⟨_,b,hr⟩),
      pure_bind,finish_run _ _ hr]
  | paren hl hp hr | alias hl hp _ _ hr | typed hl hp _ _ hr | tuple hl hp _ _ hr =>
    have hb := nameStart_paren hl (pat_nonop (pat_first hp))
    have hi := hp.covers.1
    obtain ⟨g,hl⟩ := hl
    simp only [Reads,patternAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,
      run_bind_ok (accept_no (pat_excludes (op := ")") hp rfl)),pure_bind]
    first
    | have hv := ih _ _ _ hp (by omega) (.inr ⟨")",⟨_,hr⟩,by simp⟩)
      obtain ⟨b,hr⟩ := hr
      simp only [run_bind_ok hv,run_bind_ok peek_run,hr,Option.getD_some]
      split <;> try (rename_i he; simp at he)
      simp only [bind_assoc,pure_bind,run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]
    | rename_i ha hx
      have he := hx.covers.1
      have hv := ih _ _ _ hp (by omega) (.inr ⟨_,ha,by simp⟩)
      first
      | have ht := name_complete hx
        obtain ⟨_,_,ha⟩ := ha
        obtain ⟨b,hr⟩ := hr
        simp only [run_bind_ok hv,run_bind_ok peek_run,ha,Option.getD_some,bind_assoc,run_bind_ok next_run,
          run_bind_ok ht,pure_bind,run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]
      | have ht := ty_complete hx (.inr ⟨")",⟨_,hr⟩,by simp⟩)
        obtain ⟨_,_,ha⟩ := ha
        obtain ⟨b,hr⟩ := hr
        simp only [run_bind_ok hv,run_bind_ok peek_run,ha,Option.getD_some,bind_assoc,run_bind_ok next_run,
          run_bind_ok ht,pure_bind,run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]
    | rename_i hne hs
      obtain ⟨hc,ht⟩ := comma_items (p := patternP n false) hs hne ⟨_,hr⟩ (fun _ _ _ hx => hx.covers.1)
        (by intro _ _ _ hx hi' hj' h; apply ih _ _ _ hx (by omega); rcases h with h | h <;> exact .inr ⟨_,h,by simp⟩)
      have hle := (series_context (boundary := fun _ => True) (next := PatternSyntax ts .pat) hs
        (by rintro _ _ _ _ ⟨_,rfl⟩ hx; exact ⟨by omega,hx.covers.1,trivial⟩) trivial (fun _ _ _ h _ _ _ => h)).1
      have hv := ih _ _ _ hp (by omega) (.inr ⟨_,hc,by simp⟩)
      obtain ⟨_,_,hc⟩ := hc
      obtain ⟨b,hr⟩ := hr
      simp only [run_bind_ok hv,run_bind_ok peek_run,hc,Option.getD_some,bind_assoc,run_bind_ok next_run,
        run_bind_ok ht,pure_bind,run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]
  | list hl hs hr =>
    have ht := semis_read (p := patternP n false) (empty := true) hs (by simp) ⟨_,hr⟩ (by simp)
      (fun _ _ _ hx => hx.covers.1) (by
        intro _ _ _ hx ha hb h
        refine ⟨pat_excludes hx rfl, ih _ _ _ hx (by omega) ?_⟩
        rcases h with h | h <;> exact .inr ⟨_,h,by simp⟩)
    have hb := nameStart_no hl (by simp) (by simp)
    obtain ⟨_,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,patternAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok ht,pure_bind,
      run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]
  | record hl hne hs hr =>
    have ht := semis_read (p := assignment (patternP n false)) (empty := false) hs (fun _ => hne)
      ⟨_,hr⟩ (by simp) (by
        intro _ _ _ hx
        cases hx with
        | field hp _ hx => have := hp.covers.choose_spec.1; have := hx.covers.1; omega) (by
        intro _ _ _ hx ha hb h
        cases hx with
        | field hp he hx =>
          have hi := hp.covers.choose_spec.1
          have hv := ih _ _ _ hx (by omega) (by rcases h with h | h <;> exact .inr ⟨_,h,by simp⟩)
          have hh := path_complete hp (in_bounds he.choose_spec) (excludes he.choose_spec (by simp))
          refine ⟨at_exclude ?_,?_⟩
          · rcases name_first hp.choose_spec.1 with ⟨_,he⟩ | he <;> simp [he]
          · rw [Reads,assignment,run_bind_ok hh,run_bind_ok (expect_yes he),run_bind_ok hv]
            rfl)
    have hb := nameStart_no hl (by simp) (by simp)
    obtain ⟨_,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,patternAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok ht,pure_bind,
      run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]
  | vector hl hne hs hr =>
    obtain ⟨x,xs,k,rfl,_,hk,_,_,hx,hh,ht⟩ := semi_items (p := patternP n true) hs hne ⟨_,hr⟩
      (by simp) (fun _ _ _ hx => hx.covers.1) (by
        intro _ _ _ hx ha hb h
        refine ⟨pat_excludes hx rfl,ia _ _ _ hx (by omega) (pat_end ?_).1.1⟩
        rcases h with h | h <;> exact .inr ⟨_,h,by simp⟩)
    have htest : PatFirst (here ts k) = false := by
      rcases hh with hh | hh <;> rw [here_at hh.choose_spec] <;> rfl
    have htail : Reads (semiTail "|]" (patternP n true)) ts k xs _ :=
      ht [] (ts.size-k) (by have := in_bounds hr; omega)
    have hb := nameStart_no hl (by simp) (by simp)
    obtain ⟨_,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,patternAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok hx,
      run_bind_ok pat_test,htest,run_bind_ok htail,pure_bind,run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]
  | concat hl hne hs hr =>
    cases hs with
    | nil => contradiction
    | cons he hx hs =>
      cases he
      have hi := hx.covers.1
      obtain ⟨hk,he,ht⟩ := pat_args ia hs (by omega) (pat_end (.inr ⟨_,⟨_,hr⟩,by simp⟩)).1
      have hv := ia _ _ _ hx (by omega) he
      rename_i k _ _
      have htest : PatFirst (here ts k) := by
        cases hs with
        | nil => contradiction
        | cons h hy _ => cases h; exact pat_first hy
      have hb := nameStart_no hl (by simp) (by simp)
      obtain ⟨_,hl⟩ := hl
      obtain ⟨b,hr⟩ := hr
      simp only [Reads,patternAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
        ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,run_bind_ok hv,
        run_bind_ok pat_test,htest,run_bind_ok ht,pure_bind,run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]

private abbrev AtomP (n : Nat) := patternAtom (patternP n false) (patternP n true)

private theorem pat_app {x n} (ia : AtomReader ts (AtomP n) (n+1))
    (h : PatternSyntax ts .app i x j) (hn : j-i ≤ n+1) (hf : PatAppEnd ts j) :
    Reads (patternApp (AtomP n)) ts i x j := by
  cases h with
  | simple hx =>
    have hv := ia _ _ _ hx hn hf.1
    have ht := (pat_args ia (i := j) .nil (by omega) hf).2.2
    have hc := hx.covers
    rw [Reads,patternApp,run_bind_ok hv]
    cases hx <;> first | rfl | simp only [run_bind_ok ht,finish_cover hc]
  | apply hp hs hc =>
    obtain ⟨_,hr⟩ := hp.covers
    obtain ⟨hle,he,ht⟩ := pat_args ia hs (by have := hr.1; omega) hf
    have hv : Reads (AtomP n) ts _ _ _ := pattern_id (n := n) hp hr he
    simp only [Reads,patternApp,run_bind_ok hv,run_bind_ok ht]
    rw [← current_start hr,current_start hc,finish_cover hc]

private theorem pat_chain {i x n} (ia : AtomReader ts (AtomP n) (n+1))
    (h : PatternSyntax ts .pat i x j) (hn : j-i ≤ n+1) (hf : PatternEnd ts j) :
    RightChain ts (fun a y b => a < b ∧ Reads (patternApp (AtomP n)) ts a y b)
      "::" PatternNode.cons i x j := by
  cases h with
  | pat hx => exact .one ⟨hx.covers.1,pat_app ia hx hn (pat_end hf).1⟩
  | cons hx ho hy =>
    have hleft := hx.covers.1
    have hright := hy.covers.1
    have hh : PatAppEnd ts _ := ⟨⟨in_bounds ho.choose_spec,excludes ho.choose_spec (by simp),
      excludes ho.choose_spec (by simp)⟩,by rw [here_at ho.choose_spec]; rfl⟩
    exact .more ⟨hleft,pat_app ia hx (by omega) hh⟩ ho (pat_chain ia hy (by omega) hf)
termination_by j-i
decreasing_by omega

private theorem pat_fuel (n : Nat) : PatReader ts n ∧ AtomReader ts (patternP n true) n := by
  induction n with
  | zero => constructor <;> intro i x j h hn _ <;> have := h.covers.1 <;> omega
  | succ n ih =>
    have ia := pattern_atom ih.1 ih.2
    refine ⟨fun i x j h hn hf => ?_,ia⟩
    exact chainRight_complete (fun _ _ _ h => h) (pat_chain ia h hn hf)
      (delimited_bound hf) (pat_end hf).2

theorem patternP_complete {x n} (h : PatternSyntax ts .pat i x j) (hn : j-i ≤ n) (hf : PatternEnd ts j) :
    Reads (patternP n false) ts i x j := (pat_fuel n).1 _ _ _ h hn hf

theorem pat_complete {x} (h : PatternSyntax ts .pat i x j) (hf : PatternEnd ts j) : Reads pat ts i x j :=
  patternP_complete (n := ts.size-i) h (by have := delimited_bound hf; omega) hf

theorem atomicPats_complete {ps} (h : Series Eq (PatternSyntax ts .atom) i ps j) (hne : ps ≠ [])
    (hf : PatternEnd ts j) : Reads atomicPats ts i ps j := by
  cases h with
  | nil => contradiction
  | cons he hx hs =>
    cases he
    have ih := (pat_fuel (ts := ts) (ts.size-i)).2
    have hi := hx.covers.1
    have hb := delimited_bound hf
    obtain ⟨hle,he,ht⟩ := pat_args ih hs (by omega) (pat_end hf).1
    have hv := ih _ _ _ hx (by omega) he
    rw [Reads,atomicPats,run_bind_ok (show Reads remaining ts i (ts.size-i) i from rfl),
      someItems,run_bind_ok hv,run_bind_ok ht]
    rfl

private theorem ann_read {a} (h : AnnotationSyntax ts i a j) (he : SymbolAt ts j "=") :
    PatternEnd ts i ∧ Reads annotation ts i a j := by
  cases h with
  | none =>
    refine ⟨.inr ⟨_,he,by simp⟩,?_⟩
    rw [Reads,annotation,run_bind_ok (accept_no (excludes he.choose_spec (op := ":") (by simp)))]
    rfl
  | some hc ht =>
    refine ⟨.inr ⟨_,hc,by simp⟩,?_⟩
    have hv := ty_complete ht (.inr ⟨_,he,by simp⟩)
    simp only [Reads,annotation,run_bind_ok (accept_yes hc),↓reduceIte,run_bind_ok hv]
    rfl

theorem binding_complete {rhs : P Expr} {r b flag}
    (h : BindingSyntax ts r flag i b j)
    (hp : ∀ a x, i < a → r a x j → Reads rhs ts a x j) :
    Reads (binding flag rhs) ts i b j := by
  cases h with
  | bind hd ha he hx =>
    rename_i a _ _ _ _
    have hk : i < a := by
      cases hd with
      | value h _ => exact h.covers.1
      | function hn _ hs =>
        obtain ⟨_,hc⟩ := covers_extend hn.covers hs (fun _ _ => Nat.le_of_eq) (fun _ _ _ h => h.covers)
        exact hc.1
    have hv := hp _ _ (by cases ha with
      | none => omega
      | some _ ht => have := ht.covers.1; omega) hx
    obtain ⟨hf,ha⟩ := ann_read ha he
    cases hd with
    | value h hn =>
      simp only [Reads,binding,Bool.false_eq_true,↓reduceIte,run_bind_ok (pat_complete h hf)]
      simp only [pure_bind,run_bind_ok ha,run_bind_ok (expect_yes he),run_bind_ok hv]
      rfl
    | function hn hne hs =>
      cases flag
      · obtain ⟨_,hc⟩ := covers_extend hn.covers hs (fun _ _ => Nat.le_of_eq) (fun _ _ _ h => h.covers)
        have hh := pat_complete (.pat (.apply (id := ⟨_,[]⟩) ⟨_,hn,.nil⟩ hs hc)) hf
        obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil hne
        simp only [Reads,binding,Bool.false_eq_true,↓reduceIte,run_bind_ok hh,pure_bind,
          run_bind_ok ha,run_bind_ok (expect_yes he),run_bind_ok hv]
        rfl
      · simp only [Reads,binding,↓reduceIte,run_bind_ok (name_complete hn),
          run_bind_ok (atomicPats_complete hs hne hf),pure_bind,run_bind_ok ha,run_bind_ok (expect_yes he),
          run_bind_ok hv]
        rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser
