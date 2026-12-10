module

public import Silmaril.Logic.Lem.Surface.Parser.Boundary.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Types.Thms
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Types
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.SeriesComplete
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Chain
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Names
import all Silmaril.Proofs.Logic.Lem.Surface.Parser.Length

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser

open Silmaril.Logic.Lem.Surface Silmaril.Logic.Lem.Surface.Parser Lexer

variable {ts : Array Token} {i j : Nat} {u : Cursor}
private def ArgFirst (k : Kind) : Bool :=
  (k matches .sym "(" | .sym "_" | .tyvar _ | .nvar _ | .backend _ | .name _ | .literal (.num ..))

private theorem length_first {l x} (h : LengthSyntax (At ts) l i x j) :
    ArgFirst (here ts i) ∧ ∀ n, j-i ≤ n → startsLength ts i n = true := by
  induction h with
  | var ht | const ht _ =>
    refine ⟨by rw [here_at ht] <;> rfl, ?_⟩
    intro n hn
    obtain ⟨_,ht⟩ := ht
    cases n <;> first | omega | simp [startsLength,ht]
  | paren hl hx _ ih =>
    refine ⟨by rw [here_at hl] <;> rfl, ?_⟩
    intro n hn
    have := hx.progress
    obtain ⟨_,hl⟩ := hl
    cases n with
    | zero => omega
    | succ n => simp [startsLength,hl,ih.2 n (by omega)]
  | product _ ih | sum _ ih => exact ih
  | times _ _ hr ih _ | plus _ _ hr ih _ =>
    exact ⟨ih.1,fun n hn => ih.2 n (by have := hr.progress; omega)⟩

private theorem starts_named {x} (hx : NameSyntax ts i x j) :
    ArgFirst (here ts i) ∧ ∀ n, startsLength ts i n = false := by
  cases hx with
  | plain ht =>
    refine ⟨by rw [here_at ht] <;> rfl, ?_⟩
    obtain ⟨_,ht⟩ := ht
    intro n; cases n <;> simp [startsLength,ht]
  | @infixName _ _ _ op _ _ hl ho _ hf _ =>
    refine ⟨by rw [here_at hl] <;> rfl, ?_⟩
    have ne : op ≠ "(" := by rintro rfl; contradiction
    obtain ⟨_,hl⟩ := hl
    intro n
    cases n with
    | zero => rfl
    | succ n => cases n <;> simp [startsLength,hl,ho,ne]

private theorem type_first {l x} (h : TypeSyntax ts l i x j) :
    ArgFirst (here ts i) ∧ (l ≠ .arg → ∀ n, startsLength ts i n = false) := by
  induction h using TypeSyntax.rec (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True) with
  | wild ht | var ht | backend ht | applyBackend ht _ _ _ =>
    refine ⟨by rw [here_at ht] <;> rfl, ?_⟩
    obtain ⟨_,ht⟩ := ht
    intro _ n; cases n <;> simp [startsLength,ht]
  | named hp _ | applyName hp _ _ _ =>
    obtain ⟨_,hx,_⟩ := hp
    exact ⟨(starts_named hx).1,fun _ => (starts_named hx).2⟩
  | paren hl _ _ ih =>
    refine ⟨by rw [here_at hl] <;> rfl, ?_⟩
    obtain ⟨_,hl⟩ := hl
    intro _ n; cases n <;> simp [startsLength,hl,ih.2 (by simp)]
  | lengthArg hx => exact ⟨(length_first hx).1,by simp⟩
  | typeArg _ ih | simple _ ih | product _ ih | ty _ ih | arrow _ _ _ ih _ | tuple _ _ _ _ ih _ =>
    exact ⟨ih.1, fun _ => ih.2 (by simp)⟩
  | _ => intros; trivial

private theorem arg_nonop {k} (h : ArgFirst k) : NonOp k := by
  rintro op rfl
  unfold ArgFirst at h
  split at h <;> first | contradiction | rename_i e; cases e; decide

private theorem argStart_eq : Reads typeArgStart ts i (ArgFirst (here ts i)) i := by
  simp only [Reads,typeArgStart,run_bind_ok peek_run,ArgFirst,here]
  rfl

private abbrev AtomEnd (ts : Array Token) (i : Nat) := i < ts.size ∧ ¬ SymbolAt ts i "."
private abbrev AppEnd (ts : Array Token) (i : Nat) := AtomEnd ts i ∧ ArgFirst (here ts i) = false
private abbrev ProdEnd (ts : Array Token) (i : Nat) := AppEnd ts i ∧ ¬ SymbolAt ts i "*"

private theorem type_end {i} (h : TypeEnd ts i) : ProdEnd ts i ∧ ¬ SymbolAt ts i "->" := by
  refine ⟨⟨⟨⟨delimited_bound h,delimited_exclude h (by simp)⟩,?_⟩,delimited_exclude h (by simp)⟩,
    delimited_exclude h (by simp)⟩
  rcases h with ⟨_,ht⟩ | ⟨op,⟨_,ht⟩,hne⟩
  · rw [here_at ht]; rfl
  · simp at hne
    simp [here_at ht,ArgFirst,hne]

private theorem starts_arg {x} (h : TypeSyntax ts .arg i x j) : AtomEnd ts i := by
  obtain ⟨_,_,_,_,_,ht,_⟩ := h.covers
  refine ⟨in_bounds ht,at_exclude ?_⟩
  intro he
  have hh := (type_first h).1
  rw [he] at hh
  contradiction

private theorem length_atom {x} (h : LengthSyntax (At ts) .atom i x j) : Reads (lengthAtom length) ts i x j := by
  cases h with
  | var ht =>
    obtain ⟨_,he⟩ := ht
    simp only [Reads,lengthAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok peek_run,
      he,Option.getD_some,pure_bind,run_bind_ok next_run,finish_run _ _ he]
  | const ht hd =>
    obtain ⟨_,he⟩ := ht
    simp only [Reads,lengthAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok peek_run,
      he,Option.getD_some,decimal,hd,↓reduceIte,pure_bind,run_bind_ok next_run,finish_run _ _ he]
  | paren hl hx hr =>
    have hv := length_complete hx (in_bounds hr) (excludes hr (by simp)) (excludes hr (by simp))
    obtain ⟨_,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,lengthAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok peek_run,
      hl,Option.getD_some,pure_bind,run_bind_ok next_run,run_bind_ok hv,
      run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]

private abbrev Nested (ts : Array Token) (nested : P Ty) (n : Nat) := ∀ i x j, TypeSyntax ts .ty i x j →
  j-i ≤ n → TypeEnd ts j → Reads nested ts i x j

private theorem type_atom {x n nested} (ih : Nested ts nested n) (h : TypeSyntax ts .atom i x j)
    (hn : j-i ≤ n+1) (hf : AtomEnd ts j) : Reads (typeAtom nested) ts i x j := by
  cases h with
  | named hp hc =>
    have hb := nameStart_yes hp.choose_spec.1
    simp only [Reads,typeAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,↓reduceIte,
      run_bind_ok (path_complete hp hf.1 hf.2),pure_bind,current_start hc,finish_cover hc]
  | wild ht | var ht | backend ht =>
    have hb := nameStart_no ht (by simp) (by simp)
    obtain ⟨_,he⟩ := ht
    simp only [Reads,typeAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,he,Option.getD_some,run_bind_ok next_run,pure_bind,finish_run _ _ he]
  | paren hl hx hr =>
    have hb := nameStart_paren hl (arg_nonop (type_first hx).1)
    have hv := ih _ _ _ hx (by have := hx.covers.1; omega) (.inr ⟨")",⟨_,hr⟩,by simp⟩)
    obtain ⟨_,hl⟩ := hl
    obtain ⟨b,hr⟩ := hr
    simp only [Reads,typeAtom,located,bind_assoc,run_bind_ok current_run,run_bind_ok hb,Bool.false_eq_true,
      ↓reduceIte,run_bind_ok peek_run,hl,Option.getD_some,run_bind_ok next_run,pure_bind,run_bind_ok hv,
      run_bind_ok (expect_yes ⟨_,b,hr⟩),finish_run _ _ hr]

private theorem type_arg {x n nested} (ih : Nested ts nested n) (h : TypeSyntax ts .arg i x j)
    (hn : j-i ≤ n+1) (hf : AtomEnd ts j) : Reads (typeArg nested) ts i x j := by
  rw [Reads,typeArg,run_bind_ok (show Reads isLength ts i (startsLength ts i (ts.size-i)) i from rfl)]
  cases h with
  | typeArg hx =>
    rw [(type_first hx).2 (by simp)]
    exact type_atom ih hx hn hf
  | lengthArg hx =>
    simp only [(length_first hx).2 (ts.size-i) (by have := hf.1; omega),↓reduceIte,run_bind_ok (length_atom hx)]
    rfl

private theorem type_args {xs n nested} (ih : Nested ts nested n) (h : Series Eq (TypeSyntax ts .arg) i xs j)
    (hn : j-i ≤ n+1) (hf : AppEnd ts j) :
    i ≤ j ∧ AtomEnd ts i ∧ Reads (many typeArgStart (typeArg nested)) ts i xs j := by
  obtain ⟨hi,ht,hs⟩ := series_context (boundary := AtomEnd ts)
    (next := fun a x b => a < b ∧ Reads typeArgStart ts a true a ∧ Reads (typeArg nested) ts a x b)
    h (by rintro _ _ _ _ rfl hx; exact ⟨by omega,hx.covers.1,starts_arg hx⟩) hf.1
    (fun _ _ _ hx ha hb he =>
      ⟨hx.covers.1,(type_first hx).1 ▸ argStart_eq,type_arg ih hx (by omega) he⟩)
  exact ⟨hi,ht,many_complete (by rintro _ _ _ _ rfl h; exact h) hs hf.1.1 (hf.2 ▸ argStart_eq)⟩

private theorem type_app {x n nested} (ih : Nested ts nested n) (h : TypeSyntax ts .app i x j)
    (hn : j-i ≤ n+1) (hf : AppEnd ts j) : Reads (typeApp nested) ts i x j := by
  cases h with
  | simple hx =>
    have he := type_atom ih hx hn hf.1
    have ht := (type_args ih (i := j) .nil (by omega) hf).2.2
    have hc := hx.covers
    rw [Reads,typeApp,run_bind_ok he]
    cases hx <;> first | rfl | simp only [run_bind_ok ht,finish_cover hc]
  | applyName hp hs hc =>
    obtain ⟨_,hr⟩ := hp.covers
    obtain ⟨hle,he,hs⟩ := type_args ih hs (by have := hr.1; omega) hf
    have hv := type_atom ih (.named hp hr) (by omega) he
    simp only [Reads,typeApp,run_bind_ok hv,run_bind_ok hs]
    rw [← current_start hr, current_start hc,finish_cover hc]
  | applyBackend ht hs hc =>
    obtain ⟨hle,he,hs⟩ := type_args ih hs (by omega) hf
    have hv := type_atom ih (.backend ht) (by omega) he
    simp only [Reads,typeApp,run_bind_ok hv,run_bind_ok hs]
    rw [← current_start (covers_one ht (by simp)),current_start hc,finish_cover hc]

private theorem type_prod {x n} (ih : Nested ts (typeP n) n) (h : TypeSyntax ts .product i x j)
    (hn : j-i ≤ n+1) (hf : ProdEnd ts j) : Reads (typeProduct (typeP n)) ts i x j := by
  cases h with
  | product hx =>
    simp only [Reads,typeProduct,run_bind_ok (type_app ih hx hn hf.1),run_bind_ok atSym_run]
    split
    · rfl
    · rename_i hh
      simp only [Bool.not_eq_true',Bool.not_eq_false,sym_test] at hh
      have hb := hf.1.1.1
      simp only [Array.getElem?_eq_getElem hb,Option.getD_some] at hh
      exact (hf.2 ⟨ts[j].span,ts[j].gap,by rw [Array.getElem?_eq_getElem hb,← hh]⟩).elim
  | tuple hx hn' hs hc =>
    rename_i k _ _ _
    have ht : SymbolAt ts k "*" := by cases hs with
      | nil => contradiction
      | cons hh _ _ => exact hh.1
    have star {a} (ha : SymbolAt ts a "*") : AppEnd ts a :=
      ⟨⟨in_bounds ha.choose_spec,excludes ha.choose_spec (by simp)⟩, by rw [here_at ha.choose_spec]; rfl⟩
    obtain ⟨hle,he,hs⟩ := series_context (boundary := AppEnd ts)
      (next := fun a x b => a < b ∧ Reads (typeApp (typeP n)) ts a x b) hs
      (by rintro _ _ _ _ ⟨hh,rfl⟩ hy; exact ⟨by omega,hy.covers.1,star hh⟩) hf.1
      (fun _ _ _ hy ha hb he => ⟨hy.covers.1,type_app ih hy (by have := hx.covers.1; omega) he⟩)
    have hr := many_complete (test := accept "*") (p := typeApp (typeP n))
      (by rintro _ _ _ _ ⟨hh,rfl⟩ ⟨hi,hv⟩; exact ⟨by omega,accept_yes hh,hv⟩) hs hf.1.1.1 (accept_no hf.2)
    have hv := type_app ih hx (by omega) he
    rw [Reads,typeProduct,run_bind_ok hv,run_bind_ok atSym_run]
    simp only [sym_test _ _ |>.mpr (here_at ht.choose_spec),Bool.not_true,Bool.false_eq_true,↓reduceIte,run_bind_ok hr]
    rw [← current_start hx.covers,current_start hc,finish_cover hc]

private theorem type_chain {i x n} (ih : Nested ts (typeP n) n) (h : TypeSyntax ts .ty i x j)
    (hn : j-i ≤ n+1) (hf : TypeEnd ts j) :
    RightChain ts (fun a y b => a < b ∧ Reads (typeProduct (typeP n)) ts a y b)
      "->" TypeNode.arrow i x j := by
  cases h with
  | ty hx => exact .one ⟨hx.covers.1,type_prod ih hx hn (type_end hf).1⟩
  | arrow hx ho hy =>
    have hleft := hx.covers.1
    have hright := hy.covers.1
    have hh : ProdEnd ts _ :=
      ⟨⟨⟨in_bounds ho.choose_spec,excludes ho.choose_spec (by simp)⟩,
        by rw [here_at ho.choose_spec]; rfl⟩,excludes ho.choose_spec (by simp)⟩
    exact .more ⟨hleft,type_prod ih hx (by omega) hh⟩ ho (type_chain ih hy (by omega) hf)
termination_by j-i
decreasing_by omega

private theorem type_fuel (n : Nat) : Nested ts (typeP n) n := by
  induction n with
  | zero => intro i x j h hn _; have := h.covers.1; omega
  | succ n ih =>
    intro i x j h hn hf
    exact chainRight_complete (fun _ _ _ h => h) (type_chain ih h hn hf)
      (delimited_bound hf) (type_end hf).2

theorem typeP_complete {x n} (h : TypeSyntax ts .ty i x j) (hn : j-i ≤ n) (hf : TypeEnd ts j) :
    Reads (typeP n) ts i x j := type_fuel n _ _ _ h hn hf

theorem ty_complete {x} (h : TypeSyntax ts .ty i x j) (hf : TypeEnd ts j) : Reads ty ts i x j :=
  type_fuel (ts.size-i) i x j h (by have := delimited_bound hf; omega) hf

end Silmaril.Proofs.Logic.Lem.Surface.Parser
