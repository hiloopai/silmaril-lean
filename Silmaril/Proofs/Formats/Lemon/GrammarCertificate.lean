module
public import Silmaril.Formats.Lemon.Semantics.Defs
import Silmaril.Formats.Lemon.Table.Fold.Thms

namespace Silmaril.Proofs.Formats.Lemon.GrammarCertificate

open Silmaril.Formats.Lemon.Semantics
open Silmaril.Formats.Lemon.Table (Key Lookahead Slot FoldStep FoldChain effectiveLookup)

variable {Q : Type} [DecidableEq Q] {policy : Policy Q}

private theorem lookup_mem {K V : Type} [BEq K] [LawfulBEq K] {items : List (K × V)}
    {key : K} {value : V} (h : items.lookup key = some value) : (key, value) ∈ items := by
  induction items with
  | nil => simp at h
  | cons entry tail ih =>
    obtain ⟨k, v⟩ := entry
    simp only [List.lookup_cons] at h
    split at h
    next same => simp_all
    next _ => exact List.mem_cons_of_mem _ (ih h)

private theorem edge_of_check {edge : Q × Key × Q} (h : policy.hasEdge edge = true) :
    edge ∈ policy.edges := by
  simpa [Policy.hasEdge, List.any_eq_true] using h

private theorem window_of_check {lhs : String} {slots : List Slot} {q : Q}
    (h : policy.checkWindow lhs slots q = true) : policy.window lhs slots q := by
  induction slots generalizing q with
  | nil => exact h
  | cons slot slots ih =>
    simp only [Policy.checkWindow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    refine ⟨h.1, ?_⟩
    intro edge mem to
    have checked := h.2 edge mem
    simp only [to, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact ⟨checked.1, ih checked.2⟩

private theorem cell_checked (h : policy.check = true) {q : Q} {look : Lookahead}
    (known : (policy.select q look).2 ≠ .invalid) :
    policy.checkCell q (policy.select q look) = true := by
  cases admitted : knownInput policy.grammar look with
  | false => exact False.elim (known (by simp [Policy.select, selectRow, admitted]))
  | true =>
    cases hit : policy.rows.lookup q with
    | none => exact False.elim (known (by simp [Policy.select, selectRow, admitted, hit]))
    | some row =>
      have rowCheck := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1) _ (lookup_mem hit)
      have defaultCheck := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rowCheck).1).1
      have directCheck (key : Lookahead) (value : Action Q)
          (cell : row.direct.lookup key = some value) :
          policy.checkCell q (some key, value) = true :=
        (List.all_eq_true.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp rowCheck).1).2) _ (lookup_mem cell)
      simp only [Policy.select, selectRow, admitted, hit, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, effectiveLookup]
      cases direct : row.direct.lookup look with
      | some value => exact directCheck look value direct
      | none =>
        cases look with
        | eof => simpa [direct] using defaultCheck
        | token name =>
          cases fb : policy.grammar.fallback.lookup name with
          | none =>
            cases wild : policy.grammar.wildcard with
            | none => simpa [direct, fb, wild] using defaultCheck
            | some key =>
              cases wc : row.direct.lookup (.token key) with
              | none => simpa [direct, fb, wild, Function.comp_def, wc] using defaultCheck
              | some value =>
                simpa [direct, fb, wild, Function.comp_def, wc] using directCheck _ _ wc
          | some key =>
            cases fc : row.direct.lookup (.token key) with
            | some value => simpa [direct, fb, Function.comp_def, fc] using directCheck _ _ fc
            | none =>
              cases wild : policy.grammar.wildcard with
              | none => simpa [direct, fb, wild, Function.comp_def, fc] using defaultCheck
              | some other =>
                cases wc : row.direct.lookup (.token other) with
                | none => simpa [direct, fb, wild, Function.comp_def, fc, wc] using defaultCheck
                | some value =>
                  simpa [direct, fb, wild, Function.comp_def, fc, wc] using directCheck _ _ wc

public theorem local_of_check (h : policy.check = true) : Local policy where
  shift q look target chosen := by
    have check := cell_checked h (by rw [chosen]; intro impossible; cases impossible)
    cases selected : policy.select q look with
    | mk cell action =>
      simp only [selected] at chosen
      subst action
      rw [selected] at check
      cases cell with
      | none => simp [Policy.checkCell] at check
      | some key =>
        cases key with
        | eof => simp [Policy.checkCell] at check
        | token name => exact ⟨name, rfl, edge_of_check check⟩
  reduce q look id live chosen := by
    have liveCheck : policy.liveTop q = true := by
      simpa [Policy.liveTop, Policy.LiveTop, List.any_eq_true] using live
    have check := cell_checked h (by rw [chosen]; intro impossible; cases impossible)
    cases selected : policy.select q look with
    | mk cell action =>
      simp only [selected] at chosen
      subst action
      rw [selected] at check
      cases rule : policy.production id with
      | none => cases cell <;> simp [Policy.checkCell, liveCheck, rule] at check
      | some prod =>
        refine ⟨prod, rfl, window_of_check ?_⟩
        cases cell with
        | none => simpa [Policy.checkCell, liveCheck, rule] using check
        | some key => cases key <;> simpa [Policy.checkCell, liveCheck, rule] using check
  goto q lhs target jump := by
    cases hit : policy.rows.lookup q with
    | none => simp [Policy.goto, hit] at jump
    | some row =>
      have gotoHit : row.gotos.lookup lhs = some target := by simpa [Policy.goto, hit] using jump
      have rowCheck := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1) _ (lookup_mem hit)
      have foldCheck := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp rowCheck).2) _ (lookup_mem gotoHit)
      exact ⟨FoldChain.of_check (Bool.and_eq_true_iff.mp foldCheck).1,
        edge_of_check (Bool.and_eq_true_iff.mp foldCheck).2⟩
  root q label edge accept := by
    have checked := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2) _ edge
    simpa [Policy.checkRoot, accept] using checked

variable {T : Type} {capacity : Nat}

public theorem wrapFolds_yield (tree : Tree T) (steps : List FoldStep) :
    (tree.wrapFolds steps).yield = tree.yield := by
  induction steps generalizing tree with
  | nil => rfl
  | cons step steps ih => exact ih (.folded step tree)

public theorem wrapFolds_erase (tree : Tree T) (steps : List FoldStep) :
    (tree.wrapFolds steps).eraseFolds = tree.eraseFolds := by
  induction steps generalizing tree with
  | nil => rfl
  | cons step steps ih => exact ih (.folded step tree)

public theorem eraseFoldForest_eq_map (trees : List (Tree T)) :
    Tree.eraseFoldForest trees = trees.map Tree.eraseFolds := by
  induction trees with
  | nil => rfl
  | cons tree trees ih => simp [Tree.eraseFoldForest, ih]

private theorem yield_append (left right : List (Tree T)) :
    Tree.yieldForest (left ++ right) = Tree.yieldForest left ++ Tree.yieldForest right := by
  induction left with
  | nil => rfl
  | cons _ _ ih => simp [Tree.yieldForest, ih, List.append_assoc]

public theorem derives_yield {look : Look T} {stack : List (Frame Q T)} {out : Outcome Q T}
    {trace : Trace T} {n : Nat} (d : Derives policy capacity look stack out trace n) :
    out.yield = stackYield stack ++ look.consumed := by
  induction d with
  | terminal input _ _ =>
    subst look
    simp [Outcome.yield, stackYield, yield_append, Tree.yieldForest, Tree.yield, Look.consumed]
  | start input _ _ =>
    subst look
    simp [Outcome.yield, stackYield, Tree.yieldForest, Look.consumed]
  | production _ _ split _ _ _ _ _ ih =>
    rw [ih, split]
    simp [stackYield, Tree.yieldForest, Tree.yield, List.reverse_append, yield_append, wrapFolds_yield]

public theorem stream_yield {eof : T} {tokens : List (Token T)} {stack : List (Frame Q T)}
    {root : Frame Q T} {trace : Trace T} {bound : Nat}
    (d : Stream policy capacity eof tokens stack root trace bound) :
    root.tree.yield = stackYield stack ++ tokens := by
  induction d with
  | eof finish => simpa [Outcome.yield, Look.consumed] using derives_yield finish
  | token head _ ih =>
    have headYield := derives_yield head
    rw [ih]
    simp only [Outcome.yield, Look.consumed] at headYield
    rw [headYield, List.append_assoc, List.singleton_append]

end Silmaril.Proofs.Formats.Lemon.GrammarCertificate
