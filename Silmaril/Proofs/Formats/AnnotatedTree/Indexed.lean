module

public import Silmaril.Formats.AnnotatedTree.Indexed.Defs
import Silmaril.Formats.AnnotatedTree.Thms

public section

/-!
# Proofs for annotation-indexed annotated trees

Traversal/count coherence, the `NaryTree` embedding and its checked inverse (both
roundtrips), the split-presentation isomorphism, and the tokenless-embedding
yield law. See `Silmaril.Formats.AnnotatedTree.Indexed.Thms` for the statements.
-/

namespace Silmaril.Proofs.Formats.AnnotatedTree.Indexed

open Silmaril.Formats.AnnotatedTree
open Silmaril.Formats.AnnotatedTree.Indexed

universe u v w

variable {Ann : Type u} {Tok : Type v} {arity : Ann → Nat}

/-! ### `List.ofFn` / `Fin.foldr` bridging -/

private theorem forestAppend_ofFn {n : Nat} (g : Fin n → NaryTree Ann Tok)
    (s : List Tok) :
    NaryTree.tokensForestAppend (List.ofFn g) s
      = Fin.foldr n (fun i acc => (g i).tokensAppend acc) s := by
  induction n with
  | zero => simp [List.ofFn_zero, NaryTree.tokensForestAppend, Fin.foldr_zero]
  | succ n ih => rw [List.ofFn_succ, NaryTree.tokensForestAppend, Fin.foldr_succ, ih]

private theorem forestCount_ofFn {n : Nat} (g : Fin n → NaryTree Ann Tok) :
    NaryTree.tokenCountForest (List.ofFn g)
      = Fin.foldr n (fun i acc => (g i).tokenCount + acc) 0 := by
  induction n with
  | zero => simp [List.ofFn_zero, NaryTree.tokenCountForest, Fin.foldr_zero]
  | succ n ih => rw [List.ofFn_succ, NaryTree.tokenCountForest, Fin.foldr_succ, ih]

private theorem ofFn_getElem_cast {α : Type w} {l : List α} {m : Nat}
    (h : l.length = m) : List.ofFn (fun i : Fin m => l[Fin.cast h.symm i]) = l := by
  subst h
  simp [List.ofFn_getElem]

private theorem map_toNary_ofFn {a : Ann} {cs : List (ATree arity Tok)}
    (hlen : cs.length = arity a) :
    List.ofFn (fun i : Fin (arity a) => ATree.toNary cs[Fin.cast hlen.symm i])
      = List.map ATree.toNary cs := by
  rw [show (fun i : Fin (arity a) => ATree.toNary cs[Fin.cast hlen.symm i])
        = ATree.toNary ∘ (fun i : Fin (arity a) => cs[Fin.cast hlen.symm i]) from rfl,
    ← List.map_ofFn, ofFn_getElem_cast hlen]

/-! ### Embedding into `NaryTree` -/

theorem toNary_tokensAppend (t : ATree arity Tok) :
    ∀ s, t.toNary.tokensAppend s = t.tokensAppend s := by
  induction t with
  | token value => intro s; rfl
  | node a ch ih =>
      intro s
      show NaryTree.tokensForestAppend (List.ofFn (fun i => (ch i).toNary)) s
        = Fin.foldr (arity a) (fun i acc => (ch i).tokensAppend acc) s
      rw [forestAppend_ofFn]
      have : (fun i acc => (ch i).toNary.tokensAppend acc)
           = (fun (i : Fin (arity a)) acc => (ch i).tokensAppend acc) := by
        funext i acc; exact ih i acc
      rw [this]

theorem toNary_tokens (t : ATree arity Tok) : t.toNary.tokens = t.tokens :=
  toNary_tokensAppend t []

theorem toNary_tokenCount (t : ATree arity Tok) :
    t.toNary.tokenCount = t.tokenCount := by
  induction t with
  | token value => rfl
  | node a ch ih =>
      show NaryTree.tokenCountForest (List.ofFn (fun i => (ch i).toNary))
        = Fin.foldr (arity a) (fun i acc => (ch i).tokenCount + acc) 0
      rw [forestCount_ofFn]
      have : (fun i acc => (ch i).toNary.tokenCount + acc)
           = (fun (i : Fin (arity a)) acc => (ch i).tokenCount + acc) := by
        funext i acc; rw [ih i]
      rw [this]

theorem tokenCount_eq_tokens_length (t : ATree arity Tok) :
    t.tokenCount = t.tokens.length := by
  rw [← toNary_tokenCount, NaryTree.tokenCount_eq_tokens_length, toNary_tokens]

theorem toNary_annotationArity (t : ATree arity Tok) :
    t.toNary.annotationArity = t.annotationArity := by
  cases t with
  | token value => rfl
  | node a ch => simp [ATree.toNary, NaryTree.annotationArity, ATree.annotationArity]

/-! ### Checked inverse from `NaryTree` -/

theorem ofNaryForest?_ofFn {n : Nat} (ch : Fin n → ATree arity Tok)
    (hrec : ∀ i, ofNary? (ch i).toNary = some (ch i)) :
    ofNaryForest? (List.ofFn (fun i => (ch i).toNary)) = some (List.ofFn ch) := by
  induction n with
  | zero => simp [List.ofFn_zero, ofNaryForest?]
  | succ n ih =>
      rw [List.ofFn_succ, ofNaryForest?, hrec 0,
        ih (fun i => ch i.succ) (fun i => hrec i.succ), List.ofFn_succ]

theorem ofNary?_toNary (t : ATree arity Tok) : ofNary? t.toNary = some t := by
  induction t with
  | token value => simp [ATree.toNary, ofNary?]
  | node a ch ih =>
      rw [ATree.toNary, ofNary?]
      simp only [ofNaryForest?_ofFn ch ih]
      rw [dite_eq_left (List.length_ofFn)]
      apply congrArg some
      apply congrArg (ATree.node a)
      funext i
      rw [Fin.getElem_fin, List.getElem_ofFn]
      exact congrArg ch (Fin.ext rfl)

theorem toNary_of_ofNary? :
    ∀ (n : NaryTree Ann Tok) (t : ATree arity Tok), ofNary? n = some t → t.toNary = n := by
  intro n
  induction n using ofNary?.induct (arity := arity)
    (motive_2 := fun l => ∀ (cs : List (ATree arity Tok)),
        ofNaryForest? l = some cs → List.map ATree.toNary cs = l) with
  | case1 value =>
      intro t h; simp only [ofNary?, Option.some.injEq] at h; subst h; rfl
  | case2 a children hfnone ihf =>
      intro t h; simp [ofNary?, hfnone] at h
  | case3 a children cs hfsome hlen ihf =>
      intro t h
      simp only [ofNary?, hfsome] at h
      rw [dite_eq_left hlen, Option.some.injEq] at h
      subst h
      rw [ATree.toNary, map_toNary_ofFn hlen, ihf cs hfsome]
  | case4 a children cs hfsome hlen ihf =>
      intro t h; simp [ofNary?, hfsome, hlen] at h
  | case5 cs h =>
      simp only [ofNaryForest?, Option.some.injEq] at h; subst h; rfl
  | case6 t rest hnone ihhead cs h =>
      simp [ofNaryForest?, hnone] at h
  | case7 t rest t' hhead hrnone ihhead ihrest cs h =>
      simp [ofNaryForest?, hhead, hrnone] at h
  | case8 t rest t' hhead cs' hrsome ihhead ihrest cs h =>
      simp only [ofNaryForest?, hhead, hrsome, Option.some.injEq] at h
      subst h
      rw [List.map_cons, ihhead t' hhead, ihrest cs' hrsome]

/-! ### Split presentation isomorphism -/

theorem toATree_toSplit (t : ATree arity Tok) : t.toSplit.toATree = t := by
  induction t with
  | token value => rfl
  | node a ch ih =>
      rw [ATree.toSplit]
      split
      · next h =>
          rw [SplitTree.toATree]
          congr 1
          funext i
          exact (Fin.cast h i).elim0
      · next h =>
          rw [SplitTree.toATree]
          congr 1
          funext i
          exact ih i

theorem toSplit_toATree (s : SplitTree arity Tok) : s.toATree.toSplit = s := by
  induction s with
  | token value => rfl
  | zeroLeaf a => rw [SplitTree.toATree, ATree.toSplit, dite_eq_left a.property]
  | posNode a ch ih =>
      rw [SplitTree.toATree, ATree.toSplit, dite_eq_right (by have := a.property; omega)]
      congr 1
      funext i
      exact ih i

/-! ### Tokenless embedding -/

theorem sumYieldAppend_toTokenless (t : ATree arity Tok) :
    ∀ s, ATree.sumYieldAppend t.toTokenless s = t.tokensAppend s := by
  induction t with
  | token value => intro s; rfl
  | node a ch ih =>
      intro s
      rw [ATree.toTokenless, ATree.sumYieldAppend, ATree.tokensAppend]
      have : (fun i acc => ATree.sumYieldAppend (ch i).toTokenless acc)
           = (fun (i : Fin (arity a)) acc => (ch i).tokensAppend acc) := by
        funext i acc; exact ih i acc
      rw [this]

theorem fromTokenless_toTokenless (t : ATree arity Tok) :
    t.toTokenless.fromTokenless = t := by
  induction t with
  | token value => rfl
  | node a ch ih =>
      rw [ATree.toTokenless, ATree.fromTokenless]
      congr 1
      funext i
      exact ih i

theorem toTokenless_fromTokenless (s : ATree (withTokenArity (Tok := Tok) arity) Empty) :
    s.fromTokenless.toTokenless = s := by
  induction s with
  | token value => exact value.elim
  | node annotation ch ih =>
      cases annotation with
      | inl a =>
          rw [ATree.fromTokenless, ATree.toTokenless]
          congr 1
          funext i
          exact ih i
      | inr value =>
          rw [ATree.fromTokenless, ATree.toTokenless]
          congr 1
          funext i
          exact i.elim0

end Silmaril.Proofs.Formats.AnnotatedTree.Indexed
