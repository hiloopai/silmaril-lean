module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.Defs

@[expose] public section

/-! # Proofs: the source-WAT expression cursor on operator-tree bodies

* `plain_leaf`, `plain_op`: `Source.plain?` consumes exactly one instruction's tokens, by kernel
  reduction of the matching arm with a symbolic remainder. The leaf case resolves `$x_k` through
  locals `[some "x_0", some "x_1"]`.
* `withUsesPlain_leaf`, `withUsesPlain_op`: the uses-tracking wrapper adds no uses.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem localName_zero : Wax.Full.Decompile.Convert.localName 0 = "x_0" := by
  simp only [Wax.Full.Decompile.Convert.localName, Nat.toString_eq_repr,
    Nat.repr_eq_ofList_toDigits, Nat.toDigits_zero]
  rfl

theorem localName_one : Wax.Full.Decompile.Convert.localName 1 = "x_1" := by
  simp only [Wax.Full.Decompile.Convert.localName, Nat.toString_eq_repr,
    Nat.repr_eq_ofList_toDigits, Nat.toDigits_of_lt_base (show 1 < 10 by decide),
    show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
  rfl

theorem unaryIndex_map {k : IndexKind} (I : IdCtx) (name : String)
    (names : List (Option String)) (ctor : Wasm.Idx k → Instr)
    (prove : ∀ {x i}, Text.Idx names x i → Plain I [.atom (.sym name), x] (ctor i) [])
    (x : Text.SExp) (rest : List Text.SExp) :
    (Source.unaryIndex? I name names ctor prove x rest).map (fun p => (p.instruction, p.rest)) =
      (Source.index? names x).map (fun i => (ctor i.1, rest)) := by
  simp only [Source.unaryIndex?]
  cases Source.index? names x <;> rfl

theorem plain_leaf (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (t : IntType)
    (k : Fin 2) (rest : List Text.SExp) :
    ((Source.plain? I ((OpTree.param k).srcToks t ++ rest)).map
      fun p => (p.instruction, p.rest)) = some (.localGet ⟨⟨k.val, by omega⟩⟩, rest) := by
  match k with
  | ⟨0, _⟩ =>
    change ((Source.plain? I (.atom (.sym "local.get") ::
      .atom (.id (Wax.Full.Decompile.Convert.localName 0)) :: rest)).map
        fun p => (p.instruction, p.rest)) = _
    rw [localName_zero]
    show ((Source.unaryIndex? I "local.get" I.locals .localGet Plain.localGet
      (.atom (.id "x_0")) rest).map fun p => (p.instruction, p.rest)) = _
    rw [unaryIndex_map]
    have : (Source.index? (k := .local) I.locals (.atom (.id "x_0"))).map Subtype.val =
        some ⟨⟨0, by decide⟩⟩ := by rw [h]; rfl
    revert this
    cases Source.index? (k := .local) I.locals (.atom (.id "x_0")) <;> simp
  | ⟨1, _⟩ =>
    change ((Source.plain? I (.atom (.sym "local.get") ::
      .atom (.id (Wax.Full.Decompile.Convert.localName 1)) :: rest)).map
        fun p => (p.instruction, p.rest)) = _
    rw [localName_one]
    show ((Source.unaryIndex? I "local.get" I.locals .localGet Plain.localGet
      (.atom (.id "x_1")) rest).map fun p => (p.instruction, p.rest)) = _
    rw [unaryIndex_map]
    have : (Source.index? (k := .local) I.locals (.atom (.id "x_1"))).map Subtype.val =
        some ⟨⟨1, by decide⟩⟩ := by rw [h]; rfl
    revert this
    cases Source.index? (k := .local) I.locals (.atom (.id "x_1")) <;> simp

theorem plain_op (I : IdCtx) (t : IntType) (o : IntBinOp) (rest : List Text.SExp) :
    ((Source.plain? I (.atom (.sym (opKeyword t o)) :: rest)).map
      fun p => (p.instruction, p.rest)) = some (.intBinOp t o, rest) := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> cases rest <;> rfl

theorem withUses_plain (I : IdCtx) (xs : List Text.SExp) (i : Instr) (r : List Text.SExp)
    (h : (Source.plain? I xs).map (fun p => (p.instruction, p.rest)) = some (i, r)) :
    ∃ p, Source.WithUses.plain? I xs = some p ∧ p.instruction = i ∧ p.rest = r ∧ p.uses = [] := by
  unfold Source.WithUses.plain?
  cases hs : Source.plain? I xs with
  | none => rw [hs] at h; cases h
  | some q =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨_, rfl, h.1, h.2, rfl⟩

theorem exprFuel_step (f : Nat) (I : IdCtx) (s : String) (xs : List Text.SExp)
    (hs : s ≠ "block" ∧ s ≠ "loop" ∧ s ≠ "if" ∧ s ≠ "try_table") :
    (Source.WithUses.exprFuel? (f + 1) I (.atom (.sym s) :: xs)).map (fun d => (d.value, d.uses)) =
      (Source.WithUses.plain? I (.atom (.sym s) :: xs)).bind fun p =>
        (Source.WithUses.exprFuel? f I p.rest).map fun d =>
          (p.instruction :: d.value, p.uses ++ d.uses) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  rw [Source.WithUses.exprFuel?]
  simp only []
  split
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases Source.WithUses.plain? I (.atom (.sym s) :: xs) with
    | none => rfl
    | some p =>
      simp only [bind, Option.bind]
      cases Source.WithUses.exprFuel? f I p.rest <;> rfl

/-- One instruction's tokens, read by the plain path. -/
theorem group_step (f : Nat) (I : IdCtx) (s : String) (ys rest : List Text.SExp) (i : Instr)
    (hs : s ≠ "block" ∧ s ≠ "loop" ∧ s ≠ "if" ∧ s ≠ "try_table")
    (hp : (Source.plain? I (.atom (.sym s) :: (ys ++ rest))).map
      (fun p => (p.instruction, p.rest)) = some (i, rest)) :
    (Source.WithUses.exprFuel? (f + 1) I (.atom (.sym s) :: (ys ++ rest))).map
        (fun d => (d.value, d.uses)) =
      (Source.WithUses.exprFuel? f I rest).map fun d => (i :: d.value, d.uses) := by
  obtain ⟨p, hp', hi, hr, hu⟩ := withUses_plain I _ i rest hp
  rw [exprFuel_step f I s _ hs, hp', Option.bind_some, hi, hr, hu]
  simp

theorem leaf_step (f : Nat) (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"])
    (t : IntType) (k : Fin 2) (rest : List Text.SExp) :
    (Source.WithUses.exprFuel? (f + 1) I ((OpTree.param k).srcToks t ++ rest)).map
        (fun d => (d.value, d.uses)) =
      (Source.WithUses.exprFuel? f I rest).map
        fun d => (.localGet ⟨⟨k.val, by omega⟩⟩ :: d.value, d.uses) :=
  group_step f I "local.get" [.atom (.id (Wax.Full.Decompile.Convert.localName k.val))] rest _
    (by decide) (plain_leaf I h t k rest)

theorem opKeyword_ne (t : IntType) (o : IntBinOp) :
    opKeyword t o ≠ "block" ∧ opKeyword t o ≠ "loop" ∧ opKeyword t o ≠ "if" ∧
      opKeyword t o ≠ "try_table" := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> decide

theorem op_step (f : Nat) (I : IdCtx) (t : IntType) (o : IntBinOp) (rest : List Text.SExp) :
    (Source.WithUses.exprFuel? (f + 1) I (.atom (.sym (opKeyword t o)) :: rest)).map
        (fun d => (d.value, d.uses)) =
      (Source.WithUses.exprFuel? f I rest).map fun d => (.intBinOp t o :: d.value, d.uses) :=
  group_step f I (opKeyword t o) [] rest _ (opKeyword_ne t o) (plain_op I t o rest)

theorem map_prefix {xs : List Text.SExp} {I : IdCtx} (pre : List Instr)
    (X : Option (Source.WithUses.Derived Expr (ExprT I xs))) :
    X.map (fun d => (pre ++ d.value, d.uses)) =
      (X.map (fun d => (d.value, d.uses))).map (fun p => (pre ++ p.1, p.2)) := by
  cases X <;> rfl

theorem code_length_le (t : IntType) :
    ∀ e : OpTree, (e.code t).length ≤ (e.srcToks t).length
  | .param k => by simp [OpTree.code, OpTree.srcToks]
  | .bin o a b => by
    have ha := code_length_le t a
    have hb := code_length_le t b
    simp only [OpTree.code, OpTree.srcToks, List.length_append, List.length_singleton]
    omega

/-- **The cursor**: the body tokens of a tree are read as exactly its code, then the rest. -/
theorem cursor (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (t : IntType) :
    ∀ (e : OpTree) (f : Nat) (rest : List Text.SExp), (e.srcToks t).length ≤ f →
      (Source.WithUses.exprFuel? f I (e.srcToks t ++ rest)).map (fun d => (d.value, d.uses)) =
        (Source.WithUses.exprFuel? (f - (e.code t).length) I rest).map
          fun d => (e.code t ++ d.value, d.uses)
  | .param k, f, rest, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [OpTree.srcToks] at hf; omega⟩
    rw [leaf_step f' I h t k rest]
    simp [OpTree.code]
  | .bin o a b, f, rest, hf => by
    have hla := code_length_le t a
    have hlb := code_length_le t b
    simp only [OpTree.srcToks, List.length_append, List.length_singleton] at hf
    have e1 : (OpTree.bin o a b).srcToks t ++ rest =
        a.srcToks t ++ (b.srcToks t ++ (.atom (.sym (opKeyword t o)) :: rest)) := by
      simp [OpTree.srcToks]
    rw [e1, cursor I h t a f _ (by omega), map_prefix,
      cursor I h t b (f - (a.code t).length) _ (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - (a.code t).length - (b.code t).length = g + 1 :=
      ⟨f - (a.code t).length - (b.code t).length - 1, by omega⟩
    rw [hg, map_prefix (pre := b.code t), op_step g I t o rest]
    have e2 : f - ((OpTree.bin o a b).code t).length = g := by
      simp only [OpTree.code, List.length_append, List.length_singleton]; omega
    rw [e2]
    cases Source.WithUses.exprFuel? g I rest <;> simp [OpTree.code]

theorem foldl_ge (xs : List Text.SExp) : ∀ a : Nat,
    a + xs.length ≤ xs.foldl (fun n x => n + syntaxNodes x + 1) a := by
  induction xs with
  | nil => simp
  | cons x xs ih => intro a; have := ih (a + syntaxNodes x + 1); simp; omega

theorem exprFuel_nil (f : Nat) (I : IdCtx) :
    (Source.WithUses.exprFuel? (f + 1) I []).map (fun d => (d.value, d.uses)) = some ([], []) := by
  rw [Source.WithUses.exprFuel?]; rfl

/-- **The expression read**: `expr?` reads a tree's body tokens as exactly its code, with no
uses. -/
theorem expr_srcToks (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (t : IntType)
    (e : OpTree) :
    (Source.WithUses.expr? I (e.srcToks t)).map (fun d => (d.value, d.uses)) =
      some (e.code t, []) := by
  unfold Source.WithUses.expr?
  have hF := foldl_ge (e.srcToks t) 1
  have hl := code_length_le t e
  have := cursor I h t e
    ((e.srcToks t).foldl (fun n x => n + syntaxNodes x + 1) 1) [] (by omega)
  rw [List.append_nil] at this
  rw [this]
  obtain ⟨g, hg⟩ : ∃ g, (e.srcToks t).foldl (fun n x => n + syntaxNodes x + 1) 1 -
      (e.code t).length = g + 1 :=
    ⟨(e.srcToks t).foldl (fun n x => n + syntaxNodes x + 1) 1 - (e.code t).length - 1, by omega⟩
  rw [hg, map_prefix, exprFuel_nil]
  simp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse
