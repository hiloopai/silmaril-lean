module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeSourceParse
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxFunc

@[expose] public section

/-! # Proofs: the plain source-WAT expression cursor on constant-tree bodies

* `integer_intSpelling`: `Source.integer? N` reads the signed decimal spelling of any `b` as `b`.
  The text relation `IN N (intSpelling b) b` holds (`in_intSpelling`), so `b` is a candidate, and
  `IN` is functional (`in_functional`), so the first candidate is `b`.
* `plain_const`: `Source.plain?` reads `t.const s` as `intConst t b`, for every remainder.
* `ccursor`, `cexpr_srcToks`: the plain cursor on constant trees, as for operator trees.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

theorem integer_intSpelling {N : Nat} (hN : 0 < N) (b : BitVec N) :
    (Source.integer? N (.atom (.sym (Decompile.Literal.intSpelling b)))).map Subtype.val =
      some b := by
  have hin := Decompile.Literal.in_intSpelling hN b
  have hmem := Text.ValuesExamples.in_iff.mp hin
  unfold Source.integer?
  cases hc : Text.ValuesExamples.inCands N (Decompile.Literal.intSpelling b).toList with
  | nil => rw [hc] at hmem; cases hmem
  | cons h tl =>
    have hh : h ∈ Text.ValuesExamples.inCands N (Decompile.Literal.intSpelling b).toList := by
      rw [hc]; exact List.mem_cons_self
    have heq : h = b := Text.Core.in_functional (Text.ValuesExamples.in_iff.mpr hh) hin
    subst heq
    simp [hc]

theorem plain_i32 (I : IdCtx) (b : BitVec 32) (rest : List Text.SExp) :
    ((Source.plain? I (.atom (.sym "i32.const") ::
      .atom (.sym (Decompile.Literal.intSpelling b)) :: rest)).map
      fun p => (p.instruction, p.rest)) = some (.intConst .i32 b, rest) := by
  obtain ⟨⟨v, pb⟩, hb, hv⟩ := Option.map_eq_some_iff.mp (integer_intSpelling (by decide) b)
  change v = b at hv
  subst v
  have e : Source.plain? I (.atom (.sym "i32.const") ::
      .atom (.sym (Decompile.Literal.intSpelling b)) :: rest) =
      (Source.integer? 32 (.atom (.sym (Decompile.Literal.intSpelling b)))).bind fun c =>
        some ⟨[.atom (.sym "i32.const"), .atom (.sym (Decompile.Literal.intSpelling b))], rest,
          .intConst .i32 c.1, rfl, .i32Const c.2⟩ := rfl
  rw [e, hb]
  rfl

theorem plain_i64 (I : IdCtx) (b : BitVec 64) (rest : List Text.SExp) :
    ((Source.plain? I (.atom (.sym "i64.const") ::
      .atom (.sym (Decompile.Literal.intSpelling b)) :: rest)).map
      fun p => (p.instruction, p.rest)) = some (.intConst .i64 b, rest) := by
  obtain ⟨⟨v, pb⟩, hb, hv⟩ := Option.map_eq_some_iff.mp (integer_intSpelling (by decide) b)
  change v = b at hv
  subst v
  have e : Source.plain? I (.atom (.sym "i64.const") ::
      .atom (.sym (Decompile.Literal.intSpelling b)) :: rest) =
      (Source.integer? 64 (.atom (.sym (Decompile.Literal.intSpelling b)))).bind fun c =>
        some ⟨[.atom (.sym "i64.const"), .atom (.sym (Decompile.Literal.intSpelling b))], rest,
          .intConst .i64 c.1, rfl, .i64Const c.2⟩ := rfl
  rw [e, hb]
  rfl

theorem plain_const (I : IdCtx) (t : IntType) (b : BitVec t.width) (rest : List Text.SExp) :
    ((Source.plain? I ((CTree.lit (t := t) b).srcToks ++ rest)).map
      fun p => (p.instruction, p.rest)) = some (.intConst t b, rest) := by
  cases t
  · exact plain_i32 I b rest
  · exact plain_i64 I b rest

theorem constKw_ne (t : IntType) :
    constKw t ≠ "block" ∧ constKw t ≠ "loop" ∧ constKw t ≠ "if" ∧ constKw t ≠ "try_table" := by
  cases t <;> decide

theorem code_length_le {t : IntType} : ∀ c : CTree t, c.code.length ≤ c.srcToks.length
  | .param k => by simp [CTree.code, CTree.srcToks]
  | .lit b => by simp [CTree.code, CTree.srcToks]
  | .bin o a b => by
    have ha := code_length_le a
    have hb := code_length_le b
    simp only [CTree.code, CTree.srcToks, List.length_append, List.length_singleton]
    omega

open OpTreeWaxFunc OpTreeSourceParse in
/-- **The plain cursor**: a constant tree's body tokens are read as exactly its code, then the
rest. -/
theorem ccursor (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (t : IntType) :
    ∀ (c : CTree t) (f : Nat) (rest : List Text.SExp), c.srcToks.length ≤ f →
      (Source.exprFuel? f I (c.srcToks ++ rest)).map Subtype.val =
        (Source.exprFuel? (f - c.code.length) I rest).map fun d => c.code ++ d.1
  | .param k, f, rest, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [CTree.srcToks] at hf; omega⟩
    rw [show (CTree.param (t := t) k).srcToks ++ rest = .atom (.sym "local.get") ::
      ([.atom (.id (Wax.Full.Decompile.Convert.localName k.val))] ++ rest) from rfl,
      pgroup_step f' I "local.get" _ rest _ (by decide)
        (Decompile.Param.plain_leaf I h t k rest)]
    simp [CTree.code]
  | .lit b, f, rest, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [CTree.srcToks] at hf; omega⟩
    rw [show (CTree.lit (t := t) b).srcToks ++ rest = .atom (.sym (constKw t)) ::
      ([.atom (.sym (Decompile.Literal.intSpelling b))] ++ rest) from rfl,
      pgroup_step f' I (constKw t) _ rest _ (constKw_ne t) (plain_const I t b rest)]
    simp [CTree.code]
  | .bin o a b, f, rest, hf => by
    have hla := code_length_le a
    have hlb := code_length_le b
    simp only [CTree.srcToks, List.length_append, List.length_singleton] at hf
    have e1 : (CTree.bin o a b).srcToks ++ rest =
        a.srcToks ++ (b.srcToks ++ (.atom (.sym (opKeyword t o)) :: rest)) := by
      simp [CTree.srcToks]
    rw [e1, ccursor I h t a f _ (by omega), pmap_prefix,
      ccursor I h t b (f - a.code.length) _ (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - a.code.length - b.code.length = g + 1 :=
      ⟨f - a.code.length - b.code.length - 1, by omega⟩
    rw [hg, pmap_prefix (pre := b.code),
      show (.atom (.sym (opKeyword t o)) :: rest : List Text.SExp) =
        .atom (.sym (opKeyword t o)) :: ([] ++ rest) from rfl,
      pgroup_step g I (opKeyword t o) [] rest _ (opKeyword_ne t o)
        (Decompile.Param.plain_op I t o rest)]
    have e2 : f - (CTree.bin o a b).code.length = g := by
      simp only [CTree.code, List.length_append, List.length_singleton]; omega
    rw [e2]
    cases Source.exprFuel? g I rest <;> simp [CTree.code]

open OpTreeSourceParse in
/-- **The plain expression read**: `Source.expr?` reads a constant tree's body tokens as its
code. -/
theorem cexpr_srcToks (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (t : IntType)
    (c : CTree t) : (Source.expr? I c.srcToks).map Subtype.val = some c.code := by
  unfold Source.expr?
  have hF := foldl_ge c.srcToks 1
  have hl := code_length_le c
  have := ccursor I h t c (c.srcToks.foldl (fun n x => n + syntaxNodes x + 1) 1) [] (by omega)
  rw [List.append_nil] at this
  rw [this]
  obtain ⟨g, hg⟩ : ∃ g, c.srcToks.foldl (fun n x => n + syntaxNodes x + 1) 1 - c.code.length =
      g + 1 :=
    ⟨c.srcToks.foldl (fun n x => n + syntaxNodes x + 1) 1 - c.code.length - 1, by omega⟩
  rw [hg, show Source.exprFuel? (g + 1) I [] = some ⟨[], .nil⟩ by rw [Source.exprFuel?]]
  simp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse
