module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWat.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesSource
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesWatLayout
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesField
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxContext
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDWatModule

@[expose] public section

/-! # Proofs: `KTree` bodies with declared locals satisfy `MBody`

A `KTree` body `c.tcode` only reads the parameters `x_0`, `x_1`. In a function with `nl` declared
locals, the body is read in the local context `x_0, …, x_{nl+1}`. Production `Source.index?` finds
`$x_0` and `$x_1` at indices `0` and `1` there (`DWatModule.plain_get`).

* `mWords_of_kWords`: on every instruction where `kWords` has words, `mWords` has the same.
* `kcursorL`, `kexprL`: `KTreesSource.kcursor` / `kexpr_srcToks` in a local context of `n ≥ 2`
  names. The cursor is by structural induction, and `Source.expr?`'s own budget covers it
  (`foldl_ge`). There is no fuel premise.
* `mBody_klmfn`: `klmfn nl f` satisfies `MBody n` with code `f.2.code`, when every call of `f`
  is below `n ≤ 2 ^ 32` and `2 + nl < 2 ^ 32`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWatKTree

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSource
  (code_length_le plain_call)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatModule (plain_get)

/-! ## Words -/

theorem mWords_ktcode {t : IntType} :
    ∀ c : KTree t, ∀ i ∈ c.tcode, mWords i = kWords i
  | .param _, i, hi => by
    simp only [KTree.tcode, List.mem_singleton] at hi; subst hi; rfl
  | .lit _, i, hi => by
    simp only [KTree.tcode, List.mem_singleton] at hi; subst hi; rfl
  | .bin _ a b, i, hi => by
    simp only [KTree.tcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact mWords_ktcode a i hi
    · exact mWords_ktcode b i hi
    · rfl
  | .call _ a b, i, hi => by
    simp only [KTree.tcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact mWords_ktcode a i hi
    · exact mWords_ktcode b i hi
    · rfl

theorem flatAtoms_mWords {t : IntType} (c : KTree t) :
    flatAtoms mWords c.tcode = c.srcToks := by
  rw [← Param.flatAtoms_ktcode c]
  unfold flatAtoms
  exact List.flatMap_congr fun i hi => by rw [mWords_ktcode c i hi]

/-! ## The cursor in a declared-local context -/

open OpTreeWaxFunc in
/-- **The plain cursor** with locals `x_0, …, x_{n-1}`, `2 ≤ n ≤ 2 ^ 32`. -/
theorem kcursorL (I : IdCtx) (n : Nat) (h : I.locals = localNames n) (h2 : 2 ≤ n)
    (hn32 : n ≤ 2 ^ 32) (nf : Nat) (hF : I.funcs = kFuncNames nf) (hnf : nf ≤ 2 ^ 32)
    (t : IntType) :
    ∀ (c : KTree t), c.callsBelow nf = true → ∀ (f : Nat) (rest : List Text.SExp),
      c.srcToks.length ≤ f →
      (Source.exprFuel? f I (c.srcToks ++ rest)).map Subtype.val =
        (Source.exprFuel? (f - c.code.length) I rest).map fun d => c.code ++ d.1
  | .param k, _, f, rest, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [KTree.srcToks] at hf; omega⟩
    rw [show (KTree.param (t := t) k).srcToks ++ rest = .atom (.sym "local.get") ::
      ([.atom (.id (Convert.localName k.val))] ++ rest) from rfl,
      pgroup_step f' I "local.get" _ rest _ (by decide)
        (plain_get I n k.val h (by omega) hn32 rest)]
    simp [KTree.code]
  | .lit b, _, f, rest, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [KTree.srcToks] at hf; omega⟩
    rw [show (KTree.lit (t := t) b).srcToks ++ rest = .atom (.sym (constKw t)) ::
      ([.atom (.sym (Literal.intSpelling b))] ++ rest) from rfl,
      pgroup_step f' I (constKw t) _ rest _ (CTreeSourceParse.constKw_ne t)
        (CTreeSourceParse.plain_const I t b rest)]
    simp [KTree.code]
  | .bin o a b, hc, f, rest, hf => by
    simp only [KTree.callsBelow, Bool.and_eq_true] at hc
    have hla := code_length_le a
    have hlb := code_length_le b
    simp only [KTree.srcToks, List.length_append, List.length_singleton] at hf
    have e1 : (KTree.bin o a b).srcToks ++ rest =
        a.srcToks ++ (b.srcToks ++ (.atom (.sym (opKeyword t o)) :: rest)) := by
      simp [KTree.srcToks]
    rw [e1, kcursorL I n h h2 hn32 nf hF hnf t a hc.1 f _ (by omega), pmap_prefix,
      kcursorL I n h h2 hn32 nf hF hnf t b hc.2 (f - a.code.length) _ (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - a.code.length - b.code.length = g + 1 :=
      ⟨f - a.code.length - b.code.length - 1, by omega⟩
    rw [hg, pmap_prefix (pre := b.code),
      show (.atom (.sym (opKeyword t o)) :: rest : List Text.SExp) =
        .atom (.sym (opKeyword t o)) :: ([] ++ rest) from rfl,
      pgroup_step g I (opKeyword t o) [] rest _ (OpTreeSourceParse.opKeyword_ne t o)
        (Decompile.Param.plain_op I t o rest)]
    have e2 : f - (KTree.bin o a b).code.length = g := by
      simp only [KTree.code, List.length_append, List.length_singleton]; omega
    rw [e2]
    cases Source.exprFuel? g I rest <;> simp [KTree.code]
  | .call j a b, hc, f, rest, hf => by
    simp only [KTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hla := code_length_le a
    have hlb := code_length_le b
    simp only [KTree.srcToks, List.length_append, List.length_cons, List.length_nil] at hf
    have e1 : (KTree.call j a b).srcToks ++ rest =
        a.srcToks ++ (b.srcToks ++ (.atom (.sym "call") ::
          ([.atom (.id (Convert.funcName j))] ++ rest))) := by
      simp [KTree.srcToks]
    rw [e1, kcursorL I n h h2 hn32 nf hF hnf t a hc.1.2 f _ (by omega), pmap_prefix,
      kcursorL I n h h2 hn32 nf hF hnf t b hc.2 (f - a.code.length) _ (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - a.code.length - b.code.length = g + 1 :=
      ⟨f - a.code.length - b.code.length - 1, by omega⟩
    rw [hg, pmap_prefix (pre := b.code),
      pgroup_step g I "call" _ rest _ (by decide) (plain_call I nf j hF hc.1.1 hnf rest)]
    have e2 : f - (KTree.call j a b).code.length = g := by
      simp only [KTree.code, List.length_append, List.length_singleton]; omega
    rw [e2]
    cases Source.exprFuel? g I rest <;> simp [KTree.code]

open OpTreeSourceParse in
/-- **The expression read** with locals `x_0, …, x_{n-1}`: `Source.expr?` reads a tree's body
tokens as its code. -/
theorem kexprL (I : IdCtx) (n : Nat) (h : I.locals = localNames n) (h2 : 2 ≤ n)
    (hn32 : n ≤ 2 ^ 32) (nf : Nat) (hF : I.funcs = kFuncNames nf) (hnf : nf ≤ 2 ^ 32)
    {t : IntType} (c : KTree t) (hc : c.callsBelow nf = true) :
    (Source.expr? I c.srcToks).map Subtype.val = some c.code := by
  unfold Source.expr?
  have hFo := foldl_ge c.srcToks 1
  have hl := code_length_le c
  have := kcursorL I n h h2 hn32 nf hF hnf t c hc
    (c.srcToks.foldl (fun n x => n + syntaxNodes x + 1) 1) [] (by omega)
  rw [List.append_nil] at this
  rw [this]
  obtain ⟨g, hg⟩ : ∃ g, c.srcToks.foldl (fun n x => n + syntaxNodes x + 1) 1 - c.code.length =
      g + 1 :=
    ⟨c.srcToks.foldl (fun n x => n + syntaxNodes x + 1) 1 - c.code.length - 1, by omega⟩
  rw [hg, show Source.exprFuel? (g + 1) I [] = some ⟨[], .nil⟩ by rw [Source.exprFuel?]]
  simp

/-! ## The instance -/

/-- **`klmfn nl f` satisfies the body interface**, with code `f.2.code`, in a module of
`nf ≤ 2 ^ 32` functions, when every call of `f` is below `nf` and `2 + nl < 2 ^ 32`. -/
theorem mBody_klmfn (nf nl : Nat) (f : KFn) (hnf : nf ≤ 2 ^ 32)
    (hc : f.2.callsBelow nf = true) (hl : 2 + nl < 2 ^ 32) :
    MBody nf (klmfn nl f) f.2.code where
  bounded := hl
  flat := fun i hi => by
    have h := KTreesWatLayout.flatAt_ktcode nf (by
      have : (2 : Nat) ^ 32 ≤ 10 ^ 20 := by decide
      omega) f.2 hc i hi
    rw [mWords_ktcode f.2 i hi]
    exact h
  fixed := KTreesWatLayout.bodyFixed_ktcode f.2
  ne := KTreesWatLayout.tcode_ne f.2
  hints := fun R => by
    show Source.syntaxTypeHints R (flatAtoms mWords f.2.tcode) = []
    rw [flatAtoms_mWords]
    exact OpTreeWaxContext.hints_quiet R _ _ (KTreesField.srcToks_quiet f.2)
  read := fun I hI hF => by
    show (Source.expr? I (flatAtoms mWords f.2.tcode)).map Subtype.val = some f.2.code
    rw [flatAtoms_mWords]
    exact kexprL I (2 + nl) hI (by omega) (by omega) nf hF hnf f.2 hc

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWatKTree
