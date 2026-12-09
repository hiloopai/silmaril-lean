module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixed.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFolded.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FoldedCursor.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesSource
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFoldedCursor

@[expose] public section

/-! # Proofs: the mixed flat/folded cursor on `KTree` bodies -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixed

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc (pgroup_step pmap_prefix)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSource (plain_call)

theorem steps_le_fuel {t : IntType} : ∀ {c : KTree t} (m : KMix c), m.steps ≤ m.fuel
  | _, .fold _ => by simp [KMix.steps, KMix.fuel]
  | _, .param _ => le_refl _
  | _, .lit _ => le_refl _
  | _, .bin _ ma mb => by
    have := steps_le_fuel ma; have := steps_le_fuel mb
    simp only [KMix.steps, KMix.fuel]; omega
  | _, .call _ ma mb => by
    have := steps_le_fuel ma; have := steps_le_fuel mb
    simp only [KMix.steps, KMix.fuel]; omega

/-- One folded item: `exprFuel?` reads it with `foldedFuel?`, then continues on the rest. -/
theorem fold_step (I : IdCtx) {t : IntType} (c : KTree t) (g : Nat) (rest : List SExp)
    (code : List Instr) (h : (Source.foldedFuel? g I c.ftree.sexp).map Subtype.val = some code) :
    (Source.exprFuel? (g + 1) I (c.ftree.sexp :: rest)).map Subtype.val =
      (Source.exprFuel? g I rest).map fun d => code ++ d.1 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, c.ftree.sexp = .cons a b := by
    cases c <;> exact ⟨_, _, rfl⟩
  obtain ⟨⟨v, pv⟩, hv, hvv⟩ := Option.map_eq_some_iff.mp h
  change v = code at hvv
  subst hvv
  rw [Source.exprFuel?]
  · simp only [hv, Option.bind_eq_bind, Option.bind_some]
    cases Source.exprFuel? g I rest <;> rfl
  · intro x hx
    rw [hab] at hx
    cases hx

/-- **The mixed cursor.** Under the parameters' locals, the function names `kFuncNames n` with
`n ≤ 2 ^ 32`, every call below `n`, and fuel at least `m.fuel`, production `exprFuel?` reads a
plan's tokens followed by any rest as the tree's code followed by the rest's. -/
theorem mix_cursor (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (n : Nat)
    (hF : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32) {t : IntType} :
    ∀ {c : KTree t} (m : KMix c), c.callsBelow n = true → ∀ (f : Nat) (rest : List SExp),
      m.fuel ≤ f →
      (Source.exprFuel? f I (m.toks ++ rest)).map Subtype.val =
        (Source.exprFuel? (f - m.steps) I rest).map fun d => c.code ++ d.1
  | _, .fold c, hc, f, rest, hf => by
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp only [KMix.fuel] at hf; omega⟩
    have hg : c.ftree.need ≤ g := by simp only [KMix.fuel] at hf; omega
    have hr := foldedFuel_ftree I c.ftree (ftree_reads I h n hF hn c hc) g hg
    rw [ftree_code] at hr
    simp only [KMix.toks, KMix.steps, List.singleton_append, Nat.add_sub_cancel]
    exact fold_step I c g rest c.code hr
  | _, .param k, _, f, rest, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [KMix.fuel] at hf; omega⟩
    rw [show (KMix.param (t := t) k).toks ++ rest = .atom (.sym "local.get") ::
      ([.atom (.id (Convert.localName k.val))] ++ rest) from rfl,
      pgroup_step f' I "local.get" _ rest _ (by decide) (plain_leaf I h t k rest)]
    simp [KTree.code, KMix.steps]
  | _, .lit b, _, f, rest, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp only [KMix.fuel] at hf; omega⟩
    rw [show (KMix.lit (t := t) b).toks ++ rest = .atom (.sym (constKw t)) ::
      ([.atom (.sym (Literal.intSpelling b))] ++ rest) from rfl,
      pgroup_step f' I (constKw t) _ rest _
        (Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.constKw_ne t)
        (Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.plain_const I t b rest)]
    simp [KTree.code, KMix.steps]
  | _, .bin o ma mb, hc, f, rest, hf => by
    simp only [KTree.callsBelow, Bool.and_eq_true] at hc
    have hsa := steps_le_fuel ma
    have hsb := steps_le_fuel mb
    simp only [KMix.fuel] at hf
    have e1 : (KMix.bin o ma mb).toks ++ rest =
        ma.toks ++ (mb.toks ++ (.atom (.sym (opKeyword t o)) :: rest)) := by
      simp [KMix.toks]
    rw [e1, mix_cursor I h n hF hn ma hc.1 f _ (by omega), pmap_prefix,
      mix_cursor I h n hF hn mb hc.2 (f - ma.steps) _ (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - ma.steps - mb.steps = g + 1 :=
      ⟨f - ma.steps - mb.steps - 1, by omega⟩
    rw [hg, pmap_prefix (pre := _),
      show (.atom (.sym (opKeyword t o)) :: rest : List SExp) =
        .atom (.sym (opKeyword t o)) :: ([] ++ rest) from rfl,
      pgroup_step g I (opKeyword t o) [] rest _
        (Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.opKeyword_ne t o)
        (plain_op I t o rest)]
    have e2 : f - (KMix.bin o ma mb).steps = g := by
      simp only [KMix.steps]; omega
    rw [e2]
    cases Source.exprFuel? g I rest <;> simp [KTree.code]
  | _, .call j ma mb, hc, f, rest, hf => by
    simp only [KTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hsa := steps_le_fuel ma
    have hsb := steps_le_fuel mb
    simp only [KMix.fuel] at hf
    have e1 : (KMix.call j ma mb).toks ++ rest =
        ma.toks ++ (mb.toks ++ (.atom (.sym "call") ::
          ([.atom (.id (Convert.funcName j))] ++ rest))) := by
      simp [KMix.toks]
    rw [e1, mix_cursor I h n hF hn ma hc.1.2 f _ (by omega), pmap_prefix,
      mix_cursor I h n hF hn mb hc.2 (f - ma.steps) _ (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - ma.steps - mb.steps = g + 1 :=
      ⟨f - ma.steps - mb.steps - 1, by omega⟩
    rw [hg, pmap_prefix (pre := _),
      pgroup_step g I "call" _ rest _ (by decide) (plain_call I n j hF hc.1.1 hn rest)]
    have e2 : f - (KMix.call j ma mb).steps = g := by
      simp only [KMix.steps]; omega
    rw [e2]
    cases Source.exprFuel? g I rest <;> simp [KTree.code]

/-! ## The all-flat and all-folded plans -/

theorem flat_toks {t : IntType} : ∀ c : KTree t, (KMix.flat c).toks = c.srcToks
  | .param _ => rfl
  | .lit _ => rfl
  | .bin o a b => by simp [KMix.flat, KMix.toks, KTree.srcToks, flat_toks a, flat_toks b]
  | .call j a b => by simp [KMix.flat, KMix.toks, KTree.srcToks, flat_toks a, flat_toks b]

theorem fold_toks {t : IntType} (c : KTree t) : (KMix.fold c).toks = [c.ftree.sexp] := rfl

/-! ## `Source.expr?`'s own budget -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FoldedCursor (budget foldl_budget_add need_le)

theorem foldl_budget_append (A B : List SExp) :
    (A ++ B).foldl budget 1 + 1 = A.foldl budget 1 + B.foldl budget 1 := by
  rw [List.foldl_append]
  obtain ⟨d, hd⟩ : ∃ d, A.foldl budget 1 = 1 + d := by
    have := foldl_budget_add 0 1 A
    simp only [Nat.zero_add] at this
    exact ⟨A.foldl budget 0, by omega⟩
  rw [hd, foldl_budget_add]
  omega

theorem fuel_le_budget {t : IntType} : ∀ {c : KTree t} (m : KMix c),
    m.fuel + 1 ≤ m.toks.foldl budget 1
  | _, .fold c => by
    have := need_le c.ftree
    simp only [KMix.fuel, KMix.toks, List.foldl_cons, List.foldl_nil, budget]
    omega
  | _, .param _ => by simp [KMix.fuel, KMix.toks, KTree.srcToks, budget, syntaxNodes]
  | _, .lit _ => by simp [KMix.fuel, KMix.toks, KTree.srcToks, budget, syntaxNodes]
  | _, .bin o ma mb => by
    have ha := fuel_le_budget ma
    have hb := fuel_le_budget mb
    have h1 := foldl_budget_append (ma.toks ++ mb.toks) [.atom (.sym (opKeyword t o))]
    have h2 := foldl_budget_append ma.toks mb.toks
    simp only [KMix.fuel, KMix.toks]
    simp only [List.foldl_cons, List.foldl_nil, budget, syntaxNodes] at h1
    omega
  | _, .call j ma mb => by
    have ha := fuel_le_budget ma
    have hb := fuel_le_budget mb
    have h1 := foldl_budget_append (ma.toks ++ mb.toks)
      [.atom (.sym "call"), .atom (.id (Convert.funcName j))]
    have h2 := foldl_budget_append ma.toks mb.toks
    simp only [KMix.fuel, KMix.toks]
    simp only [List.foldl_cons, List.foldl_nil, budget, syntaxNodes] at h1
    omega

/-- **The mixed body read** at `Source.expr?`'s own budget: any admissible plan's tokens read as
the tree's code. -/
theorem expr_mix (I : IdCtx) (h : I.locals = [some "x_0", some "x_1"]) (n : Nat)
    (hF : I.funcs = kFuncNames n) (hn : n ≤ 2 ^ 32) {t : IntType} {c : KTree t} (m : KMix c)
    (hc : c.callsBelow n = true) :
    (Source.expr? I m.toks).map Subtype.val = some c.code := by
  unfold Source.expr?
  have hb : m.fuel + 1 ≤ m.toks.foldl (fun n x => n + syntaxNodes x + 1) 1 := fuel_le_budget m
  have hs := steps_le_fuel m
  have := mix_cursor I h n hF hn m hc (m.toks.foldl (fun n x => n + syntaxNodes x + 1) 1) []
    (by omega)
  rw [List.append_nil] at this
  rw [this]
  obtain ⟨g, hg⟩ : ∃ g, m.toks.foldl (fun n x => n + syntaxNodes x + 1) 1 - m.steps = g + 1 :=
    ⟨m.toks.foldl (fun n x => n + syntaxNodes x + 1) 1 - m.steps - 1, by omega⟩
  rw [hg, show Source.exprFuel? (g + 1) I [] = some ⟨[], .nil⟩ by rw [Source.exprFuel?]]
  simp

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesMixed
