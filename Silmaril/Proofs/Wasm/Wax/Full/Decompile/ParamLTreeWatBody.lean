module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeWatBody.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDWatModule
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLFnResolve

@[expose] public section

/-! # Proofs: the WAT body of an `LFn`

In the named-locals context `x_0, …, x_{n-1}` (`DWatModule.dNames n`):
* **Reader.**
  * `ltcursor` (trees whose leaves name any local), `lwcursor` and `lwscursor` (writes).
  * `lexpr`: `Source.expr?` reads `lToks f` as exactly `lBodyCode f`. That is `LFnResolve`'s
    `lCode f` (`lBodyCode_eq`).
* **Tokens.**
  * `flatAtoms_lTcode`: the printed body's word atoms are `lToks f`.
  * `lToks_atoms`, `lToks_quiet`: every token is an atom, and none opens a block or an
    indirect call.
* **Printer.**
  * `flatAt_lTcode`: every instruction is a flat line at depth `1`.
  * `bodyFixed_lTcode`: the pre-layout passes leave the body unchanged.
  * `lTcode_ne`: the body is not empty.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LTreeWatBody

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core
open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeWaxFunc (pgroup_step pmap_prefix)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse (opKeyword_ne foldl_ge)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DWatModule
  (dNames plain_get plain_set idx_atom dWords_get dWords_set dWords_bin classify_get classify_set)

theorem lBodyCode_eq (f : LFn) : lBodyCode f = ParamLFnResolve.lCode f := rfl

theorem idx_eq {k : Nat} (hk : k < 2 ^ 32) : Convert.idx k = ⟨k, hk⟩ :=
  DResolveP.idx_of_lt hk

/-! ## The reader -/

theorem code_length_le {n : Nat} (t : IntType) :
    ∀ e : LTree n, (e.code t).length ≤ (e.watToks t).length
  | .local k => by simp [LTree.code, LTree.watToks]
  | .bin o a b => by
    have ha := code_length_le t a
    have hb := code_length_le t b
    simp only [LTree.code, LTree.watToks, List.length_append, List.length_singleton]
    omega

/-- **The tree cursor** in the context `x_0, …, x_{n-1}`, for leaves naming any local. -/
theorem ltcursor (I : IdCtx) (n : Nat) (hI : I.locals = dNames n) (hn : n ≤ 2 ^ 32)
    (t : IntType) :
    ∀ (e : LTree n) (f : Nat) (rest : List Text.SExp), (e.watToks t).length ≤ f →
      (Source.exprFuel? f I (e.watToks t ++ rest)).map Subtype.val =
        (Source.exprFuel? (f - (e.code t).length) I rest).map fun d => e.code t ++ d.1
  | .local k, f, rest, hf => by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [LTree.watToks] at hf; omega⟩
    rw [show (LTree.local k).watToks t ++ rest = .atom (.sym "local.get") ::
      ([.atom (.id (Convert.localName k.val))] ++ rest) from rfl,
      pgroup_step f' I "local.get" _ rest _ (by decide)
        (plain_get I n k.val hI k.isLt hn rest)]
    simp [LTree.code, idx_eq (show k.val < 2 ^ 32 by omega)]
  | .bin o a b, f, rest, hf => by
    have hla := code_length_le t a
    have hlb := code_length_le t b
    simp only [LTree.watToks, List.length_append, List.length_singleton] at hf
    have e1 : (LTree.bin o a b).watToks t ++ rest =
        a.watToks t ++ (b.watToks t ++ (.atom (.sym (opKeyword t o)) :: rest)) := by
      simp [LTree.watToks]
    rw [e1, ltcursor I n hI hn t a f _ (by omega), pmap_prefix,
      ltcursor I n hI hn t b (f - (a.code t).length) _ (by omega)]
    obtain ⟨g, hg⟩ : ∃ g, f - (a.code t).length - (b.code t).length = g + 1 :=
      ⟨f - (a.code t).length - (b.code t).length - 1, by omega⟩
    rw [hg, pmap_prefix (pre := b.code t),
      show (.atom (.sym (opKeyword t o)) :: rest : List Text.SExp) =
        .atom (.sym (opKeyword t o)) :: ([] ++ rest) from rfl,
      pgroup_step g I (opKeyword t o) [] rest _ (opKeyword_ne t o)
        (Decompile.Param.plain_op I t o rest)]
    have e2 : f - ((LTree.bin o a b).code t).length = g := by
      simp only [LTree.code, List.length_append, List.length_singleton]; omega
    rw [e2]
    cases Source.exprFuel? g I rest <;> simp [LTree.code]

/-- A write's Core code. -/
def lwCode {m : Nat} (t : IntType) (w : Nat × LTree m) : List Instr :=
  w.2.code t ++ [.localSet ⟨Convert.idx w.1⟩]

theorem lwCode_length {m : Nat} (t : IntType) (w : Nat × LTree m) :
    (lwCode t w).length ≤ (lwToks t w).length := by
  have := code_length_le t w.2
  simp [lwCode, lwToks]; omega

/-- **The write cursor.** -/
theorem lwcursor (I : IdCtx) (n : Nat) (hI : I.locals = dNames n) (hn : n ≤ 2 ^ 32)
    (t : IntType) (w : Nat × LTree n) (hw : w.1 < n) (f : Nat) (rest : List Text.SExp)
    (hf : (lwToks t w).length ≤ f) :
    (Source.exprFuel? f I (lwToks t w ++ rest)).map Subtype.val =
      (Source.exprFuel? (f - (lwCode t w).length) I rest).map fun d => lwCode t w ++ d.1 := by
  have hla := code_length_le t w.2
  simp only [lwToks, List.length_append, List.length_cons, List.length_nil] at hf
  rw [show lwToks t w ++ rest = w.2.watToks t ++ (.atom (.sym "local.set") ::
      ([.atom (.id (Convert.localName w.1))] ++ rest)) by simp [lwToks],
    ltcursor I n hI hn t w.2 f _ (by omega), pmap_prefix]
  obtain ⟨g, hg⟩ : ∃ g, f - (w.2.code t).length = g + 1 := ⟨f - (w.2.code t).length - 1, by omega⟩
  rw [hg, pgroup_step g I "local.set" _ rest _ (by decide) (plain_set I n w.1 hI hw hn rest)]
  have e2 : f - (lwCode t w).length = g := by
    simp only [lwCode, List.length_append, List.length_singleton]; omega
  rw [e2]
  cases Source.exprFuel? g I rest <;>
    simp [lwCode, idx_eq (show w.1 < 2 ^ 32 by omega)]

/-- **The writes' cursor.** -/
theorem lwscursor (I : IdCtx) (n : Nat) (hI : I.locals = dNames n) (hn : n ≤ 2 ^ 32)
    (t : IntType) :
    ∀ (ws : List (Nat × LTree n)), (∀ w ∈ ws, w.1 < n) → ∀ (f : Nat) (rest : List Text.SExp),
      (ws.flatMap (lwToks t)).length ≤ f →
      (Source.exprFuel? f I (ws.flatMap (lwToks t) ++ rest)).map Subtype.val =
        (Source.exprFuel? (f - (ws.flatMap (lwCode t)).length) I rest).map
          fun d => ws.flatMap (lwCode t) ++ d.1
  | [], _, f, rest, _ => by
    rw [show ([] : List (Nat × LTree n)).flatMap (lwToks t) ++ rest = rest from rfl]
    simp only [List.flatMap_nil, List.length_nil, Nat.sub_zero, List.nil_append]
  | w :: ws, hws, f, rest, hf => by
    have hw := lwCode_length t w
    simp only [List.flatMap_cons, List.length_append] at hf ⊢
    rw [show (w :: ws).flatMap (lwToks t) ++ rest = lwToks t w ++ (ws.flatMap (lwToks t) ++ rest)
      by simp, lwcursor I n hI hn t w (hws w (by simp)) f _ (by omega), pmap_prefix,
      lwscursor I n hI hn t ws (fun v hv => hws v (List.mem_cons_of_mem _ hv))
        (f - (lwCode t w).length) rest (by omega)]
    rw [show f - (lwCode t w).length - (ws.flatMap (lwCode t)).length =
      f - ((lwCode t w).length + (ws.flatMap (lwCode t)).length) by omega]
    cases Source.exprFuel? (f - ((lwCode t w).length +
      (ws.flatMap (lwCode t)).length)) I rest <;> simp

theorem lwsCode_length (t : IntType) {n : Nat} :
    ∀ ws : List (Nat × LTree n),
      (ws.flatMap (lwCode t)).length ≤ (ws.flatMap (lwToks t)).length
  | [] => le_refl _
  | w :: ws => by
    have := lwCode_length t w
    have := lwsCode_length t ws
    simp only [List.flatMap_cons, List.length_append]; omega

/-- **The body read**: `Source.expr?` reads the body's tokens as exactly `lBodyCode f`. -/
theorem lexpr (I : IdCtx) (f : LFn) (hI : I.locals = dNames (2 + f.nl)) :
    (Source.expr? I (lToks f)).map Subtype.val = some (lBodyCode f) := by
  have hn : 2 + f.nl ≤ 2 ^ 32 := by have := f.bounded; omega
  have hws : ∀ w ∈ f.ws.map (fun w => (w.1.val, w.2)), w.1 < 2 + f.nl := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hw
    exact v.1.isLt
  unfold Source.expr?
  have hF := foldl_ge (lToks f) 1
  have hl := lwsCode_length f.t (f.ws.map fun w => (w.1.val, w.2))
  have hle := code_length_le f.t f.e
  set F := (lToks f).foldl (fun n x => n + syntaxNodes x + 1) 1
  have hlen : (lToks f).length = ((f.ws.map fun w => (w.1.val, w.2)).flatMap
      (lwToks f.t)).length + (f.e.watToks f.t).length := by simp [lToks]
  rw [lToks, lwscursor I _ hI hn f.t _ hws F _ (by omega), pmap_prefix,
    show f.e.watToks f.t = f.e.watToks f.t ++ [] by simp,
    ltcursor I _ hI hn f.t f.e _ [] (by omega)]
  obtain ⟨g, hg⟩ : ∃ g, F - ((f.ws.map fun w => (w.1.val, w.2)).flatMap (lwCode f.t)).length -
      (f.e.code f.t).length = g + 1 :=
    ⟨F - ((f.ws.map fun w => (w.1.val, w.2)).flatMap (lwCode f.t)).length -
      (f.e.code f.t).length - 1, by omega⟩
  rw [hg, show Source.exprFuel? (g + 1) I [] = some ⟨[], .nil⟩ by rw [Source.exprFuel?]]
  simp only [Option.map_some, List.append_nil]
  rfl

/-! ## Tokens -/

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat in
theorem flatAtoms_ltcode {n : Nat} (t : IntType) :
    ∀ e : LTree n, flatAtoms dWords (e.tcode t) = e.watToks t
  | .local k => by
    simp [flatAtoms, LTree.tcode, LTree.watToks, dWords_get, idx_atom, classify_get]
  | .bin o a b => by
    have ha := flatAtoms_ltcode t a
    have hb := flatAtoms_ltcode t b
    simp only [flatAtoms] at ha hb
    simp only [flatAtoms, LTree.tcode, List.flatMap_append, LTree.watToks, ha, hb]
    have hk : ∀ c ∈ (opKeyword t o).toList.head?, c ≠ '$' := by
      cases t <;> cases o <;> (try rename_i s; cases s) <;> decide
    simp [dWords_bin, KTreesSource.opKeyword_eq, KTreesSource.classify_sym (opKeyword t o) hk]

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat in
theorem flatAtoms_lTcode (f : LFn) : flatAtoms dWords (lTcode f) = lToks f := by
  have hw : ∀ w : Nat × LTree (2 + f.nl),
      flatAtoms dWords (ParamLFnResolve.wTL f.t w) = lwToks f.t w := by
    intro w
    have := flatAtoms_ltcode f.t w.2
    simp only [flatAtoms] at this
    simp [ParamLFnResolve.wTL, flatAtoms, List.flatMap_append, this, lwToks, dWords_set,
      idx_atom, classify_set]
  rw [ParamLFnResolve.lTcode_eq]
  change _ = (ParamLFnResolve.lws f).flatMap (lwToks f.t) ++ f.e.watToks f.t
  have hf : flatAtoms dWords ((ParamLFnResolve.lws f).flatMap (ParamLFnResolve.wTL f.t)) =
      (ParamLFnResolve.lws f).flatMap (lwToks f.t) := by
    simp only [flatAtoms, List.flatMap_assoc] at hw ⊢
    exact List.flatMap_congr fun w _ => hw w
  have he := flatAtoms_ltcode f.t f.e
  simp only [flatAtoms] at hf he
  simp [flatAtoms, List.flatMap_append, hf, he]

theorem watToks_atoms {n : Nat} (t : IntType) :
    ∀ e : LTree n, ∀ x ∈ e.watToks t, ∃ a, x = .atom a
  | .local k, x, hx => by
    simp [LTree.watToks] at hx; rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
  | .bin o a b, x, hx => by
    simp only [LTree.watToks, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact watToks_atoms t a x hx
    · exact watToks_atoms t b x hx
    · exact ⟨_, rfl⟩

theorem lToks_atoms (f : LFn) : ∀ x ∈ lToks f, ∃ a, x = .atom a := by
  intro x hx
  simp only [lToks, lwToks, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ⟨w, -, (hx | rfl | rfl)⟩ | hx
  · exact watToks_atoms f.t w.2 x hx
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact watToks_atoms f.t f.e x hx

open OpTreeWaxContext in
theorem watToks_quiet {n : Nat} (t : IntType) :
    ∀ e : LTree n, ∀ x ∈ e.watToks t, OpTreeWaxContext.Quiet x
  | .local k, x, hx => by
    simp only [LTree.watToks, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl ⟨_, rfl, by decide⟩
    · exact .inr ⟨_, rfl⟩
  | .bin o a b, x, hx => by
    simp only [LTree.watToks, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact watToks_quiet t a x hx
    · exact watToks_quiet t b x hx
    · exact opKeyword_quiet t o

open OpTreeWaxContext in
theorem lToks_quiet (f : LFn) : ∀ x ∈ lToks f, OpTreeWaxContext.Quiet x := by
  intro x hx
  simp only [lToks, lwToks, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with ⟨w, -, (hx | rfl | rfl)⟩ | hx
  · exact watToks_quiet f.t w.2 x hx
  · exact .inl ⟨_, rfl, by decide⟩
  · exact .inr ⟨_, rfl⟩
  · exact watToks_quiet f.t f.e x hx

/-! ## The printer -/

theorem lTcode_ne (f : LFn) : lTcode f ≠ [] := by
  have : f.e.tcode f.t ≠ [] := by cases f.e <;> simp [LTree.tcode]
  rw [ParamLFnResolve.lTcode_eq]
  simp [this]

theorem bodyFixed_ltcode {n : Nat} (t : IntType) : ∀ e : LTree n, BodyFixed (e.tcode t)
  | .local _ => bodyFixed_localGet _
  | .bin _ a b =>
    bodyFixed_append (bodyFixed_append (bodyFixed_ltcode t a) (bodyFixed_ltcode t b))
      (bodyFixed_binOp _)

theorem bodyFixed_lTcode (f : LFn) : BodyFixed (lTcode f) := by
  rw [ParamLFnResolve.lTcode_eq]
  refine bodyFixed_append ?_ (bodyFixed_ltcode f.t f.e)
  induction ParamLFnResolve.lws f with
  | nil => exact bodyFixed_nil
  | cons w ws ih =>
    rw [List.flatMap_cons]
    exact bodyFixed_append (bodyFixed_append (bodyFixed_ltcode _ _) (bodyFixed_localSet _)) ih

theorem flatAt_ltcode {n : Nat} (t : IntType) (hn : n ≤ 10 ^ 20) :
    ∀ e : LTree n, ∀ i ∈ e.tcode t, FlatAt 1 i (dWords i)
  | .local k, i, hi => by
    simp only [LTree.tcode, List.mem_singleton] at hi
    subst hi
    have h := DWatLayout.local_word k.val (by omega)
    exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.flatAt_localGet 1 _ h.1
      (by have := h.2; simp [Wat.margin]; omega)
  | .bin o a b, i, hi => by
    simp only [LTree.tcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact flatAt_ltcode t hn a i hi
    · exact flatAt_ltcode t hn b i hi
    · exact Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FlatLineLex.flatAt_op 1 (by omega) t o

/-- Every body instruction of `lLowered f` is flat at depth `1`. -/
theorem flatAt_lTcode (f : LFn) : ∀ i ∈ lTcode f, FlatAt 1 i (dWords i) := by
  have hn : 2 + f.nl ≤ 10 ^ 20 := by have := f.bounded; have := DWatLayout.pow32_le; omega
  intro i hi
  rw [ParamLFnResolve.lTcode_eq] at hi
  simp only [List.mem_append, List.mem_flatMap] at hi
  rcases hi with ⟨w, hw, hi⟩ | hi
  · simp only [ParamLFnResolve.wTL, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact flatAt_ltcode f.t hn w.2 i hi
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hw
      have h := DWatLayout.local_word v.1.val (by have := v.1.isLt; omega)
      exact DWatLayout.flatAt_localSet 1 _ h.1 (by have := h.2; simp [Wat.margin]; omega)
  · exact flatAt_ltcode f.t hn f.e i hi

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LTreeWatBody
