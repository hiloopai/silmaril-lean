module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.ModuleRoundtrip
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Hints

@[expose] public section

/-! # `decodeBodies` with a hint table

`decodeBodies_ok` (`ModuleRoundtrip`) runs the body decoder with the empty hint table.
`decodeBodies_ok_table` runs it with any table `t`. Every function index in `t` must name
a body. Each body must read back: its locals, then its expression with the function's
hints from `t` (origin at the end of the locals), detaching to the hint-free body and the
hints by ordinal. The decoded metadata is then, per body, those hints and the priority in
`t`. Bodies with neither get no entry. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Binary (Out)

/-- A loop whose every step yields is a fold. -/
theorem forIn_yield {α σ : Type} (L : List α) (F : α → σ → Except Error (ForInStep σ))
    (g : σ → α → σ) (hF : ∀ x ∈ L, ∀ st, F x st = .ok (.yield (g st x))) (st : σ) :
    forIn L st F = .ok (L.foldl g st) := by
  induction L generalizing st with
  | nil => rfl
  | cons x L ih =>
    rw [List.forIn_cons, hF x List.mem_cons_self st]
    exact ih (fun y hy => hF y (List.mem_cons_of_mem _ hy)) _

/-- A loop whose steps yield along a relation is a fold over the related list. -/
theorem forIn_rel {α β σ : Type} (R : α → β → Prop) (F : α → σ → Except Error (ForInStep σ))
    (G : σ → β → σ) (hF : ∀ x y st, R x y → F x st = .ok (.yield (G st y))) :
    ∀ (L : List α) (Ys : List β) (st : σ), List.Forall₂ R L Ys → forIn L st F = .ok (Ys.foldl G st)
  | [], [], _, _ => rfl
  | x :: L, y :: Ys, st, .cons hxy h => by
    rw [List.forIn_cons, hF x y st hxy]
    exact forIn_rel R F G hF L Ys _ h

theorem forall2_zipIdx {α β : Type} {R : α × Nat → β → Prop} :
    ∀ (l : List α) (k : Nat) (outs : List β), List.Forall₂ R (l.zipIdx k) outs →
      List.Forall₂ (fun x y => R x y.1 ∧ x.2 = y.2) (l.zipIdx k) (outs.zipIdx k)
  | [], _, [], _ => by simp
  | x :: l, k, y :: outs, h => by
    rw [List.zipIdx_cons] at h ⊢
    cases h with
    | cons hxy h' => exact .cons ⟨hxy, rfl⟩ (forall2_zipIdx l (k + 1) outs h')

/-- The hints `decodeBodies` passes to the body of function `f`. -/
def tableHints (t : HintTable) (f : Nat) : List (Nat × Hints Nat) :=
  ((t.hints.find? (·.1 == f)).map (·.2)).getD []

/-- The priority `decodeBodies` records for function `f`. -/
def tablePriority (t : HintTable) (f : Nat) : Option Priority :=
  (t.priorities.find? (·.1 == f)).map (·.2)

/-- What `decodeBodies` needs of the body at position `k` (function `base + k`): its locals
read back, and its expression read back with the table's hints for the function, detaching
to `c.body` and the hints `hs`. -/
def BodyOKT (t : HintTable) (base : Nat) (x : (Nat × ByteArray) × Nat) (y : Code × List (Nat × Hints Nat)) :
    Prop :=
  ∃ u, (∀ off, decodeBodies.runLocals off x.1.2 = .ok ((y.1.locals, true), u)) ∧
    ∃ b', exprOf (x.1.2.extract u x.1.2.size) (tableHints t (base + x.2)).toArray u = .ok b' ∧
      detachHints b' = (y.1.body, y.2)

/-- The metadata entry `decodeBodies` records for the body at position `k`. -/
def metaEntry (t : HintTable) (base : Nat) (y : (Code × List (Nat × Hints Nat)) × Nat) :
    Option (Nat × CodeMetadata) :=
  if y.1.2.isEmpty && (tablePriority t (base + y.2)).isNone then none
  else some (y.2, { hints := y.1.2, priority := tablePriority t (base + y.2) })

theorem foldl_bodies (t : HintTable) (base : Nat) :
    ∀ (l : List (Code × List (Nat × Hints Nat))) (k : Nat) (st : List Code × List (Nat × CodeMetadata) × List Normalized),
      (l.zipIdx k).foldl (fun st y => (st.1 ++ [y.1.1], st.2.1 ++ (metaEntry t base y).toList, st.2.2)) st =
        (st.1 ++ l.map (·.1), st.2.1 ++ (l.zipIdx k).filterMap (metaEntry t base), st.2.2)
  | [], _, st => by simp
  | y :: l, k, st => by
    rw [List.zipIdx_cons, List.foldl_cons, foldl_bodies t base l (k + 1)]
    cases h : metaEntry t base (y, k) <;> simp [h]

theorem decodeBodies_ok_table (a : Acc) (t : HintTable) (outs : List (Code × List (Nat × Hints Nat)))
    (hr : ∀ f ∈ t.hints.map (·.1) ++ t.priorities.map (·.1),
      a.m.numFuncImports ≤ f ∧ f < a.m.numFuncImports + a.bodies.length)
    (h : List.Forall₂ (BodyOKT t a.m.numFuncImports) a.bodies.zipIdx outs) :
    decodeBodies a t = .ok (outs.map (·.1), outs.zipIdx.filterMap (metaEntry t a.m.numFuncImports), []) := by
  unfold decodeBodies
  simp only
  rw [forIn_yield _ _ (fun _ _ => PUnit.unit) (fun x hx st => by
    have := hr x.1 (by simpa using List.mem_map_of_mem (f := (·.1)) hx)
    simp [this]; rfl)]
  simp only [ok_bind]
  rw [forIn_rel (fun x y => BodyOKT t a.m.numFuncImports x y.1 ∧ x.2 = y.2) _
    (fun st y => (st.1 ++ [y.1.1], st.2.1 ++ (metaEntry t a.m.numFuncImports y).toList, st.2.2))
    ?_ _ _ _ (forall2_zipIdx a.bodies 0 outs h), foldl_bodies]
  · simp
  · rintro ⟨⟨off, body⟩, k⟩ ⟨⟨c, hs⟩, k'⟩ st ⟨⟨u, hl, b', he, hd⟩, hk⟩
    simp only at hk hl he hd
    subst hk
    simp only [hl, ok_bind, ↓reduceIte]
    simp only [tableHints] at he
    rw [he]
    simp only [pure_bind, hd, metaEntry, tablePriority]
    by_cases hc : (hs.isEmpty && (Option.map (fun x => x.2)
        (List.find? (fun x => x.1 == a.m.numFuncImports + k) t.priorities)).isNone) = true
    · simp only [hc, ↓reduceIte, Option.toList_none, List.append_nil]; rfl
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.toList_some]; rfl

/-- **A hinted body through the writer.** The writer's code body for a body with hints
attached by ordinal: its locals read back, its hint table (offsets from the start of the
body) is strictly increasing, and its expression reads back, at the end of the locals,
with any table that agrees with that hint table offset by offset. -/
theorem rb_codeBody_hints (c : Code) (hn : c.locals.length ≤ maxLocals)
    (hl : ∀ v ∈ c.locals, Fits.valType v) (hb : Fits.instrs c.body) {hs : List (Nat × Hints Nat)}
    {b' : List BInstr} (ha : attachHints hs c.body = .ok b') :
    ∃ (o : Out) (u : Nat), (∀ s, (Binary.codeBody { c with body := b' }).run s = .ok (o, s)) ∧
      (∀ off, decodeBodies.runLocals off ⟨o.bytes⟩ = .ok ((c.locals, true), u)) ∧
      OffSorted o.hints.toList ∧ (∀ x ∈ o.hints.toList, x.1 < o.bytes.size) ∧
      ∀ H : Array (Nat × Hints Nat), (∀ off, hintsAt off H.toList = hintsAt off o.hints.toList) →
        exprOf ((⟨o.bytes⟩ : ByteArray).extract u o.bytes.size) H u = .ok b' := by
  obtain ⟨bl, el, rl⟩ := rb_locals c.locals hn hl
  have hf' := hfits_attachHints hb ha
  obtain ⟨be, E, eb, hE, hS, -⟩ := rbh_expr b' hf'
  have e := (emitsH_seq (emitsH_of_emits el) eb) {}
  refine ⟨{ bytes := (bl ++ be).toArray, hints := (shiftH bl.length E).toArray }, bl.length,
    fun s => ?_, fun off => ?_, ?_, ?_, fun H hH => ?_⟩
  · simp only [Binary.codeBody, Binary.sub, Binary.run]
    simp only [StateT.run] at e ⊢
    rw [e]
    simp [Except.map, pure, StateT.pure, Except.pure]
  · have := rl { bytes := ⟨(bl ++ be).toArray⟩ } be (by simp) (by simp [Cursor.rest])
    simp only [StateT.run] at this
    simp [decodeBodies.runLocals, StateT.run, this]
  · simpa using offSorted_shiftH bl.length hS
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_shiftH hx
    have := hE y hy; simp; omega
  · have hx : (⟨(bl ++ be).toArray⟩ : ByteArray).extract bl.length (bl ++ be).toArray.size =
        ⟨be.toArray⟩ := by
      apply ByteArray.ext
      simp only [ByteArray.data_extract]
      apply Array.ext'
      simp [List.extract_eq_take_drop]
    simp only
    rw [hx]
    have h' := eb {}
    simp only [List.size_toArray, List.length_nil, shiftH_zero, Array.empty_append] at h'
    exact exprOf_expr_hints_agree b' hf' h' bl.length (fun off => by simpa using hH off)

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode
