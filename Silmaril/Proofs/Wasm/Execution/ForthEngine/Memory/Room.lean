module

public import Silmaril.Wasm.Execution.ForthEngine.Memory.Room.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Instructions.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Room.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Structured.Thms

/-! # Cancellation of the space check under arbitrary continuations -/

namespace Silmaril.Wasm.Execution.ForthEngine.Memory.Proofs

open Core Numerics Room Register
open SingleThreaded.Det (Head)

variable {H : Type} {P : Profile} {host : HostSemantics H} {s : Store H} {f : Frame}
  {ma : Nat} {mi : MemInst} {i : Cell} {need : Expr} {vs : List Val} {rest : List Admin}
  {z : Config H}

private theorem bin {x y w : Cell} {op : IntBinOp} (e : intBinOp .i32 op x y = .ok w)
    (hz : ∀ d, ¬ Step P host z d)
    (hs : Steps P host ⟨s, f, vals vs ++ constI32 x :: constI32 y :: .plain (.intBinOp .i32 op) :: rest⟩ z) :
    Steps P host ⟨s, f, vals vs ++ constI32 w :: rest⟩ z := by
  have h : Head P s f [.i32 x, .i32 y] (.plain (.intBinOp .i32 op)) ⟨s, f, [constI32 w]⟩ :=
    .numeric (.intBinOp e)
  have u := Forced.head (vs := vs) (rest := rest) (host := host) (by intro h; cases h) (by trivial) h
  simp only [vals_append, List.append_assoc, List.singleton_append] at u
  exact (u.reaches hz).mp hs

private theorem rel {x y : Cell} {op : IntRelOp} (hz : ∀ d, ¬ Step P host z d)
    (hs : Steps P host ⟨s, f, vals vs ++ constI32 x :: constI32 y :: .plain (.intRelOp .i32 op) :: rest⟩ z) :
    Steps P host ⟨s, f, vals vs ++ constI32 (intRelOp .i32 op x y) :: rest⟩ z := by
  have h : Head P s f [.i32 x, .i32 y] (.plain (.intRelOp .i32 op))
      ⟨s, f, [constI32 (intRelOp .i32 op x y)]⟩ := .numeric .intRelOp
  have u := Forced.head (vs := vs) (rest := rest) (host := host) (by intro h; cases h) (by trivial) h
  simp only [vals_append, List.append_assoc, List.singleton_append] at u
  exact (u.reaches hz).mp hs

private theorem count {i : Cell} (hi : i < maxSlots) :
    ((i + 1) >>> 12) + 1 = BitVec.ofNat 32 (required i) := by
  change i.toNat < 268435455 at hi
  apply BitVec.eq_of_toNat_eq
  simp only [required, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show (1 : Cell).toNat = 1 from rfl]
  omega

private theorem pages {k : Nat} (h : k ≤ 65536) : (BitVec.ofNat 32 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem sizePair (hn : NeedInv P host s f need i) (hm : s.mem? f ⟨0⟩ = some (ma, mi))
    (hi : i < maxSlots) (ha : mi.type.address = .i32) (hz : ∀ d, ¬ Step P host z d)
    (hs : Steps P host ⟨s, f, vals vs ++ expression (requiredCode need) ++ .plain (.memorySize ⟨0⟩) :: rest⟩ z) :
    Steps P host ⟨s, f, vals vs ++ constI32 (BitVec.ofNat 32 (required i)) ::
      constI32 (BitVec.ofNat 32 mi.pages) :: rest⟩ z := by
  simp only [requiredCode, expression, List.map_append, ← List.append_assoc] at hs
  rw [List.append_assoc] at hs
  have start := hn vs _ z hz hs
  rw [vals_append, List.append_assoc] at start
  have a := bin (op := .add) (x := i) (y := 1) (w := i + 1) rfl hz start
  have b := bin (op := .shr .unsigned) (y := 12) (w := (i + 1) >>> 12) rfl hz a
  have c := bin (op := .add) (y := 1) (w := ((i + 1) >>> 12) + 1) rfl hz b
  rw [count hi] at c
  have forced := size_forced (P := P) (host := host) (vs := vs ++ [.i32 (BitVec.ofNat 32 (required i))])
    (rest := rest) hm ha
  rw [vals_append, List.append_assoc, List.append_assoc] at forced
  exact (forced.reaches hz).mp c

private theorem success {n : Nat} (h : n ≤ 65536) :
    intRelOp .i32 .eq (BitVec.ofNat 32 n) (-1 : Cell) = 0 := by
  have ne : BitVec.ofNat 32 n ≠ (-1 : Cell) := by
    intro eq
    have hx := pages h
    rw [eq] at hx
    change 4294967295 = n at hx
    omega
  change bool32 (BitVec.ofNat 32 n == (-1 : Cell)) = 0
  simp only [bool32, beq_iff_eq, ne, ↓reduceIte]

private theorem growth (hn : NeedInv P host s f need i) (hm : s.mem? f ⟨0⟩ = some (ma, mi))
    (hi : i < maxSlots) (ha : mi.type.address = .i32) (hb : mi.pages ≤ 65536)
    (short : mi.pages < required i) (hz : ∀ d, ¬ Step P host z d)
    (hs : Steps P host ⟨s, f, expression (growCode need)⟩ z) :
    ∃ out, Grant P ma mi i out ∧ z = ⟨postStore s ma out, f, [constI32 (flag out)]⟩ := by
  let d := BitVec.ofNat 32 (required i) - BitVec.ofNat 32 mi.pages
  have hd : d.toNat = required i - mi.pages := by
    have lo := pages hb
    have hi' := pages (required_le hi)
    unfold d
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, lo, hi']; omega), lo, hi']
  simp only [growCode, expression, List.map_append, List.map_cons, List.map_nil] at hs
  have a := sizePair (vs := []) hn hm hi ha hz hs
  have b := bin (op := .sub) (w := d) rfl hz a
  have h := (grow_seq_iff (vs := []) hm d hz).mp b
  rw [hd] at h
  rcases h with ⟨out, hg, hp, run⟩ | ⟨bad, run⟩
  · have done := rel (x := BitVec.ofNat 32 mi.pages) (y := -1) (op := .eq) hz run
    have done := Eq.mp (congrArg (fun v => Steps P host ⟨s.setMem ma out, f, [constI32 v]⟩ z) (success hb)) done
    rcases done.cases_head with rfl | ⟨_, step, _⟩
    · exact ⟨some out, .grow short hg hp, rfl⟩
    · exact (Step.not_vals (vs := [.i32 0]) step).elim
  · have done := rel (x := -1) (y := -1) (op := .eq) hz run
    rcases done.cases_head with rfl | ⟨_, step, _⟩
    · exact ⟨none, .fail short bad, rfl⟩
    · exact (Step.not_vals (vs := [.i32 1]) step).elim

private theorem restore (hm : s.mem? f ⟨0⟩ = some (ma, mi)) : s.setMem ma mi = s := by
  obtain ⟨_, eq⟩ := List.getElem?_eq_some_iff.mp (Store.mem?_spec hm).2
  simp [Store.setMem, ← eq]

private theorem arm (hn : NeedInv P host s f need i) (hm : s.mem? f ⟨0⟩ = some (ma, mi))
    (hi : i < maxSlots) (ha : mi.type.address = .i32) (hb : mi.pages ≤ 65536)
    (hz : ∀ d, ¬ Step P host z d)
    (hs : Steps P host ⟨s, f, expression (if required i ≤ mi.pages
      then [.intConst .i32 0] else growCode need)⟩ z) :
    ∃ out, Grant P ma mi i out ∧ z = ⟨postStore s ma out, f, [constI32 (flag out)]⟩ := by
  split at hs
  · rename_i enough
    rcases hs.cases_head with rfl | ⟨_, step, _⟩
    · exact ⟨some mi, .enough enough, by rw [postStore, restore hm]; rfl⟩
    · exact (Step.not_vals (vs := [.i32 0]) step).elim
  · rename_i short
    exact growth hn hm hi ha hb (Nat.lt_of_not_ge short) hz hs

private theorem selectArm (hi : i < maxSlots) (hb : mi.pages ≤ 65536) :
    (if intRelOp .i32 (.le .unsigned) (BitVec.ofNat 32 (required i)) (BitVec.ofNat 32 mi.pages) = 0
      then growCode need else [.intConst .i32 0]) =
      if required i ≤ mi.pages then [.intConst .i32 0] else growCode need := by
  change (if bool32 (decide ((BitVec.ofNat 32 (required i)).toNat ≤ (BitVec.ofNat 32 mi.pages).toNat)) = 0
    then _ else _) = _
  rw [pages (required_le hi), pages hb]
  by_cases h : required i ≤ mi.pages <;> simp [h, bool32]

public theorem cancel
    (hn : NeedInv P host s f need i) (hm : s.mem? f ⟨0⟩ = some (ma, mi))
    (hi : i < maxSlots) (ha : mi.type.address = .i32) (hb : mi.pages ≤ 65536)
    (hz : ∀ d, ¬ Step P host z d)
    (hs : Steps P host ⟨s, f, vals vs ++ expression (emit need) ++ rest⟩ z) :
    ∃ out, Grant P ma mi i out ∧
      Steps P host ⟨postStore s ma out, f, vals (vs ++ [.i32 (flag out)]) ++ rest⟩ z := by
  simp only [emit, expression, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append] at hs
  rw [← List.append_assoc] at hs
  have pair := sizePair hn hm hi ha hz hs
  have test := rel hz pair
  let k := intRelOp .i32 (.le .unsigned) (BitVec.ofNat 32 (required i)) (BitVec.ofNat 32 mi.pages)
  have choose : (if k = 0 then growCode need else [.intConst .i32 0]) =
      (if required i ≤ mi.pages then [.intConst .i32 0] else growCode need) := selectArm hi hb
  have spec : Inversion.Structured.AtRest P host
      ⟨s, f, expression (if k = 0 then growCode need else [.intConst .i32 0])⟩
      (fun e => ∃ ws, e.code = vals ws) := by
    intro e h done
    rw [choose] at h
    obtain ⟨out, _, rfl⟩ := arm hn hm hi ha hb done h
    exact ⟨[.i32 (flag out)], rfl⟩
  obtain ⟨t, g, ws, body, tail⟩ := Inversion.Structured.if_seq_inv (vs := vs) (rest := rest)
    (bt := .value (.num (.int .i32))) (rs := [.num (.int .i32)]) rfl spec hz (by
      rw [List.append_assoc]
      exact test)
  rw [choose] at body
  obtain ⟨out, granted, e⟩ := arm hn hm hi ha hb (fun _ => Step.not_vals) body
  obtain ⟨rfl, rfl, hw⟩ := Config.mk.inj e
  rw [hw] at tail
  exact ⟨out, granted, by rw [vals_append]; exact tail⟩

public theorem isolated
    (hn : NeedInv P host s f need i) (he : EvalExpr P host s f need s f [.i32 i])
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hi : i < maxSlots)
    (ha : mi.type.address = .i32) (hb : mi.pages ≤ 65536) (hz : ∀ d, ¬ Step P host z d) :
    Steps P host ⟨s, f, expression (emit need)⟩ z ↔
      ∃ out, Grant P ma mi i out ∧ z = ⟨postStore s ma out, f, [constI32 (flag out)]⟩ := by
  constructor
  · intro hs
    obtain ⟨out, g, tail⟩ := cancel (vs := []) (rest := []) hn hm hi ha hb hz (by
      rw [List.append_nil]
      exact hs)
    rcases tail.cases_head with rfl | ⟨_, step, _⟩
    · exact ⟨out, g, rfl⟩
    · exact (Step.not_vals (vs := [.i32 (flag out)]) step).elim
  · rintro ⟨out, g, rfl⟩
    exact emit_eval he hm hi ha hb g

end Silmaril.Wasm.Execution.ForthEngine.Memory.Proofs
