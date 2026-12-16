module

public import Silmaril.Wasm.Execution.ForthEngine.Room.Defs
public import Silmaril.Wasm.Execution.Core.Step
import Silmaril.Wasm.Execution.Core.Properties
import Silmaril.Wasm.Execution.Core.Soundness.TableMemoryTyping

/-! Core reductions for the page-count test and its growth branch. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Room.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H}
  {f : Frame} {ma : Nat} {mi : MemInst} {need : Expr} {i : Cell}

theorem required_le (hi : i < maxSlots) : required i ≤ 65536 := by
  change i.toNat < 268435455 at hi
  unfold required
  omega

theorem grant_total (P : Profile) (ma : Nat) (mi : MemInst) (i : Cell) :
    ∃ out, Grant P ma mi i out := by
  by_cases h : required i ≤ mi.pages
  · exact ⟨_, .enough h⟩
  have short := Nat.lt_of_not_ge h
  by_cases hp : P.growMayFail .memory ma mi.pages (required i - mi.pages)
  · exact ⟨_, .fail short (.inl hp)⟩
  cases hg : mi.grow? (required i - mi.pages) with
  | none => exact ⟨_, .fail short (.inr hg)⟩
  | some mi' => exact ⟨_, .grow short hg (Core.Profile.growMaySucceed_of_not_fail hp)⟩

private theorem restore (hm : s.mem? f ⟨0⟩ = some (ma, mi)) : s.setMem ma mi = s := by
  obtain ⟨h, eq⟩ := List.getElem?_eq_some_iff.mp (Store.mem?_spec hm).2
  simp [Store.setMem, ← eq]

private theorem required_i32 (hi : i < maxSlots) :
    ((i + 1) >>> 12) + 1 = BitVec.ofNat 32 (required i) := by
  change i.toNat < 268435455 at hi
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, required, show (1 : Cell).toNat = 1 from rfl]
  omega

private theorem pages_i32 {n : Nat} (h : n ≤ 65536) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem delta_i32 (hi : i < maxSlots) (h : mi.pages < required i) :
    (BitVec.ofNat 32 (required i) - BitVec.ofNat 32 mi.pages).toNat = required i - mi.pages := by
  have req := pages_i32 (required_le hi)
  have old := pages_i32 ((Nat.le_of_lt h).trans (required_le hi))
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, old, req]; omega), req, old]

private theorem pre {e rest : Expr} {x : Cell} {dest : Config H}
    (h : EvalExpr P host s f e s f [.i32 x])
    (k : Steps P host ⟨s, f, constI32 x :: expression rest⟩ dest) :
    Steps P host ⟨s, f, expression (e ++ rest)⟩ dest := by
  apply Relation.ReflTransGen.trans _ k
  simpa [expression, vals, constI32, Val.i32, Val.toAdmin]
    using Steps.ctxtInstrs (vs := []) (rest := expression rest) h

private theorem bin {x y z : Cell} {op : IntBinOp} {rest : List Admin} {dest : Config H}
    (hop : intBinOp .i32 op x y = .ok z)
    (k : Steps P host ⟨s, f, constI32 z :: rest⟩ dest) :
    Steps P host ⟨s, f, constI32 x :: constI32 y :: .plain (.intBinOp .i32 op) :: rest⟩ dest :=
  (Steps.ctxtInstrs (vs := []) (rest := rest) (Step.numeric (.intBinOp hop)).steps).trans k

theorem required_eval (hn : EvalExpr P host s f need s f [.i32 i]) (hi : i < maxSlots) :
    EvalExpr P host s f (requiredCode need) s f [.i32 (BitVec.ofNat 32 (required i))] := by
  rw [← required_i32 hi]
  apply pre hn
  exact bin (z := i + 1) rfl (bin (z := (i + 1) >>> 12) rfl (bin rfl .refl))

private theorem size {x : Cell} {rest : List Admin} {dest : Config H}
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (ha : mi.type.address = .i32)
    (k : Steps P host ⟨s, f, constI32 x :: constI32 (BitVec.ofNat 32 mi.pages) :: rest⟩ dest) :
    Steps P host ⟨s, f, constI32 x :: .plain (.memorySize ⟨0⟩) :: rest⟩ dest := by
  have step := Step.memory (P := P) (host := host) (.size hm)
  rw [ha] at step
  exact (Steps.ctxtInstrs (vs := [.i32 x]) (rest := rest) step.steps).trans k

private theorem rel {x y : Cell} {op : IntRelOp} {rest : List Admin} {dest : Config H}
    (k : Steps P host ⟨s, f, constI32 (intRelOp .i32 op x y) :: rest⟩ dest) :
    Steps P host ⟨s, f, constI32 x :: constI32 y :: .plain (.intRelOp .i32 op) :: rest⟩ dest :=
  (Steps.ctxtInstrs (vs := []) (rest := rest) (Step.numeric .intRelOp).steps).trans k

private theorem block {body : Expr} {v : Cell}
    (h : EvalExpr P host s f body t f [.i32 v]) :
    EvalExpr P host s f [.block (.value (.num (.int .i32))) body] t f [.i32 v] := by
  apply Relation.ReflTransGen.head _ ((Steps.label (n := 1) (cont := []) h).tail Step.labelVals)
  exact .block (vs := []) (t₁ := []) (t₂ := [.num (.int .i32)]) rfl rfl

private theorem choose {v : Cell}
    (hn : EvalExpr P host s f need s f [.i32 i])
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hi : i < maxSlots)
    (ha : mi.type.address = .i32) (hb : mi.pages ≤ 65536)
    (k : EvalExpr P host s f
      (if required i ≤ mi.pages then [.intConst .i32 0] else growCode need) t f [.i32 v]) :
    EvalExpr P host s f (emit need) t f [.i32 v] := by
  apply pre (required_eval hn hi)
  apply size hm ha
  apply rel
  have cmp : intRelOp .i32 (.le .unsigned) (BitVec.ofNat 32 (required i))
      (BitVec.ofNat 32 mi.pages) = bool32 (decide (required i ≤ mi.pages)) := by
    change bool32 (decide ((BitVec.ofNat 32 (required i)).toNat ≤ (BitVec.ofNat 32 mi.pages).toNat)) = _
    rw [pages_i32 (required_le hi), pages_i32 hb]
  rw [cmp]
  by_cases enough : required i ≤ mi.pages
  · rw [ite_eq_left enough] at k
    exact .head (Step.ifTrue (by simp [bool32, enough])) (block k)
  · rw [ite_eq_right enough] at k
    rw [show bool32 (decide (required i ≤ mi.pages)) = 0 by simp [bool32, enough]]
    exact .head Step.ifFalse (block k)

private theorem grow {res : Cell}
    (hn : EvalExpr P host s f need s f [.i32 i])
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hi : i < maxSlots) (ha : mi.type.address = .i32)
    (hg : MemoryStep P
      ⟨s, f, [constI32 (BitVec.ofNat 32 (required i) - BitVec.ofNat 32 mi.pages),
        .plain (.memoryGrow ⟨0⟩)]⟩ ⟨t, f, [constI32 res]⟩) :
    EvalExpr P host s f (growCode need) t f [.i32 (intRelOp .i32 .eq res (-1))] := by
  apply pre (required_eval hn hi)
  apply size hm ha
  apply bin (z := BitVec.ofNat 32 (required i) - BitVec.ofNat 32 mi.pages) rfl
  exact (Steps.ctxtInstrs (vs := []) (rest := [constI32 (-1), .plain (.intRelOp .i32 .eq)])
    (Step.memory hg).steps).trans (Step.numeric .intRelOp).steps

private theorem granted_flag {n : Nat} (h : n ≤ 65536) :
    intRelOp .i32 .eq (BitVec.ofNat 32 n) (-1) = 0 := by
  change bool32 (BitVec.ofNat 32 n == (-1 : Cell)) = 0
  have ne : BitVec.ofNat 32 n ≠ (-1 : Cell) := by
    intro eq
    have hn := pages_i32 h
    rw [eq] at hn
    change 4294967295 = n at hn
    omega
  simp only [bool32, beq_iff_eq, ne, ↓reduceIte]

theorem emit_eval {out : Option MemInst} (hn : EvalExpr P host s f need s f [.i32 i])
    (hm : s.mem? f ⟨0⟩ = some (ma, mi)) (hi : i < maxSlots)
    (ha : mi.type.address = .i32) (hb : mi.pages ≤ 65536) (g : Grant P ma mi i out) :
    EvalExpr P host s f (emit need) (postStore s ma out) f [.i32 (flag out)] := by
  apply choose hn hm hi ha hb
  cases g with
  | enough h =>
    rw [ite_eq_left h, postStore, restore hm]
    exact .refl
  | grow h hg hp =>
    rw [ite_eq_right (Nat.not_le_of_lt h), postStore, flag, ← granted_flag hb]
    rw [← delta_i32 hi h] at hg hp
    exact grow hn hm hi ha (.growSucceed (a := .i32) hm hg hp)
  | fail h hp =>
    rw [ite_eq_right (Nat.not_le_of_lt h), postStore, flag]
    rw [← delta_i32 hi h] at hp
    exact grow hn hm hi ha (res := -1) (.growFail (a := .i32) hm hp)

theorem grant_pages {mi' : MemInst} (g : Grant P ma mi i (some mi')) :
    mi'.pages = max mi.pages (required i) := by
  cases g with
  | enough h => exact (Nat.max_eq_left h).symm
  | grow h hg _ =>
    rw [Nat.max_eq_right (Nat.le_of_lt h)]
    simp only [MemInst.grow?] at hg
    split at hg
    · cases hg
      simp only [MemInst.pages, ByteArray.size_append]
      have bytes (n : Nat) : (ByteArray.mk (Array.replicate n (0 : UInt8))).size = n := by
        simp [ByteArray.size]
      rw [bytes]
      unfold MemInst.pages at h
      unfold Memory.pageSize at h ⊢
      omega
    · contradiction

theorem grant_unique {o : GrowKind → Nat → Nat → Nat → Bool} {a b : Option MemInst}
    (g : Grant (.deterministic o) ma mi i a) (h : Grant (.deterministic o) ma mi i b) :
    a = b := by
  cases g <;> cases h <;> grind [Profile.growMaySucceed, Profile.growMayFail, Profile.deterministic]

private theorem grow_none_iff (ha : mi.type.address = .i32) (hi : i < maxSlots)
    (h : mi.pages < required i) :
    mi.grow? (required i - mi.pages) = none ↔
      ∃ m, mi.type.limits.max = some m ∧ m.val < required i := by
  have req : mi.bytes.size / Memory.pageSize + (required i - mi.pages) = required i := by
    change mi.pages + (required i - mi.pages) = required i
    omega
  have lim : required i ≤ 2 ^ (mi.type.address.width - 16) := by
    rw [ha]
    exact required_le hi
  simp [MemInst.grow?, req, lim]

theorem grant_none_iff (ha : mi.type.address = .i32) (hi : i < maxSlots) :
    Grant P ma mi i none ↔ mi.pages < required i ∧
      (P.growMayFail .memory ma mi.pages (required i - mi.pages) ∨
        ∃ m, mi.type.limits.max = some m ∧ m.val < required i) := by
  constructor
  · intro g
    cases g with
    | fail h hp =>
      rw [grow_none_iff ha hi h] at hp
      exact ⟨h, hp⟩
  · rintro ⟨h, hp⟩
    rw [← grow_none_iff ha hi h] at hp
    exact .fail h hp

end Silmaril.Wasm.Execution.ForthEngine.Room.Proofs
