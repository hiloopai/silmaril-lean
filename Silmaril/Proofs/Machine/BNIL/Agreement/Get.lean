module

public import Silmaril.Machine.BNIL.Agreement.GetDefs
import Silmaril.Proofs.Machine.BNIL.Source

/-! Short decoder agreement. Synchronize at the loads and the result store,
with concrete scalar segments in between. The byte lemmas reduce the 256
possible operands in the kernel. The two-byte proof treats the payloads
independently before the final bitwise OR. -/

namespace Silmaril.Machine.BNIL.Agreement.Proofs.Get

open Silmaril.Proofs.Machine.BNIL.Simulation

private theorem mask64 (x : UInt64) : mask 64 x = x := UInt64.and_neg_one

private theorem byte (s : State) (src : UInt64) (a : UInt8) (h : s.memory[src]? = some a) :
    loadBytes s.memory src 1 .little = .ok a.toUInt64 := by
  simp [loadBytes, byteShift, h]
  rfl

private def loaded (f : Frame) (slot : Nat) (x : UInt64) : Frame :=
  {f with index := f.index + 1, vars := f.vars.set! slot (some x)}

private theorem load (p : Program) (l : MemoryLayout) (tag : UInt64) (n : Nat)
    (f : Frame) (s : State) (slot : Nat) (addr : UInt64) (a : UInt8)
    (h : sourceStep p l tag f [] s = (do
      checkAccess l addr 1
      let x ← loadBytes s.memory addr 1 .little
      return .next (loaded f slot x) [] {s with trace := s.trace.push ⟨tag, .load, addr, 1, x⟩}))
    (read : loadBytes s.memory addr 1 .little = .ok a.toUInt64) :
    sourceRun p l tag (n + 1) f [] s = (do
      checkAccess l addr 1
      sourceRun p l tag n (loaded f slot a.toUInt64) [] (readEvent tag addr a s)) := by
  rw [sourceRun, h, read, bind_assoc]
  rfl

private def jump (f : Frame) (pc : Nat) : Frame :=
  {f with pc, prev := some f.pc, index := 0}

private inductive Tier where
  | ll | ml | hl

private def fn (f : Function) : Tier → Function
  | .ll => getLL f
  | .ml => getML f
  | .hl => getHL f

private def start (f : Function) (src dst sp : UInt64) : Frame :=
  ⟨f, 0, none, 0, ((Array.replicate f.locals none).set! 0 (some src)
    |>.set! 1 (some dst) |>.set! 2 (some sp))⟩

private def firstSlot : Tier → Nat
  | .ll => 3
  | _ => 4

private def firstLen : Tier → Nat
  | .hl => 1
  | _ => 2

private def secondPC : Tier → Nat
  | .hl => 4
  | _ => 5

private def sx (a : UInt8) := signExtend 8 (mask 8 a.toUInt64)

private def cond8 (x : UInt64) := evalBinary .sge 8 (mask 8 x) 0 != 0

private def firstTest (a : UInt8) : Tier → Bool
  | .ll => cond8 (mask 64 (mask 64 (mask 64 (sx a))))
  | _ => cond8 (mask 64 (sx a))

private theorem first_test (a : UInt8) (t : Tier) : firstTest a t = decide (a < 128) := by
  have test : ∀ i : Fin 256, cond8 (sx (UInt8.ofFin i)) = decide (UInt8.ofFin i < 128) := by
    decide +kernel
  cases t <;> simp only [firstTest, mask64] <;> exact test a.toFin

private def slots (count : Nat) (head : List (Option UInt64)) : Array (Option UInt64) :=
  ⟨head ++ List.replicate (count - head.length) none⟩

private def branchFrame (f : Function) (t : Tier) (src dst sp : UInt64) (a : UInt8) : Frame :=
  let w := mask 64 (sx a)
  let args := [some src, some dst, some sp]
  let vars := match t with
    | .ll => slots 17 (args ++ [some a.toUInt64, some (mask 64 (mask 64 w)),
        some (mask 64 (mask 64 (mask 64 dst)))])
    | .ml => slots 117 (args ++ [some w, some a.toUInt64, some (mask 64 dst)])
    | .hl => slots 78 (args ++ [some w, some a.toUInt64])
  ⟨fn f t, 0, none, firstLen t + 1, vars⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
private theorem first (p : Program) (l : MemoryLayout) (tag src dst sp : UInt64)
    (s : State) (a : UInt8) (f : Function) (t : Tier) (n : Nat) :
    let after := loaded (start (fn f t) src dst sp) (firstSlot t) a.toUInt64
    sourceRun p l tag (n + firstLen t + 1) after [] s =
      sourceRun p l tag n (jump (branchFrame f t src dst sp a)
        (if decide (a < 128) then 3 else secondPC t)) [] s := by
  dsimp only
  rw [← first_test a t]
  cases t <;> rfl

private def output (dst : UInt64) : Tier → UInt64
  | .ll => mask 64 (mask 64 (mask 64 (mask 64 dst)))
  | .ml => mask 64 (mask 64 dst)
  | .hl => mask 64 dst

private theorem output_eq (dst : UInt64) (t : Tier) : output dst t = dst := by
  cases t <;> simp only [output, mask64]

private def oneValue (a : UInt8) : Tier → UInt64
  | .ll => mask 64 (mask 64 (mask 64 (mask 64 (mask 64 (sx a)))))
  | _ => mask 64 (mask 64 (mask 64 (sx a)))

private theorem one_eq (a : UInt8) (t : Tier) (ha : a < 128) : oneValue a t = a.toUInt64 := by
  have test : ∀ i : Fin 256, UInt8.ofFin i < 128 →
      sx (UInt8.ofFin i) = (UInt8.ofFin i).toUInt64 := by decide +kernel
  cases t <;> simp only [oneValue, mask64] <;> exact test a.toFin ha

private def countFrame (frame : Frame) : Tier → Frame
  | .ll | .ml => jump (loaded frame 6 1) 8
  | .hl => jump (loaded frame 5 1) 43

-- Stop before the next effect, exposing control, locals, stack and state.
private def steps (p : Program) (l : MemoryLayout) (tag : UInt64) :
    Nat → Frame → Stack → State → Except String SourceStep
  | 0, f, stack, s => .ok (.next f stack s)
  | k + 1, f, stack, s => do
    match ← sourceStep p l tag f stack s with
    | .next g rest t => steps p l tag k g rest t
    | .done w t => return .done w t

private theorem skip (p : Program) (l : MemoryLayout) (tag : UInt64)
    (n k : Nat) (f g : Frame) (stack : Stack) (s t : State)
    (h : steps p l tag k f stack s = .ok (.next g [] t)) :
    sourceRun p l tag (n + k) f stack s = sourceRun p l tag n g [] t := by
  induction k generalizing stack f s with
  | zero =>
    simp only [steps, Except.ok.injEq, SourceStep.next.injEq] at h
    rw [h.1, h.2.1, h.2.2]
    rfl
  | succ k ih =>
    rw [steps] at h
    rw [Nat.add_succ, sourceRun]
    cases he : sourceStep p l tag f stack s with
    | error => rw [he] at h; contradiction
    | ok v =>
      rw [he] at h
      cases v with
      | done => cases h
      | next f' st s' => exact ih _ _ _ h

-- These are the incoming slot pairs at predecessor 3. All reads refer to
-- the original frame, even when some of the selected values are undefined.
private def incoming : Tier → List (Nat × Nat)
  | .ll => []
  | .ml => [(10, 3), (18, 6), (26, 1), (34, 37), (43, 45)]
  | .hl => [(44, 45), (46, 47), (48, 49), (50, 3), (51, 52), (53, 54), (55, 5),
      (56, 57), (58, 59), (60, 61), (62, 63), (64, 65), (66, 67), (68, 69),
      (70, 71), (72, 73), (74, 75), (76, 77)]

private abbrev Vars := Array (Option UInt64)

private def copies (vs : Vars) (pairs : List (Nat × Nat)) : Vars :=
  pairs.foldl (fun xs pair => xs.set! pair.1 vs[pair.2]!) vs

private def joinFrame (f : Function) (t : Tier) (vs : Vars) : Frame :=
  ⟨fn f t, (match t with | .hl => 43 | _ => 8), some 3, 0, vs⟩

private def joinBlock : Tier → Block
  | .ll => getLLJoin
  | .ml => getMLJoin
  | .hl => getHLJoin

private theorem join_eq (f : Function) (t : Tier) (vs : Vars) :
    phiValues (joinFrame f t vs) (joinBlock t) = .ok (copies vs (incoming t)) := by
  cases t <;> simp only [phiValues, joinFrame, joinBlock, getLLJoin, getMLJoin, getHLJoin,
    List.forIn_cons, List.forIn_nil, List.find?_cons, BEq.beq, pure_bind,
    copies, incoming, List.foldl_cons, List.foldl_nil] <;> rfl

private def joined (f : Function) (t : Tier) (vs : Vars) : Frame :=
  {joinFrame f t vs with vars := copies vs (incoming t)}

private theorem at_join (p : Program) (l : MemoryLayout) (tag : UInt64) (s : State)
    (f : Function) (t : Tier) (vs : Vars) :
    sourceStep p l tag (joinFrame f t vs) [] s =
      stepStmt p l tag (joined f t vs) [] s (joinBlock t).body[0]! := by
  have found : (joinFrame f t vs).func.blocks.find? (·.label == (joinFrame f t vs).pc) =
      some (joinBlock t) := by cases t <;> rfl
  rw [sourceStep, found]
  simp only [show ((joinFrame f t vs).index == 0) = true from rfl, ↓reduceIte, join_eq,
    bind, Except.bind, pure, Except.pure]
  cases t <;> rfl

private def joinSlots (f : Function) (t : Tier) (src dst sp : UInt64) (a : UInt8) :=
  (countFrame (jump (branchFrame f t src dst sp a) 3) t).vars

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
private theorem one (p : Program) (l : MemoryLayout) (tag src dst sp : UInt64)
    (s : State) (a : UInt8) (f : Function) (t : Tier) (n : Nat) (ha : a < 128) :
    sourceRun p l tag (n + 5) (jump (branchFrame f t src dst sp a) 3) [] s = (do
      checkAccess l dst 8
      return (1, writeResult tag dst a.toUInt64 s)) := by
  let frame := jump (branchFrame f t src dst sp a) 3
  let vs := joinSlots f t src dst sp a
  let after := {(joined f t vs) with index := 1}
  have prefixEq : sourceRun p l tag (n + 5) frame [] s =
      sourceRun p l tag (n + 3) (joinFrame f t vs) [] s := by
    apply skip p l tag (n + 3) 2
    cases t <;> rfl
  have step : sourceStep p l tag (joinFrame f t vs) [] s = (do
      checkAccess l (output dst t) 8
      return .next after [] (writeResult tag (output dst t) (oneValue a t) s)) := by
    rw [at_join]
    cases t <;> simp only [joinBlock, getLLJoin, getMLJoin, getHLJoin, List.getElem!_cons_zero,
      stepStmt, eval, joined, copies, incoming, List.foldl_cons, List.foldl_nil,
      Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.size_setIfInBounds,
      after, Nat.reduceEqDiff, ↓reduceIte] <;> rfl
  rw [prefixEq, sourceRun, step, output_eq, one_eq _ _ ha, bind_assoc]
  congr 1
  funext u
  change sourceRun p l tag (n + 2) after [] _ = _
  have found : (joinFrame f t vs).func.blocks.find? (·.label == (joinFrame f t vs).pc) =
      some (joinBlock t) := by cases t <;> rfl
  simp only [sourceRun, sourceStep, after, joined, found, bind, Except.bind, pure, Except.pure,
    show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  cases t <;> simp only [joinBlock, getLLJoin, getMLJoin, getHLJoin, List.getElem?_cons_succ,
    List.getElem?_cons_zero, List.getElem?_nil, stepTerm, stepStmt, eval, copies, incoming,
    List.foldl_cons, List.foldl_nil, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    Array.size_setIfInBounds, Nat.reduceEqDiff, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  · rfl
  · have size : vs.size = 117 := by rfl
    have val : vs[6]! = some 1 := by rfl
    simp only [size, val, show 18 < 117 by decide, show ((2 : Nat) == 0) = false from rfl,
      ↓reduceIte, found, getMLJoin, joinBlock, List.getElem?_cons_succ, List.getElem?_nil,
      eval, Array.getElem?_setIfInBounds, Array.size_setIfInBounds, pure, Except.pure]
    rfl
  · rfl

private def secondSlot : Tier → Nat
  | .ml => 8
  | _ => 7

private def shortPC : Tier → Nat
  | .ll => 11
  | .ml => 16
  | .hl => 7

private def longPC : Tier → Nat
  | .ll => 18
  | .ml => 22
  | .hl => 9

private def backing (x : UInt64) := mask 64 (mask 32 x)

private def secondWord (b : UInt8) : Tier → UInt64
  | .ll => backing (mask 32 (sx b))
  | _ => mask 32 (sx b)

private def firstWord (a : UInt8) : Tier → UInt64
  | .ll => backing (mask 32 (mask 8 (mask 64 (mask 64 (mask 64 (sx a))))))
  | _ => mask 32 (mask 8 (mask 64 (sx a)))

-- The live bytes after sign extension and the saved destination occupy
-- different slots in each lift. Unassigned slots remain undefined.
private def pairFrame (f : Function) (t : Tier) (src dst sp : UInt64) (a b : UInt8) : Frame :=
  let w := mask 64 (sx a)
  let args := [some src, some dst, some sp]
  let lo := some (secondWord b t)
  let hi := some (firstWord a t)
  let vs := match t with
    | .ll => slots 17 (args ++ [some a.toUInt64, hi,
        some (mask 64 (mask 64 (mask 64 dst))), lo, some b.toUInt64])
    | .ml => slots 117 (args ++ [some w, some a.toUInt64, some (mask 64 dst), none,
        lo, some b.toUInt64, hi])
    | .hl => slots 78 (args ++ [some w, some a.toUInt64, none, lo, some b.toUInt64, hi])
  ⟨fn f t, secondPC t, some 0, 3, vs⟩

private theorem narrow (x : UInt64) : mask 32 (mask 32 x) = mask 32 x := by
  simp [mask, UInt64.and_assoc, UInt64.and_self]

private theorem second_test (b : UInt8) (t : Tier) (hb : b < 128) :
    cond8 (secondWord b t) = true := by
  have test : ∀ i : Fin 256, UInt8.ofFin i < 128 →
      cond8 (mask 32 (sx (UInt8.ofFin i))) = true := by decide +kernel
  cases t <;> simp only [secondWord, backing, mask64, narrow] <;> exact test b.toFin hb

private def secondFrame (f : Function) (t : Tier) (src dst sp : UInt64) (a : UInt8) :=
  jump (branchFrame f t src dst sp a) (secondPC t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
private theorem second (p : Program) (l : MemoryLayout) (tag src dst sp : UInt64)
    (s : State) (a b : UInt8) (f : Function) (t : Tier) (n : Nat) (hb : b < 128) :
    let frame := secondFrame f t src dst sp a
    sourceRun p l tag (n + 3) (loaded frame (secondSlot t) b.toUInt64) [] s =
      sourceRun p l tag n (jump (pairFrame f t src dst sp a b) (shortPC t)) [] s := by
  have pc : (if cond8 (secondWord b t) then shortPC t else longPC t) = shortPC t := by
    simp [second_test b t hb]
  rw [← pc]
  apply skip p l tag n 3
  cases t <;> rfl

private def upper (a : UInt8) (t : Tier) : UInt64 :=
  let shift := mask 32 (mask 32 (firstWord a t) <<< 7)
  match t with
  | .ll => mask 32 (backing (mask 32 (backing shift) &&& 16256))
  | .ml => mask 32 (mask 32 shift &&& 16256)
  | .hl => mask 64 shift &&& 16256

private def lower (b : UInt8) (t : Tier) : UInt64 :=
  match t with
  | .hl => mask 64 (mask 32 (secondWord b t))
  | _ => mask 32 (secondWord b t)

private def pairValue (a b : UInt8) (t : Tier) : UInt64 :=
  let word := upper a t ||| lower b t
  match t with
  | .ll => mask 64 (mask 64 (backing word))
  | .ml => mask 64 (mask 64 (mask 64 word))
  | .hl => mask 64 word

private theorem pair_eq (a b : UInt8) (t : Tier) (hb : b < 128) :
    pairValue a b t = combine a b := by
  have hi : ∀ i : Fin 256, ∀ u : Fin 3,
      let t := if u.val = 0 then Tier.ll else if u.val = 1 then .ml else .hl
      upper (UInt8.ofFin i) t = ((UInt8.ofFin i).toUInt64 <<< 7) &&& 16256 := by decide +kernel
  have lo : ∀ i : Fin 256, UInt8.ofFin i < 128 → mask 32 (sx (UInt8.ofFin i)) =
      (UInt8.ofFin i).toUInt64 := by decide +kernel
  have hi' : upper a t = (a.toUInt64 <<< 7) &&& 16256 := by
    cases t
    · exact hi a.toFin 0
    · exact hi a.toFin 1
    · exact hi a.toFin 2
  have lo' : lower b t = b.toUInt64 := by
    cases t <;> simp only [lower, secondWord, backing, mask64, narrow]
    all_goals exact lo b.toFin hb
  have small : mask 32 (combine a b) = combine a b := by
    have lowMask : mask 32 b.toUInt64 = b.toUInt64 := by
      have all : ∀ i : Fin 256, mask 32 (UInt8.ofFin i).toUInt64 = (UInt8.ofFin i).toUInt64 := by
        decide +kernel
      exact all b.toFin
    have dist (x y : UInt64) : mask 32 (x ||| y) = mask 32 x ||| mask 32 y :=
      UInt64.toBitVec_inj.mp (by simp only [mask, UInt64.toBitVec_and, UInt64.toBitVec_or,
        BitVec.and_or_distrib_right])
    rw [combine, dist, lowMask]
    simp only [mask, UInt64.and_assoc]
    rfl
  unfold pairValue
  rw [hi', lo']
  cases t <;> simp only [backing, mask64] <;> first | rfl | exact small

private def prep : Tier → Nat
  | .ll => 4
  | .ml => 3
  | .hl => 0

private def ready (g : Frame) (t : Tier) (a b : UInt8) : Frame :=
  let shift := mask 32 (mask 32 (firstWord a t) <<< 7)
  let word := upper a t ||| lower b t
  match t with
  | .ll =>
    let tmp := loaded g 4 (backing shift)
    let tmp := loaded tmp 4 (backing (mask 32 (backing shift) &&& 16256))
    loaded (loaded tmp 4 (backing word)) 6 2
  | .ml =>
    let tmp := loaded g 50 shift
    let tmp := loaded tmp 51 (mask 32 shift &&& 16256)
    loaded tmp 52 (mask 64 word)
  | .hl => g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
private theorem pair (p : Program) (l : MemoryLayout) (tag src dst sp : UInt64)
    (s : State) (a b : UInt8) (f : Function) (t : Tier) (n : Nat) (hb : b < 128) :
    let g := jump (pairFrame f t src dst sp a b) (shortPC t)
    sourceRun p l tag (n + 7) g [] s = (do
      checkAccess l dst 8
      return (2, writeResult tag dst (combine a b) s)) := by
  intro g
  let k := n + (6 - prep t)
  have enough : n + 7 = k + 1 + prep t := by unfold k; cases t <;> rfl
  have segment : steps p l tag (prep t) g [] s = .ok (.next (ready g t a b) [] s) := by
    cases t <;> rfl
  have step : sourceStep p l tag (ready g t a b) [] s = (do
      checkAccess l (output dst t) 8
      return .next {(ready g t a b) with index := prep t + 1} []
        (writeResult tag (output dst t) (pairValue a b t) s)) := by
    cases t <;> rfl
  rw [enough, skip _ _ _ _ _ _ _ _ _ _ segment, sourceRun, step, output_eq, pair_eq _ _ _ hb,
    bind_assoc]
  cases t <;> rfl

private theorem two (p : Program) (l : MemoryLayout) (tag src dst sp : UInt64)
    (s : State) (a b : UInt8) (f : Function) (t : Tier) (n : Nat)
    (read : s.memory[src + 1]? = some b) (hb : b < 128) :
    sourceRun p l tag (n + 11) (secondFrame f t src dst sp a) [] s = (do
      checkAccess l (src + 1) 1
      checkAccess l dst 8
      return (2, writeResult tag dst (combine a b) (readEvent tag (src + 1) b s))) := by
  have word : loadBytes s.memory (mask 64 (mask 64 src + 1)) 1 .little = .ok b.toUInt64 := by
    rw [mask64, mask64]
    exact byte _ _ _ read
  rw [load p l tag (n + 10) _ _ (secondSlot t) _ b (by cases t <;> rfl) word, mask64, mask64]
  congr 1
  funext _
  rw [second p l tag src dst sp _ a b f t (n + 7) hb]
  exact pair p l tag src dst sp _ a b f t n hb

private theorem short (p : Program) (l : MemoryLayout) (tag src dst sp : UInt64)
    (s : State) (a b : UInt8) (f : Function) (t : Tier) (n : Nat)
    (hp : p.functions[2]? = some (fn f t)) (input : ShortInput s src a b) :
    run p l tag 2 [src, dst, sp] s (n + 15) = getShort l tag src dst a b s := by
  by_cases valid : l.valid = true
  · rw [run_eq _ _ _ _ _ _ _ valid]
    simp only [getShort, valid, ↓reduceIte]
    let k := n + (2 - firstLen t)
    have init : (entry p 2 [src, dst, sp]) = .ok (start (fn f t) src dst sp) := by
      rw [entry, hp]
      cases t <;> rfl
    have budget : n + 15 = k + 11 + firstLen t + 1 + 1 := by unfold k; cases t <;> rfl
    have word : loadBytes s.memory (mask 64 src) 1 .little = .ok a.toUInt64 := by
      rw [mask64]
      exact byte _ _ _ input.1
    rw [budget, init]
    change sourceRun p l tag _ (start (fn f t) src dst sp) [] s = _
    rw [load p l tag _ _ _ (firstSlot t) _ a (by cases t <;> rfl) word, mask64]
    congr 1
    funext _
    rw [first p l tag src dst sp _ a f t (k + 11)]
    by_cases ha : a < 128
    · simp only [ha, decide_true, ↓reduceIte]
      exact one p l tag src dst sp _ a f t (k + 6) ha
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact two p l tag src dst sp _ a b f t k (input.2 ha).1 (input.2 ha).2
  · simp only [run, getShort, valid]
    rfl

public theorem get_eq (p : Program) (l : MemoryLayout) (tag src dst sp : UInt64)
    (s : State) (a b : UInt8) (fuel : Nat) (hf : 15 ≤ fuel)
    (hp : Decoder p getLL ∨ Decoder p getML ∨ Decoder p getHL) (input : ShortInput s src a b) :
    run p l tag 2 [src, dst, sp] s fuel = getShort l tag src dst a b s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rcases hp with hp | hp | hp
  · exact short p l tag src dst sp s a b p.functions[2]! .ll n hp input
  · exact short p l tag src dst sp s a b p.functions[2]! .ml n hp input
  · exact short p l tag src dst sp s a b p.functions[2]! .hl n hp input

end Silmaril.Machine.BNIL.Agreement.Proofs.Get
