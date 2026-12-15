module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Defs
import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Proofs

open Control V2.X86 Silmaril.X86.MemoryModel.Tso

-- A control graph fixes issue order without introducing a synchronization edge.
-- Only the zero reply enables the last store.
private inductive Gate : Nat → Bool → (c : Cmd x86Config) → Reply x86Config c → Nat → Prop
  | put : Gate 0 false (.write 1 0 ⟨writeAcc, 0, ()⟩ (fun _ => 1) Fin.elim0) (.ok ()) 1
  | test (r : ReadResult 1 0) :
      Gate 1 true (.read 1 0 ⟨readAcc, 0, ()⟩) (.ok r) (if r.bytes 0 = 0 then 2 else 3)
  | putAgain : Gate 2 true (.write 1 0 ⟨writeAcc, 0, ()⟩ (fun _ => 2) Fin.elim0) (.ok ()) 3

private def guarded : Program x86Interface Bool Nat := ⟨fun _ _ _ => False, Gate⟩

private def put : XEvent Bool := .store false 0 [1]
private def old : XEvent Bool := .load true 0 [0]
private def again : XEvent Bool := .store true 0 [2]

private theorem offered : Visible.Runs guarded.schedule 0 [put, old, again] 3 := by
  let r : ReadResult 1 0 := ⟨fun _ => 0, Fin.elim0⟩
  refine ⟨[.effect false put, .effect true old, .effect true again], ?_, rfl⟩
  exact .stepL ⟨_, _, Gate.put, .store _ _ rfl _ _⟩
    (.stepL ⟨_, _, Gate.test r, .load _ _ rfl r⟩
    (.stepL ⟨_, _, Gate.putAgain, .store _ _ rfl _ _⟩ .refl))

-- The first write is still buffered when the WW race is detected.
private theorem buffered : Fault .tso .writesOnly guarded 0 Litmus.zeroMem :=
  ⟨[put, old], again, 3, enqueue Litmus.xinitial false 0 [1], offered,
    .cons ⟨_, _, .refl, .store .., .refl⟩ (.cons ⟨_, _, .refl, .load _ _ _ _ rfl, .refl⟩ (.nil _)),
    by decide, by decide⟩

-- SC reaches phase 0 only initially, cannot reach phase 2, and sees
-- the first write in phase 1.
private def Good (x : Nat × Mem) : Prop := x.1 ≠ 2 ∧ (x.1 = 1 → x.2 0 = some 1)

private theorem sc_gate {x y : Nat × Mem} {zs : List (Tick Bool (XEvent Bool))}
    (h : (guarded.run sc noEnv).MTr x zs y) (ok : Good x) :
    Good y ∧ (y.1 = 0 → x.1 = 0 ∧ zs = []) := by
  induction h with
  | refl => exact ⟨ok, fun eq => ⟨eq, rfl⟩⟩
  | @stepL x z u _ _ hz _ ih =>
    cases z with
    | silent => exact hz.1.elim
    | env => exact hz.2.elim
    | effect t e =>
      have next : Good u ∧ u.1 ≠ 0 := by
        obtain ⟨k, m⟩ := x
        obtain ⟨j, n⟩ := u
        obtain ⟨_, _, issue, _, hm⟩ := hz
        cases issue with
        | put =>
          have eq : n = writeMem m 0 [1] := hm.2.2
          exact ⟨⟨by simp, fun _ => by rw [eq]; rfl⟩, by simp⟩
        | putAgain => exact (ok.1 rfl).elim
        | test r =>
          have read : readMem m 0 1 = some [(r.bytes 0).toBitVec] := hm.2.2
          have one : m 0 = some 1 := ok.2 rfl
          have ne : r.bytes 0 ≠ 0 := by
            intro zero
            simp [readMem, one, zero] at read
          change Good ((if r.bytes 0 = 0 then 2 else 3), n) ∧ (if r.bytes 0 = 0 then 2 else 3) ≠ 0
          simp [Good, ne]
      obtain ⟨good, initial⟩ := ih next.1
      exact ⟨good, fun eq => (next.2 (initial eq).1).elim⟩

private theorem sc_no_ww : ¬ Fault .sc .writesOnly guarded 0 Litmus.zeroMem := by
  intro h
  obtain ⟨pre, a, _, _, _, _, e, _, path, issue, obs, _, hit⟩ := RaceUB.sc_fault_iff.mp h
  obtain ⟨zs, hz, rfl⟩ := path
  obtain ⟨good, initial⟩ := sc_gate hz (by simp [Good])
  cases issue with
  | put => rw [(initial rfl).2] at hit; cases hit
  | putAgain => exact good.1 rfl
  | test =>
    cases obs
    simp [RaceUB.detects, RaceUB.conflicts, RaceUB.Policy.matches, RaceUB.writes] at hit

theorem ww_fault_gap : ∃ P : Program x86Interface Bool Nat,
    Fault .tso .writesOnly P 0 Litmus.zeroMem ∧ ¬ Fault .sc .writesOnly P 0 Litmus.zeroMem :=
  ⟨guarded, buffered, sc_no_ww⟩

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Proofs
