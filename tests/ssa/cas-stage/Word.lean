module

import Silmaril.Machine.MemInterface.V2.Sail.CASStage.Thms

open Silmaril.Machine.MemInterface.V2.Sail
open CASStage
open SSA.RAV (Hist)

-- Start with a mapped zero and a singleton source history. Execute a real
-- acquire CAS, including the equal-word branch of the source translation.
example (a : Futex.Addr) (l : Nat) (b : Silmaril.X86.MemoryModel.Tso.Mem) :
    let V := SSA.RA.View.pt l 1
    let h := Hist.one 1 Nat.zero_lt_one (encode 0, V)
    let m : SSA.RAV.Mem Nat := SSA.FMap.single l ⟨h⟩
    let c := AtomicWord.fast a
    let s := RA.initial (T := Unit) (AtomicWord.put b a 0)
    ∃ s' U m' h', AtomicWord.ra () c 0 ⟨(), c, 0⟩ s s' ∧
      SSA.CASOutcomes.Step l (encode 0) (encode 1) V m (.inr .unit) U m' ∧
      Agrees a l (RA.finalMem s') m' h' ∧ h'.lastVal = encode 1 := by
  intro V h m c s
  have data : Futex.readWord (RA.finalMem s) c.addr = some 0 := AtomicWord.read_put ..
  have same : Agrees c.addr l (RA.finalMem s) m h :=
    ⟨SSA.FMap.val_single_self .., Hist.chain_one 1 Nat.zero_lt_one _, 0, data, Hist.lastVal_one ..⟩
  obtain ⟨s', st, _⟩ := AtomicWord.ra_possible (c := c) () (AtomicWord.ready_initial a _) data
  obtain ⟨U, m', h', act, next, _⟩ := lift_ra (V := V) same (by simp [V, h]) st
  obtain ⟨v, read, value⟩ := next.2.2
  have eq : v = 1 := Option.some.inj (read.symm.trans (AtomicWord.ra_update st).after)
  exact ⟨s', U, m', h', st, act, next, eq ▸ value⟩

-- One observer can get either reply in SSA after two updates.
-- No single Sail RA state can match both, even with different events.
example (a : Futex.Addr) (l : Nat) :
    let c : AtomicWord.Cmd := ⟨a, .cas 2, 3⟩
    (∃ V m U V' m', Step l c 1 V m U m ∧ Step l c 2 V m V' m') ∧
    ¬ ∃ s s' s'' e e', AtomicWord.ra () c 1 e s s' ∧ AtomicWord.ra () c 2 e' s s'' := by
  intro c
  constructor
  · let V := SSA.RA.View.pt l 1
    let h := Hist.one 1 Nat.zero_lt_one (encode 0, V)
    let m : SSA.RAV.Mem Nat := SSA.FMap.single l ⟨h⟩
    have e : m.val l = some ⟨h⟩ := SSA.FMap.val_single_self ..
    obtain ⟨_, _, _, m₂, U, V', m', _, _, miss, _, hit⟩ :=
      SSA.CASOutcomes.stale_or_success (w' := encode 3) (V := V) e (Hist.chain_one 1 Nat.zero_lt_one _)
        (by simp [V, h]) (show encode 1 ≠ encode 2 from fun eq => by cases encode_injective eq)
    exact ⟨V, m₂, U, V', m', miss, hit⟩
  · rintro ⟨_, _, _, _, _, x, y⟩
    cases Option.some.inj ((AtomicWord.ra_update x).1.symm.trans (AtomicWord.ra_update y).1)
