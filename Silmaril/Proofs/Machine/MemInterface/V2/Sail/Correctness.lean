module

public import Silmaril.Machine.MemInterface.V2.Sail.Defs

/-! Correctness of the V2 memory dialect: shallow run ↔ instruction relation. -/

public section

namespace Silmaril.Proofs.Machine.MemInterface.V2.Sail

open Silmaril.Isotope (Value)
open Silmaril.Sail.BitVec (Atom Width readWord w8)
open Silmaril.Machine.MemInterface.V2.Sail

/-! ## Conversion round-trips -/

/-- `u8ToBV` and `bvToU8` are mutually inverse. -/
theorem u8ToBV_bvToU8 (b : BitVec 8) : u8ToBV (bvToU8 b) = b := rfl

/-- `bvToU8` and `u8ToBV` are mutually inverse. -/
theorem bvToU8_u8ToBV (u : UInt8) : bvToU8 (u8ToBV u) = u := rfl

/-! ## Main correctness theorem -/

/-- The LambdaSSA instruction relation `instrMem step op` is equivalent to the
    shallow total run function `MemOp.run step op`.

    When `MemOp.run` returns `some (result, s')`, there is a valid LambdaSSA
    execution.  When `MemOp.run` returns `none` (bad argument shape or memory
    abort), the instruction relation is `False` and no execution exists. -/
theorem instrMem_iff (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) {σ : Type}
    (step : MemStep cfg σ) (op : MemOp cfg) (arg : Value Atom) (s : σ)
    (result : Value Atom) (s' : σ) :
    instrMem cfg hAddr step op arg s result s' ↔
    MemOp.run cfg hAddr step op arg s = some (result, s') := by
  cases op with
  | load kind space =>
    simp only [instrMem, MemOp.run]
    constructor
    · rintro ⟨addr, r, hrw, hstep, hrresult⟩
      rw [hrw]
      -- Unfold the let binding by rewriting the step result
      have hsplit : step (.read 1 0 ⟨kind, addr, space⟩) s =
                   ((step (.read 1 0 ⟨kind, addr, space⟩) s).1,
                    (step (.read 1 0 ⟨kind, addr, space⟩) s).2) := Prod.mk.eta.symm
      rw [hstep]
      simp [hrresult]
    · intro h
      rcases haddr : readWord ⟨cfg.addrSize, hAddr⟩ arg with _ | addr
      · simp [haddr] at h
      · simp only [haddr] at h
        obtain ⟨reply, newState⟩ := step (.read 1 0 ⟨kind, addr, space⟩) s
        cases reply with
        | error e => simp at h
        | ok r    =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨addr, r, haddr, by simp_all, h.1.symm, h.2⟩
  | store kind space =>
    simp only [instrMem, MemOp.run]
    constructor
    · rintro ⟨hrresult, addrVal, byteVal, addr, data, harg, hrwA, hrwD, hstep⟩
      subst harg hrresult
      simp only [hrwA, hrwD]
      obtain ⟨reply, newState⟩ := step (.write 1 0 ⟨kind, addr, space⟩ _ Fin.elim0) s
      cases reply with
      | error e => simp at hstep
      | ok u    =>
        cases u
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · rfl
        · exact (Prod.ext_iff.mp hstep).2
    · intro h
      rcases arg with _ | _ | ⟨addrVal, byteVal⟩ | _ | _
      all_goals simp at h
      rcases hA : readWord ⟨cfg.addrSize, hAddr⟩ addrVal with _ | addr
      · simp [hA] at h
      · rcases hD : readWord w8 byteVal with _ | data
        · simp [hA, hD] at h
        · simp only [hA, hD] at h
          obtain ⟨reply, newState⟩ :=
            step (.write 1 0 ⟨kind, addr, space⟩ (fun _ => bvToU8 data) Fin.elim0) s
          cases reply with
          | error e => simp at h
          | ok u    =>
            cases u
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact ⟨h.1.symm, addrVal, byteVal, addr, data, rfl, hA, hD,
                   Prod.ext rfl h.2⟩
  | fence k =>
    simp only [instrMem, MemOp.run]
    constructor
    · rintro ⟨rfl, rfl, hs⟩
      simp only [hs]
    · intro h
      rcases arg with _ | _ | _ | _ | _
      all_goals simp at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨rfl, h.1.symm, h.2⟩

end Silmaril.Proofs.Machine.MemInterface.V2.Sail
