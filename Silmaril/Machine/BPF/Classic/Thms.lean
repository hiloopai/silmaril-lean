module

public import Silmaril.Machine.BPF.Classic.Defs
import Silmaril.Proofs.Machine.BPF.Classic.Packet
import Silmaril.Proofs.Machine.BPF.Classic.Soundness

/-! Safety and termination for the Linux classic socket-filter model. -/

public section
namespace Silmaril.Machine.BPF.Classic

variable {p : Program} {e : Env} {s : State} {table : List Mask}

/-- Every successful packet load lies entirely inside the supplied bytes. -/
theorem packetLoad_bounds {size : ISA.SmallSize} {k v : Word}
    (h : packetLoad e size k = .ok v) :
    ∃ i, resolveOffset e k = some i ∧
      -(e.headroom.size : Int) ≤ i ∧ i + width size ≤ e.packet.size :=
  Proofs.Machine.BPF.Classic.packetLoad_bounds h

/-- Even unchecked bytecode cannot branch backward or stutter. -/
theorem step_forward {t : State} (h : step p e s = .next t) : s.pc < t.pc :=
  Proofs.Machine.BPF.Classic.step_forward h

/-- An unchecked program evaluated from reset always halts or faults. -/
theorem eval_ne_exhausted (p : Program) (e : Env) : eval p e ≠ .exhausted :=
  Proofs.Machine.BPF.Classic.eval_ne_exhausted p e

theorem analyze_size (h : analyze p = some table) :
    0 < p.size ∧ p.size ≤ 4096 ∧ table.length = p.size :=
  Proofs.Machine.BPF.Classic.analyze_size h

/-- All instructions have valid operands and a checked successor requirement,
even when the program cannot reach them. -/
theorem analyze_at (h : analyze p = some table) (pc : Nat) (lt : pc < p.size) :
    validOperands p[pc] = true ∧
      requirements p[pc] (table.drop (pc + 1)) = table[pc]? :=
  Proofs.Machine.BPF.Classic.analyze_at h pc lt

theorem verify_ready (h : verify p = true) :
    ∃ ms, analyze p = some ms ∧ Ready ms {} :=
  Proofs.Machine.BPF.Classic.verify_ready h

/-- Fetch is in bounds. A step halts or preserves the invariant at a larger PC. -/
theorem progress (h : analyze p = some table) (ready : Ready table s) :
    s.pc < p.size ∧ Progress table s.pc (step p e s) :=
  Proofs.Machine.BPF.Classic.progress h ready

/-- From any state meeting its entry requirements, the remaining instruction
count bounds a finite execution free of undefined behavior. -/
theorem terminates (h : analyze p = some table) (ready : Ready table s) :
    ∃ n v, s.pc + n ≤ p.size ∧ Executes p e s n v :=
  Proofs.Machine.BPF.Classic.terminates h ready

theorem run_of_executes {n fuel : Nat} {v : Halt} (ex : Executes p e s n v)
    (enough : n ≤ fuel) : run p e fuel s = .halt v :=
  Proofs.Machine.BPF.Classic.run_of_executes ex enough

/-- Verification excludes every modeled fault and exhaustion for every socket
environment. A defined halt includes explicit returns and runtime drops. -/
theorem verify_sound (h : verify p = true) (e : Env) :
    ∃ v, run p e p.size {} = .halt v ∧ eval p e = .halt v :=
  Proofs.Machine.BPF.Classic.verify_sound h e

/-- The checked bytecode entry point supplies the premise of `verify_sound`. -/
theorem checkBytes_iff {order : ISA.Endian} {bytes : List ISA.Byte} :
    checkBytes order bytes = some p ↔ decodeBytes order bytes = some p ∧ verify p = true := by
  simp [checkBytes]

theorem checkBytes_sound {order : ISA.Endian} {bytes : List ISA.Byte}
    (h : checkBytes order bytes = some p) (e : Env) :
    ∃ v, run p e p.size {} = .halt v ∧ eval p e = .halt v :=
  verify_sound (checkBytes_iff.mp h).2 e

end Silmaril.Machine.BPF.Classic
