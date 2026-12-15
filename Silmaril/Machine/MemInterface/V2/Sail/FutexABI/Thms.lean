module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexABI.Encoding
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexABI.Refinement
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexABI.Replay
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.FutexABI.Schedule

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexABI

open Futex (Addr)
open Silmaril.X86.MemoryModel.Tso (Mem readMem)

/-- Exact admitted argument words. Alignment and range come from the decoded address. -/
theorem decode_iff (mode : Mode) (nr : Nat) (xs : List Reg) (r : Request) :
    decode mode nr xs = some r ↔ nr = nrFutex ∧
      ∃ ptr rest, xs = ptr :: opcode mode r.op :: r.val :: rest ∧
        ptr.toNat = r.addr.val ∧
        (match r.op with
          | .wait => rest.head? = some 0
          | .wake => 0 < r.val.toNat ∧ r.val.toNat < 2^31) :=
  Proofs.decode_iff mode nr xs r

/-- The process byte comparison tests exactly the low 32 bits of the register. -/
theorem matches_iff (m : Mem) (a : Addr) (v : Reg) :
    readMem m a.val 4 = some (lowBytes v) ↔ Futex.readWord m a = some (v.setWidth 32) :=
  Proofs.matches_iff m a v

/-- A partial read is neither a mismatch nor a successful comparison. -/
theorem missing_iff (m : Mem) (a : Addr) :
    readMem m a.val 4 = none ↔ Futex.readWord m a = none :=
  Proofs.missing_iff m a

/-- Both mismatch tests require a readable word. -/
theorem differs_iff (m : Mem) (a : Addr) (v : Reg) :
    (∃ bs, readMem m a.val 4 = some bs ∧ bs ≠ lowBytes v) ↔
    (∃ y, Futex.readWord m a = some y ∧ y ≠ v.setWidth 32) :=
  Proofs.differs_iff m a v

variable {K T S : Type} {mode : Mode} {key : Addr → Option K} {t : T}
variable {m m' : Mem} {w w' u u' : Futex.Slots T}
variable {d : Cmd} {v : Option Reg} {e : Futex.Event T}

section
variable [DecidableEq T]

/-- The process list guards imply Sail selection when the wake also fills its bound
or exhausts the queue. The same number of distinct threads is counted. -/
theorem selection_of_wakes {waiting : T → Prop} {w : Futex.Slots T} {a : Addr} {n : Nat}
    {ws : List T} (slots : ∀ u, waiting u ↔ w u = .pending a)
    (pick : ws.Nodup ∧ ws.length ≤ n ∧ ∀ u ∈ ws, waiting u)
    (full : ws.length = n ∨ ∀ u, waiting u → u ∈ ws) :
    Futex.Selection w a n ws.toFinset ∧ ws.toFinset.card = ws.length :=
  Proofs.selection_of_wakes slots pick full

/-- The ABI step determines a legal abstract command and reply with the same event and slots. -/
theorem step_sound (keys : KeyUnique key) (h : Step mode key m w t d v e w') :
    ∃ c r, Translates mode d v c r ∧ Futex.Observes t c r e ∧ Futex.Step m w e w' :=
  Proofs.step_sound keys h

/-- Soundness for any shared snapshot, preserving both endpoints. -/
theorem handler_sound {shared : S → Mem} {x y : S × Futex.Slots T}
    (keys : KeyUnique key) (h : handler mode key shared t d v e x y) :
    ∃ c r, Translates mode d v c r ∧ Futex.handler shared t c r e x y :=
  Proofs.handler_sound keys h

theorem sys_idle {nr xs} (h : Step mode key m w t (.sys nr xs) v e w') : w t = .idle := by
  cases h <;> assumption

theorem pending_iff (h : Step mode key m w t d v e w') :
    v = none ↔ ∃ a x, e = .wait t a x .pending := by
  cases h <;> simp

theorem resume_result {a why} (h : Step mode key m w t d v (.resume t a why) w') :
    d = .resume ∧ (v = some 0 ∨ (why = .spurious ∧ v = some intr)) := by
  cases h <;> simp

/-- The successful wake count fits even a signed 32-bit integer and is returned exactly. -/
theorem wake_result {a : Addr} {n k : Nat} (h : Step mode key m w t d v (.wake t a n k) w') :
    k ≤ n ∧ n < 2^31 ∧ v = some (BitVec.ofNat 64 k) ∧ (BitVec.ofNat 64 k).toInt = k :=
  Proofs.wake_result h

variable {nr : Nat} {xs : List Reg} {req : Request} {ret : Reg}

/-- Immediate returns replay as a single event. -/
theorem completed_immediate (hd : decode mode nr xs = some req)
    (h : Step mode key m w t (.sys nr xs) (some ret) e w') :
    Completed t req [e] ret :=
  Proofs.completed_immediate hd h

/-- A parked call replays as two local events. Other threads can change the shared
state between them. The finish must be for the same thread and address. -/
theorem completed_resume {why : Futex.Cause} (hd : decode mode nr xs = some req)
    (park : Step mode key m w t (.sys nr xs) none e w')
    (finish : Step mode key m' u t .resume (some ret) (.resume t req.addr why) u') :
    Completed t req [e, .resume t req.addr why] ret :=
  Proofs.completed_resume hd park finish

end

/-! ## Scheduling -/

open Control (Program Tick)
open Extension (sum Model)

variable {I : Interface.{0, 0}} {E Q : Type}

theorem translate_interleave (mode : Mode) (P : Program (sum I interface) T Q) :
    (translate mode P).interleave = translate mode P.interleave :=
  Proofs.translate_interleave mode P

section
variable [DecidableEq T] {M : Model I T E} {shared : M.State → Mem}
variable {P : Program (sum I interface) T Q} {x y : Q × (M.State × Futex.Slots T)}
variable {z : Tick T (E ⊕ Futex.Event T)} {zs : List (Tick T (E ⊕ Futex.Event T))}

/-- The two functors retain exactly the same joint state and memory handler. -/
theorem forget_eq (M : Model I T E) (shared : M.State → Mem) (mode : Mode)
    (key : Addr → Option K) :
    (Extension.forget I interface T E (Futex.Event T)).obj (extend M shared mode key) =
      (Futex.forget I T E).obj (Futex.extend M shared) := rfl

/-- For injected memory programs the two gated schedulers coincide. -/
theorem memory_run (M : Model I T E) (shared : M.State → Mem) (mode : Mode)
    (key : Addr → Option K) (P : Program I T Q) :
    run M shared mode key (P.map (Extension.inl I interface)) =
      Futex.run M shared (P.map (Extension.inl I Futex.interface)) := by
  unfold run Futex.run
  rw [Extension.memory_run, Extension.memory_run]
  rfl

/-- Same state, control successor, thread and observation. -/
theorem run_step (keys : KeyUnique key) (h : (run M shared mode key P).Tr x z y) :
    (Futex.run M shared (translate mode P)).Tr x z y :=
  Proofs.run_step keys h

theorem run_finite (keys : KeyUnique key) (h : (run M shared mode key P).MTr x zs y) :
    (Futex.run M shared (translate mode P)).MTr x zs y :=
  Proofs.run_finite keys h

theorem run_infinite (keys : KeyUnique key) {states ticks}
    (h : (run M shared mode key P).OmegaExecution states ticks) :
    (Futex.run M shared (translate mode P)).OmegaExecution states ticks :=
  fun i => run_step keys (h i)

theorem run_visible (keys : KeyUnique key) {es}
    (h : Visible.Runs (run M shared mode key P) x es y) :
    Visible.Runs (Futex.run M shared (translate mode P)) x es y := by
  obtain ⟨ticks, steps, eq⟩ := h
  exact ⟨ticks, run_finite keys steps, eq⟩

/-- Suspension also applies to private computation, independently of the program. -/
theorem blocked_silent (blocked : ¬ Futex.enabled t x.2) :
    ¬ (run M shared mode key P).Tr x (.silent t) y :=
  fun h => blocked h.2

theorem blocked_effect (keys : KeyUnique key) {f : E ⊕ Futex.Event T}
    (blocked : ¬ Futex.enabled t x.2) (h : (run M shared mode key P).Tr x (.effect t f) y) :
    ∃ b why, f = .inr (.resume t b why) :=
  Futex.blocked_effect blocked (run_step keys h)

end

/-! ## LambdaSSA -/

open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom Width w32 w64 word)

theorem invoke_typed (op : Op) :
    (invoke op).HasType [Ty.base w64, .base w32] (.base w64) :=
  .op (.pair (.var rfl) (.var rfl))

theorem operand_words (mode : Mode) (op : Op) (p : Reg) (v : Futex.Word) :
    operand mode op (.pair (word (w := w64) p) (word (w := w32) v)) =
      decode mode nrFutex (args mode op p (v.setWidth 64)) := by
  rfl

/-- Local LambdaSSA evaluation consumes exactly the completed fragment and binds the return. -/
theorem eval_iff (env : Env Atom) (op : Op) (es tail : List (Futex.Event T)) (v : Val) :
    Tm.Eval (instr mode t) env (invoke op) es v tail ↔
      instr mode t op (.pair (env 0) (env 1)) es v tail :=
  Proofs.eval_iff env op es tail v

end Silmaril.Machine.MemInterface.V2.Sail.FutexABI
