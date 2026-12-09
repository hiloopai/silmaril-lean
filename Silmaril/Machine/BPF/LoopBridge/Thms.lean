module

public import Silmaril.Machine.BPF.LoopBridge.Defs
import Silmaril.Proofs.Machine.BPF.LoopBridge.Execution
import Silmaril.Proofs.Machine.BPF.LoopBridge.Helper

/-! # Bytecode unrolling and VM callback correspondence -/

public section

namespace Silmaril.Machine.BPF.LoopBridge

open ISA ISA.Extended
open Silmaril.Machine.BPF.Extended

variable {σ : Type}

theorem countdown_valid (profile : Profile) : countdown.all (wellFormed profile .all) :=
  Proofs.Machine.BPF.LoopBridge.countdown_valid profile

theorem unrolled_valid (profile : Profile) (n : Nat) :
    (unrolled n).all (wellFormed profile .all) :=
  Proofs.Machine.BPF.LoopBridge.unrolled_valid profile n

theorem countdown_bytes (cfg : Config) (profile : Profile) (w : World σ)
    (d : Driver Imm KfuncId σ) (n : Nat) (fits : n < 2^64) :
    let s := initial w (BitVec.ofNat 64 n)
    let a := (sequence n).state
    execute cfg profile countdown d (4 * n + 3) s =
      .stop (.exit a) (checkpoint s 5 a 0) :=
  Proofs.Machine.BPF.LoopBridge.countdown_bytes cfg profile w d n fits

theorem unrolled_bytes (cfg : Config) (profile : Profile) (w : World σ)
    (d : Driver Imm KfuncId σ) (n : Nat) :
    let s := initial w (BitVec.ofNat 64 n)
    let a := (sequence n).state
    execute cfg profile (unrolled n) d (2 * n + 2) s =
      .stop (.exit a) (checkpoint s (1 + 2 * n) a 0) :=
  Proofs.Machine.BPF.LoopBridge.unrolled_bytes cfg profile w d n

theorem sequence_count (n : Nat) : (sequence n).visits = n ∧ (sequence n).control = .more :=
  Proofs.Machine.BPF.LoopBridge.sequence_count n

theorem unrolling (cfg : Config) (profile : Profile) (w : World σ)
    (d : Driver Imm KfuncId σ) (n : Nat) (fits : n < 2^64) :
    let s := initial w (BitVec.ofNat 64 n)
    let loop := execute cfg profile countdown d (4 * n + 3) s
    let straight := execute cfg profile (unrolled n) d (2 * n + 2) s
    loop.reason? = straight.reason? ∧ loop.state = { straight.state with pc := 5 } :=
  Proofs.Machine.BPF.LoopBridge.unrolling cfg profile w d n fits

theorem execute_no_fault (cfg : Config) (profile : Profile) (p : List Concrete)
    (d : Driver Imm KfuncId σ) (s : State σ) (fuel : Nat) (v : Word) (last : State σ)
    (ok : p.all (wellFormed profile .all))
    (exits : execute cfg profile p d fuel s = .stop (.exit v) last)
    (k : Nat) (fault : Fault) (t : State σ) :
    execute cfg profile p d k s ≠ .stop (.fault fault) t :=
  Proofs.Machine.BPF.LoopBridge.execute_no_fault cfg profile p d s fuel v last ok exits k fault t

theorem countdown_no_fault (cfg : Config) (profile : Profile) (w : World σ)
    (d : Driver Imm KfuncId σ) (n : Nat) (fits : n < 2^64)
    (k : Nat) (fault : Fault) (t : State σ) :
    execute cfg profile countdown d k (initial w (BitVec.ofNat 64 n)) ≠ .stop (.fault fault) t :=
  execute_no_fault _ _ _ _ _ _ _ _ (countdown_valid profile)
    (countdown_bytes cfg profile w d n fits) k fault t

theorem unrolled_no_fault (cfg : Config) (profile : Profile) (w : World σ)
    (d : Driver Imm KfuncId σ) (n k : Nat) (fault : Fault) (t : State σ) :
    execute cfg profile (unrolled n) d k (initial w (BitVec.ofNat 64 n)) ≠ .stop (.fault fault) t :=
  execute_no_fault _ _ _ _ _ _ _ _ (unrolled_valid profile n)
    (unrolled_bytes cfg profile w d n) k fault t

/-! ## Linux helper 181 -/

theorem helper_valid : helperProgram.all (wellFormed .linux618 .all) :=
  Proofs.Machine.BPF.LoopBridge.helper_valid

theorem callback_exit (i : UInt64) :
    (callbackRun i).reason? = some (.exit (stopAtTwo i).code.toBitVec) :=
  Proofs.Machine.BPF.LoopBridge.callback_exit i

theorem callback_entry (i : UInt64) :
    execute helperConfig .linux618 helperProgram noCalls 4 (callbackStart i) = callbackRun i :=
  Proofs.Machine.BPF.LoopBridge.callback_entry i

theorem vmCallback_spec (i : UInt64) (log : List UInt64) :
    vmCallback i log = (stopAtTwo i, i :: log) :=
  Proofs.Machine.BPF.LoopBridge.vmCallback_spec i log

theorem callback_count (n : UInt32) (log : List UInt64) :
    Loops.bpfLoop n 0 vmCallback log = callbackReply n log :=
  Proofs.Machine.BPF.LoopBridge.callback_count n log

theorem helper_bytes (w : World σ) (n : Word) (f : Loops.Body UInt64 σ) :
    let s := initial w n
    let r := Loops.bpfLoop (UInt32.ofNat n.toNat) 0 f w.shared
    execute helperConfig .linux618 helperProgram (loopDriver f) 5 s =
      .stop (.exit (BitVec.ofInt 64 r.rc)) (helperEnd s r) :=
  Proofs.Machine.BPF.LoopBridge.helper_bytes w n f

theorem callback_bytes (w : World (List UInt64)) (n : Word) :
    let s := initial w n
    let r := callbackReply (UInt32.ofNat n.toNat) w.shared
    execute helperConfig .linux618 helperProgram (loopDriver vmCallback) 5 s =
      .stop (.exit (BitVec.ofInt 64 r.rc)) (helperEnd s r) :=
  Proofs.Machine.BPF.LoopBridge.callback_bytes w n

theorem helper_contract (w : World σ) (n : Word) (f : Loops.Body UInt64 σ) (t : RunResult σ) :
    let s := initial w n
    let r := Loops.bpfLoop (UInt32.ofNat n.toNat) 0 f w.shared
    RunBytes helperConfig .linux618 .all (toBytes helperConfig.host helperProgram)
      (loopEnv f) 5 s t ↔ t = .stop (.exit (BitVec.ofInt 64 r.rc)) (helperEnd s r) :=
  Proofs.Machine.BPF.LoopBridge.helper_contract w n f t

theorem helper_no_fault (w : World σ) (n : Word) (f : Loops.Body UInt64 σ)
    (k : Nat) (fault : Fault) (t : State σ) :
    execute helperConfig .linux618 helperProgram (loopDriver f) k (initial w n) ≠
      .stop (.fault fault) t :=
  execute_no_fault _ _ _ _ _ _ _ _ helper_valid (helper_bytes w n f) k fault t

end Silmaril.Machine.BPF.LoopBridge
