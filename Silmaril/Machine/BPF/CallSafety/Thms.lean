module

public import Silmaril.Machine.BPF.CallSafety.Defs
public import Silmaril.Machine.BPF.CallSafety.Lookup
import Silmaril.Machine.BPF.Extended.Thms
import Silmaril.Machine.BPF.Verifier.Thms
import Silmaril.Proofs.Machine.BPF.CallSafety.Memory
import Silmaril.Proofs.Machine.BPF.CallSafety.Sound
import Silmaril.Proofs.Machine.BPF.CallSafety.Lookup

public section
namespace Silmaril.Machine.BPF.CallSafety
open Extended ISA ISA.Extended
variable {H K σ : Type} {policy : Policy H K} {cfg : Config} {p : Program H K}
    {env : Environment H K σ} {w : World σ} {ctx : Word} {fuel n : Nat} {t : State σ}

theorem region_load (cfg : Config) {m : Memory} {v : Word} {len : Nat}
    (h : Region m v len) {size : Size} {off : Off} (ok : within size off len) :
    ∃ x, m.load cfg.host cfg.aligned size (v + off.signExtend 64) = .ok x :=
  Proofs.Machine.BPF.CallSafety.region_load cfg h ok

theorem models (hc : Contract policy env) :
    Verifier.Models (system policy cfg p env) Covers (entry policy) (transfer policy p) :=
  Proofs.Machine.BPF.CallSafety.models hc

theorem certificate_sound {cert : List Facts} (hc : Contract policy env)
    (ok : Verifier.checkCert (entry policy) (transfer policy p) cert = true) :
    Verifier.Safe (system policy cfg p env) :=
  Verifier.checkCert_sound (models hc) ok

/-- All reachable requests are permitted, even when the environment has no reply. -/
theorem check_sound (hc : Contract policy env) (ok : check policy fuel p = true) :
    Verifier.Safe (system policy cfg p env) :=
  certificate_sound hc ok

/-- Every fault is an explicit external rejection. In particular, a non-failing
environment rules out every fault, without requiring a termination proof. -/
theorem Run_failure (hc : Contract policy env) (ok : check policy fuel p = true)
    (input : policy.context.holds w.memory ctx) {e : Fault}
    (path : Run cfg p env n (initial w ctx) (.stop (.fault e) t)) :
    ExternalFailure policy cfg p env e t :=
  Proofs.Machine.BPF.CallSafety.failure (check_sound hc ok) path
    (.start ⟨w, ctx, input, rfl⟩) e t rfl

theorem Run_noUB (hc : Contract policy env) (ok : check policy fuel p = true)
    (input : policy.context.holds w.memory ctx) (e : UB) :
    ¬ Run cfg p env n (initial w ctx) (.stop (.fault (.ub e)) t) := by
  intro path
  cases (Run_failure hc ok input path).1

theorem run_noUB (hc : Contract policy env) (ok : check policy fuel p = true)
    (input : policy.context.holds w.memory ctx) {d : Driver H K σ}
    (allowed : Follows cfg p env d n (initial w ctx)) (e : UB) :
    run cfg p d n (initial w ctx) ≠ .stop (.fault (.ub e)) t :=
  fun eq => Run_noUB hc ok input e (eq ▸ run_sound d allowed)

variable {calls : Policy Imm KfuncId} {host : Endian} {profile : Profile}
    {features : Features} {bs : List Byte}

theorem checkBytes_iff :
    checkBytes calls host profile features fuel bs = true ↔
      ∃ p, fromBytes host profile features bs = some p ∧ check calls fuel p = true :=
  Verifier.translated_accepts _ _ _

theorem RunBytes_noUB {env : Environment Imm KfuncId σ} (hc : Contract calls env)
    (ok : checkBytes calls cfg.host profile features fuel bs = true)
    (input : calls.context.holds w.memory ctx) (e : UB) :
    ¬ RunBytes cfg profile features bs env n (initial w ctx) (.stop (.fault (.ub e)) t) := by
  obtain ⟨p, dec, yes⟩ := checkBytes_iff.mp ok
  simp only [RunBytes, dec]
  exact Run_noUB hc yes input e

/-! ## MapBridge lookup -/

variable {m : Maps.State} {cpu : Nat} {req : MapBridge.Request}
    {prog : Program Imm KfuncId} {world : MapBridge.World}

theorem lookup_returns (ready : lookupReady m cpu) (same : req.world.shared = m)
    (permitted : Permitted (lookupPolicy m) req) :
    ∃ v w, MapBridge.oracle cpu req = .returned v w ∧ w.shared = m ∧
      (lookupSig m).allows req (.returned v w) :=
  Proofs.Machine.BPF.CallSafety.lookup_returns ready same permitted

theorem lookup_contract (ready : lookupReady m cpu) :
    Contract (lookupPolicy m) (lookupEnv m cpu) :=
  Proofs.Machine.BPF.CallSafety.lookup_contract ready

theorem lookup_follows (ready : lookupReady world.shared cpu)
    (ok : check (lookupPolicy world.shared) fuel prog = true)
    (input : Region world.memory ctx world.shared.spec.keySize.toNat) :
    Follows cfg prog (lookupEnv world.shared cpu) (MapBridge.driver cpu) n (initial world ctx) :=
  Proofs.Machine.BPF.CallSafety.lookup_follows ready (check_sound (lookup_contract ready) ok)
    n _ (.start ⟨world, ctx, input, rfl⟩) rfl

/-- All accepted programs using this binding are fault-free under the actual MapBridge driver. -/
theorem lookup_noFault (ready : lookupReady world.shared cpu)
    (ok : check (lookupPolicy world.shared) fuel prog = true)
    (input : Region world.memory ctx world.shared.spec.keySize.toNat) (e : Fault)
    (out : State Maps.State) :
    run cfg prog (MapBridge.driver cpu) n (initial world ctx) ≠ .stop (.fault e) out := by
  intro eq
  have path := eq ▸ run_sound _ (lookup_follows ready ok input)
  exact Proofs.Machine.BPF.CallSafety.lookup_noFailure ready (Run_failure (lookup_contract ready) ok input path)

theorem lookupBytes_noFault (ready : lookupReady world.shared cpu)
    (ok : checkBytes (lookupPolicy world.shared) cfg.host profile features fuel bs = true)
    (input : Region world.memory ctx world.shared.spec.keySize.toNat) (e : Fault)
    (out : State Maps.State) :
    runBytes cfg profile features bs (MapBridge.driver cpu) n (initial world ctx) ≠
      .stop (.fault e) out := by
  obtain ⟨prog, dec, yes⟩ := checkBytes_iff.mp ok
  simp only [runBytes, dec]
  exact lookup_noFault ready yes input e out

theorem lookupWord_accepts (key : m.spec.keySize.toNat = 4) (value : m.width = 4) :
    check (lookupPolicy m) 7 lookupWord = true := by
  simp only [lookupPolicy, lookupSig, key, value]
  decide +kernel

end Silmaril.Machine.BPF.CallSafety
