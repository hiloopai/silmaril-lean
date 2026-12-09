module

public import Silmaril.Machine.BPF.Safety.Defs
import Silmaril.Machine.BPF.ISA.Thms
import Silmaril.Machine.BPF.Verifier.Thms
import Silmaril.Proofs.Machine.BPF.Safety.Core
import Silmaril.Proofs.Machine.BPF.Safety.Runs

public section
namespace Silmaril.Machine.BPF.Safety
open Extended ISA ISA.Extended
variable {H K σ : Type} {cfg : Config} {p : Program H K}
    {fuel : Nat} {rank : Facts → Nat}

/-- No assumptions on the host configuration or allowed replies. -/
theorem models (cfg : Config) (p : Program H K) (env : Environment H K σ) :
    Verifier.Models (system cfg p env) Covers entry (transfer p) :=
  Proofs.Machine.BPF.Safety.models cfg p env

theorem certificate_sound {cert : List Facts}
    (ok : Verifier.checkCert entry (transfer p) cert = true) : FaultFree p :=
  Proofs.Machine.BPF.Safety.faultFree_of_safe fun _ cfg env =>
    Verifier.checkCert_sound (models cfg p env) ok

theorem check_sound (fuel : Nat) : Verifier.Sound (check fuel) (FaultFree (H := H) (K := K)) :=
  fun _ ok => certificate_sound ok

theorem run_noFault (safe : FaultFree p) (d : Driver H K σ) (world : World σ) (ctx : Word)
    (n : Nat) (reason : Fault) (t : State σ) :
    run cfg p d n (initial world ctx) ≠ .stop (.fault reason) t :=
  Proofs.Machine.BPF.Safety.run_noFault safe d world ctx n reason t

theorem checkRanked_sound (ok : checkRanked fuel rank p = true) : FaultFree p :=
  Proofs.Machine.BPF.Safety.faultFree_of_safe fun _ cfg env =>
    (Verifier.ranked_sound (models cfg p env) ok).1

/-- The executable VM returns an exit value with some finite execution budget. -/
theorem checkRanked_exits (ok : checkRanked fuel rank p = true)
    (d : Driver H K σ) (world : World σ) (ctx : Word) :
    ∃ n w t, run cfg p d n (initial world ctx) = .stop (.exit w) t :=
  let h := Verifier.ranked_sound (models cfg p (fun (_ : Request H K σ) _ => True)) ok
  Proofs.Machine.BPF.Safety.exits cfg p d world ctx h.1 h.2

/-! ## Bytecode entry points -/

variable {order : Endian} {profile : Profile} {features : Features} {bs : List Byte}

theorem checkBytes_iff :
    checkBytes order profile features fuel bs = true ↔
      ∃ p, fromBytes order profile features bs = some p ∧ check fuel p = true :=
  Verifier.translated_accepts _ _ _

/-- Recover the exact, well-formed program and its configuration-independent guarantee. -/
theorem checkBytes_sound (ok : checkBytes order profile features fuel bs = true) :
    ∃ p, fromBytes order profile features bs = some p ∧
      p.all (wellFormed profile features) ∧ toBytes order p = bs ∧ FaultFree p := by
  obtain ⟨p, dec, yes⟩ := checkBytes_iff.mp ok
  obtain ⟨valid, enc⟩ := (fromBytes_iff ..).mp dec
  exact ⟨p, dec, valid, enc, check_sound fuel p yes⟩

theorem RunBytes_noFault (ok : checkBytes cfg.host profile features fuel bs = true)
    (env : Environment Imm KfuncId σ) (world : World σ) (ctx : Word)
    (n : Nat) (reason : Fault) (t : State σ) :
    ¬ RunBytes cfg profile features bs env n (initial world ctx) (.stop (.fault reason) t) := by
  obtain ⟨p, dec, yes⟩ := checkBytes_iff.mp ok
  simp only [RunBytes, dec]
  exact check_sound fuel p yes σ cfg env world ctx n reason t

theorem runBytes_noFault (ok : checkBytes cfg.host profile features fuel bs = true)
    (d : Driver Imm KfuncId σ) (world : World σ) (ctx : Word)
    (n : Nat) (reason : Fault) (t : State σ) :
    runBytes cfg profile features bs d n (initial world ctx) ≠ .stop (.fault reason) t := by
  obtain ⟨p, dec, yes⟩ := checkBytes_iff.mp ok
  simp only [runBytes, dec]
  exact run_noFault (check_sound fuel p yes) d world ctx n reason t

theorem checkRankedBytes_sound (ok : checkRankedBytes order profile features fuel rank bs = true) :
    ∃ p, fromBytes order profile features bs = some p ∧
      p.all (wellFormed profile features) ∧ toBytes order p = bs ∧ FaultFree p := by
  obtain ⟨p, dec, yes⟩ := (Verifier.translated_accepts _ _ _).mp ok
  obtain ⟨valid, enc⟩ := (fromBytes_iff ..).mp dec
  exact ⟨p, dec, valid, enc, checkRanked_sound yes⟩

theorem checkRankedBytes_exits (ok : checkRankedBytes cfg.host profile features fuel rank bs = true)
    (d : Driver Imm KfuncId σ) (world : World σ) (ctx : Word) :
    ∃ n w t, runBytes cfg profile features bs d n (initial world ctx) = .stop (.exit w) t := by
  obtain ⟨p, dec, yes⟩ := (Verifier.translated_accepts _ _ _).mp ok
  simp only [runBytes, dec]
  exact checkRanked_exits yes d world ctx

end Silmaril.Machine.BPF.Safety
