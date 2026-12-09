module

public import Silmaril.Machine.BPF.Comparison.Defs
import Silmaril.Machine.BPF.Verifier.Thms
import Silmaril.Machine.BPF.Safety.Thms
import Silmaril.Proofs.Machine.BPF.Comparison.Prune
import Silmaril.Proofs.Machine.BPF.Comparison.Work
import Silmaril.Proofs.Machine.BPF.Comparison.Strict
import Silmaril.Proofs.Machine.BPF.Comparison.Bound

public section
namespace Silmaril.Machine.BPF.Comparison
open Verifier

universe u
variable {A : Type u} [DecidableEq A] {entry : A} {step : Transfer A} {pool cert : List A}

/-! ## Finite certificates and the original worklist -/

theorem explored_subset (ok : checkCert entry step cert) (n : Nat) :
    explore step n [entry] [] ⊆ cert :=
  Proofs.Machine.BPF.Comparison.explored_subset ok n

theorem verify_iff_within (n : Nat) :
    verify entry step n = true ↔ Within entry step (explore step n [entry] []) :=
  Proofs.Machine.BPF.Comparison.verify_iff_within n

theorem verify_mono {m n : Nat} (le : m ≤ n) (ok : verify entry step m) :
    verify entry step n := Proofs.Machine.BPF.Comparison.verify_mono le ok

/-- Duplicates, back edges, and unreachable pool members are allowed. -/
theorem verify_of_within (ok : Within entry step pool) {n : Nat} (enough : budget step pool ≤ n) :
    verify entry step n := Proofs.Machine.BPF.Comparison.verify_of_within ok enough

theorem verify_exists_iff :
    (∃ n, verify entry step n = true) ↔ ∃ cert, checkCert entry step cert = true :=
  ⟨fun ⟨n, ok⟩ => ⟨explore step n [entry] [], ok⟩,
   fun ⟨c, ok⟩ => ⟨budget step c, verify_of_within ⟨c, fun _ h => h, ok⟩ (Nat.le_refl _)⟩⟩

/-! ## Exact comparison on any finite candidate pool -/

theorem pruneCheck_iff : pruneCheck entry step pool = true ↔ Within entry step pool :=
  Proofs.Machine.BPF.Comparison.pruneCheck_iff

theorem workCheck_iff : workCheck entry step pool = true ↔ Within entry step pool :=
  Proofs.Machine.BPF.Comparison.workCheck_iff

theorem pruneCheck_eq_workCheck (entry : A) (step : Transfer A) (pool : List A) :
    pruneCheck entry step pool = workCheck entry step pool :=
  Bool.eq_iff_iff.mpr (pruneCheck_iff.trans workCheck_iff.symm)

/-- The pool requirement is essential when comparing against unrestricted search. -/
theorem pruneCheck_iff_verify {n : Nat} (enough : budget step pool ≤ n) :
    pruneCheck entry step pool = true ↔
      verify entry step n = true ∧ explore step n [entry] [] ⊆ pool :=
  ⟨fun ok => let ⟨c, sub, yes⟩ := pruneCheck_iff.mp ok
             ⟨verify_of_within ⟨c, sub, yes⟩ enough, fun _ h => sub (explored_subset yes n h)⟩,
   fun ⟨yes, sub⟩ => pruneCheck_iff.mpr ⟨_, sub, yes⟩⟩

theorem pruneCheck_mono {larger : List A} (sub : pool ⊆ larger) (ok : pruneCheck entry step pool) :
    pruneCheck entry step larger :=
  let ⟨cert, inside, valid⟩ := pruneCheck_iff.mp ok
  pruneCheck_iff.mpr ⟨cert, fun _ h => sub (inside h), valid⟩

/-! ## Executable Extended programs and ISA bytecode -/

open Extended ISA ISA.Extended
variable {H K : Type} {p : Program H K} {m n : Nat}
    {order : Endian} {profile : Profile} {features : Features} {bs : List Byte}

theorem budget_bound (p : Program H K) (pool : List Safety.Facts) :
    budget (Safety.transfer p) pool ≤ 1 + 2 * pool.length :=
  Proofs.Machine.BPF.Comparison.budget_bound p pool

theorem check_of_certificate {cert : List Safety.Facts}
    (ok : checkCert Safety.entry (Safety.transfer p) cert) (enough : 1 + 2 * cert.length ≤ n) :
    Safety.check n p :=
  verify_of_within ⟨cert, fun _ h => h, ok⟩ (Nat.le_trans (budget_bound p cert) enough)

theorem checkBytes_of_certificate {p : List Concrete} {cert : List Safety.Facts}
    (dec : fromBytes order profile features bs = some p)
    (ok : checkCert Safety.entry (Safety.transfer p) cert) (enough : 1 + 2 * cert.length ≤ n) :
    Safety.checkBytes order profile features n bs :=
  Safety.checkBytes_iff.mpr ⟨p, dec, check_of_certificate ok enough⟩

theorem check_exists_iff :
    (∃ n, Safety.check n p = true) ↔ ∃ cert, checkCert Safety.entry (Safety.transfer p) cert :=
  verify_exists_iff

theorem check_mono (le : m ≤ n) (ok : Safety.check m p) : Safety.check n p :=
  verify_mono le ok

theorem checkBytes_mono (le : m ≤ n) (ok : Safety.checkBytes order profile features m bs) :
    Safety.checkBytes order profile features n bs :=
  let ⟨p, dec, yes⟩ := Safety.checkBytes_iff.mp ok
  Safety.checkBytes_iff.mpr ⟨p, dec, check_mono le yes⟩

theorem checkBytes_exists_iff :
    (∃ n, Safety.checkBytes order profile features n bs = true) ↔
      ∃ p cert, fromBytes order profile features bs = some p ∧
        checkCert Safety.entry (Safety.transfer p) cert := by
  simp only [Safety.checkBytes_iff]
  rw [exists_comm]
  simp only [exists_and_left, check_exists_iff]

theorem pruneProgram_eq_workProgram (pool : Producer H K) :
    pruneProgram pool = workProgram pool :=
  funext fun p => pruneCheck_eq_workCheck Safety.entry (Safety.transfer p) (pool p)

theorem pruneProgram_exact (pool : Producer H K) :
    Sound (pruneProgram pool) (accepts (workProgram pool)) ∧
      Complete (pruneProgram pool) (accepts (workProgram pool)) :=
  (exact_iff ..).mpr (congrArg accepts (pruneProgram_eq_workProgram pool))

theorem pruneBytes_exact (order : Endian) (profile : Profile) (features : Features)
    (pool : Producer Imm KfuncId) :
    Sound (pruneBytes order profile features pool) (accepts (workBytes order profile features pool)) ∧
    Complete (pruneBytes order profile features pool) (accepts (workBytes order profile features pool)) :=
  (exact_iff ..).mpr (by rw [pruneBytes, workBytes, pruneProgram_eq_workProgram])

/-- For the actual discovery pool the comparison is exact even at insufficient fuel. -/
theorem prune_discovered (n : Nat) :
    pruneProgram (discovered n : Producer H K) = Safety.check n :=
  funext fun _ => Bool.eq_iff_iff.mpr (pruneCheck_iff.trans (verify_iff_within n).symm)

theorem pruneBytes_discovered (order : Endian) (profile : Profile) (features : Features) (n : Nat) :
    pruneBytes order profile features (discovered n) = Safety.checkBytes order profile features n :=
  congrArg (translated (fromBytes order profile features)) (prune_discovered n)

theorem pruneProgram_sound (pool : Producer H K) : Sound (pruneProgram pool) Safety.FaultFree :=
  fun _ ok =>
    let ⟨_, _, valid⟩ := pruneCheck_iff.mp ok
    Safety.certificate_sound valid

/-- Successful candidate elimination gives a budget for the original bytecode checker. -/
theorem checkBytes_of_prune {pool : Producer Imm KfuncId}
    (ok : pruneBytes order profile features pool bs) :
    ∃ p, fromBytes order profile features bs = some p ∧
      Safety.checkBytes order profile features (budget (Safety.transfer p) (pool p)) bs := by
  obtain ⟨p, dec, yes⟩ := (translated_accepts _ _ _).mp ok
  have accepted := verify_of_within (pruneCheck_iff.mp yes) (Nat.le_refl _)
  exact ⟨p, dec, Safety.checkBytes_iff.mpr ⟨p, dec, accepted⟩⟩

/-! ## Strictness relative to VM fault freedom -/

theorem deadArm_safe : Safety.FaultFree deadArm := Proofs.Machine.BPF.Comparison.deadArm_safe

theorem deadArm_noCert (cert : List Safety.Facts) :
    checkCert Safety.entry (Safety.transfer deadArm) cert = false :=
  Proofs.Machine.BPF.Comparison.deadArm_noCert cert

theorem deadArm_rejected (fuel : Nat) : Safety.check fuel deadArm = false := deadArm_noCert _

theorem check_incomplete (fuel : Nat) :
    ¬ Complete (Safety.check fuel : Checker (List Concrete)) Safety.FaultFree := by
  intro h
  have := h deadArm deadArm_safe
  simp [accepts, deadArm_rejected] at this

end Silmaril.Machine.BPF.Comparison
