module

public import Silmaril.SSA.PthreadCSL.Client
import Silmaril.Proofs.SSA.PthreadCSL.Clients

/-! # Writer and joiner in the standard heap model -/

public section

namespace Silmaril.SSA.PthreadCSL

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.SepAlg
open SeparationInstitution.Concurrent
open SeparationInstitution.Dynamic (finish)
open scoped ProdAlg

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

theorem writer_total (n : ℕ) :
    Region .tot (.arr .unit ((obsA (thr 𝔸) _ 1 ∅).star halfF.wk.assn) Fx.one)
      (publish 𝔸 n) ((obsA (thr 𝔸) _ 1 ∅).star halfF.assn) :=
  Proofs.writer_total 𝔸 n

/-- Unbundled source rules on the very same write. -/
theorem writer_direct (n : ℕ) :
    CValidRegT (.arr .unit ((obsA (thr 𝔸) _ 1 ∅).star halfF.wk.assn) Fx.one)
      (publish 𝔸 n) ((obsA (thr 𝔸) _ 1 ∅).star halfF.assn) :=
  Proofs.writer_direct 𝔸 n

theorem cleanup_total :
    Region .tot (finish 𝔸 ⊤) (cleanup 𝔸) (lockR.wk.wk.assn.star (obsA (thr 𝔸) _ ⊤ ∅)) :=
  Proofs.cleanup_total 𝔸

/-- Combined institutional rule. -/
theorem retire_total : Region .tot (finish 𝔸 ⊤) (retire 𝔸) (parentOwns 𝔸) :=
  Proofs.retire_total 𝔸

/-- Same parent and postcondition via the direct source rules. -/
theorem retire_direct : CValidRegT (finish 𝔸 ⊤) (retire 𝔸) (parentOwns 𝔸) :=
  Proofs.retire_direct 𝔸

theorem program_total (n : ℕ) :
    Region .tot (finish 𝔸 ⊤) (program 𝔸 n) (obsA (thr 𝔸) [] ⊤ ∅) :=
  Proofs.program_total 𝔸 n

theorem scheduled_total (n : ℕ) :
    SeparationInstitution.Native.Runs (model 𝔸).Mt.withSched .tot (scheduled 𝔸 n) {emp}
      (Machine.plus (exitPostT (Assn.emp : CAssn (thr 𝔸) [.unit]))) :=
  Proofs.scheduled_total 𝔸 n

theorem exits (n : ℕ) (g : Heap 𝔸) :
    ∃ B x w, (model 𝔸).Mt.withSched.Exits (scheduled 𝔸 n) g B x w :=
  Proofs.exits 𝔸 n g

end Silmaril.SSA.PthreadCSL
