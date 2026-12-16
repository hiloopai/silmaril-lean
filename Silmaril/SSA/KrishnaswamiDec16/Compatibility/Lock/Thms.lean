module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.ExampleLock.Thms

/-!
# Neel Krishnaswami’s lock example on the history scheduler

These are new Silmaril instantiations of the typed totality theorem for
`lean/SSA/Std/ExampleLock.lean` at `418a92e`. See
`docs/ssa/guides/ssa-krishnaswami-dec16.md`.
-/

@[expose] public section

namespace SSA.RAV

open Nom SepAlg Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The initial pool, before adding a view and history memory. -/
noncomputable def lockPool (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :=
  St.init (Tree.forget ((Std.prog2D16 (𝔸 := 𝔸)).den (PUnit.unit : (Std.modelD16 𝔸).env [])))

/-- The total typing yields a framed triple with an erased postcondition. -/
theorem lockPool_total :
    (overT 𝔸).PoolTripleTotal (lockPool 𝔸) {emp} (Machine.plus (exitPostTD16 Std.post2D16)) :=
  run_tripleTotal_std (fun h => h.1 rfl) (fun h => h.2 rfl)
    (Std.prog2_derD16 (Ax := fun _ _ _ _ => False) .tot) (by rintro _ rfl; exact ⟨rfl, rfl⟩)

/-- The empty owned part is current at every view, even beside a nonempty frame. -/
theorem lockPool_runs (V : RA.View 𝔸) (m : Mem 𝔸) :
    ¬ RPoolFaults (overT 𝔸).MR (lockPool 𝔸, Views.init V) m ∧
    ¬ RPoolDiverges (overT 𝔸).MR (lockPool 𝔸, Views.init V) m ∧
    ¬ RPoolDeadlocks (overT 𝔸).MR (lockPool 𝔸, Views.init V) m := by
  have hc := (overT 𝔸).curAt_emp V m
  exact ⟨(lockPool_total.1 emp rfl V m hc).1, lockPool_total.2 emp rfl V m hc⟩

end SSA.RAV
