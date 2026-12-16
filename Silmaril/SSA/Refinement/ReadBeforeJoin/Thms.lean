module

public import Silmaril.SSA.Refinement.ReadBeforeJoin.Defs
import Silmaril.Proofs.SSA.Refinement.ReadBeforeJoin

/-!
# Reading before join violates SC run validity

Independent test of Neel Krishnaswami, *ssa-v2*, `notes/concurrent/ra/later.md`
§8 at `5f29657e4c03b9bd407e591ba9a912bad3c82c35`.
-/

public section
namespace SSA.Refinement.ReadBeforeJoin

open Nom SepAlg Pool Outbox.N5
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {l t : A} {D : Finset A}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "E" => Pool.Env.still PUnit (emp : Resources A)

/-- A fitting start with the idle observer has a local fault after one fork.
The parent owns only a handle. The empty heap frame witnesses the fault. -/
theorem fork_fault (child : Code A) (hl : l ∈ D) (ht : t ∈ D) :
    let σ := Cfg.one Tbl.nil t (early l child) (part l (.num 0)) none
    Start E D Tbl.nil t (part l (.num 0)) none .unit ∧ Fits sem σ emp ∧
      ∃ v, EStep M sem (E).part (D, σ, .unit) v ∧ LFault M sem v.1 v.2.1 :=
  Proofs.fork_fault child hl ht

/-- No return post makes the §8 program run-valid for the SC main thread. -/
theorem not_valid (l : A) (D : Finset A) (Post : Finset A → Set (PUnit.{1} × Resources A)) :
    ¬ Pool.ValidRuns M sem Post (fun _ => ∅) D (program l) (part l (.num 0)) :=
  Proofs.not_valid l D Post

/-- The term is excluded on either side of the order on locally fault-free runs. -/
theorem outside (l : A) (D : Finset A) :
    ¬ NoFault.Domain M sem (fun _ => ∅) D (program l) (part l (.num 0)) :=
  Proofs.outside l D

end SSA.Refinement.ReadBeforeJoin
