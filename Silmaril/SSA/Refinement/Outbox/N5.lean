module

public import Silmaril.SSA.Refinement.Outbox.Standard
import Silmaril.Proofs.SSA.Refinement.Outbox.Standard
import Silmaril.Proofs.SSA.Refinement.Outbox.N5

/-! New Silmaril proof of H4 in Neel Krishnaswami's *ssa-v2*.
The support and owned-read arguments adapt Silmaril's earlier
`SSA.JoinInvariant` example to standard formulas. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Outbox.N5

open Nom SepAlg Machine
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

/-- The four released pool observations agree, even with the discarded read. -/
theorem observations (hl : l ∈ D) :
    Pool.EquivSRev M sem (fun _ => ∅) D (wide l) (Tree.ret .unit) (part l (.num 0)) :=
  Proofs.observations hl

theorem read_only (hl : l ∈ D) : Pool.RoU M sem (fun _ => ∅) D (wide l) (part l (.num 0)) :=
  Or.inl ⟨.unit, observations hl⟩

/-- Annotated safety requires the exit to admit every singleton at this address. -/
theorem safe_iff {P : Set (Resources A)} (hl : l ∈ D) :
    (M).SafeDRev sem (fun _ => {x | x.2 ∈ P}) (fun _ => ∅) D (wide l) (part l (.num 0)) ↔
      sem (occupied l) ⊆ P :=
  ⟨Proofs.necessary, Proofs.safe hl⟩

/-- Run validity requires exactly that the exit admit the initial singleton. -/
theorem run_iff {P : Set (Resources A)} (hl : l ∈ D) :
    Valid M sem (fun _ => {x | x.2 ∈ P}) (fun _ => ∅) D (wide l) (part l (.num 0)) ↔
      part l (.num 0) ∈ P :=
  Proofs.run_iff hl

/-- H4. The actual runs satisfy the zero-cell exit. Annotated safety fails there. -/
theorem separation (hl : l ∈ D) :
    Valid M sem (fun _ => {x | x.2 ∈ sem (zero l)}) (fun _ => ∅) D (wide l) (part l (.num 0)) ∧
    ¬ (M).SafeDRev sem (fun _ => {x | x.2 ∈ sem (zero l)}) (fun _ => ∅)
      D (wide l) (part l (.num 0)) :=
  ⟨(run_iff hl).mpr rfl, Proofs.not_safe⟩

/-- The standard language also allows the exact transfer formula. -/
theorem narrow (hl : l ∈ D) :
    (M).SafeDRev sem (fun _ => {x | x.2 ∈ sem (zero l)}) (fun _ => ∅)
      D (program l (zero l)) (part l (.num 0)) :=
  Proofs.narrow hl

theorem erase : Tree.forget (wide l) = Tree.forget (program l (zero l)) :=
  Proofs.erase

open Pool

local notation "E" => Pool.Env.still PUnit (emp : Resources A)

/-- A named, fitting start with no environmental moves and no run token. -/
theorem starts {t : A} (hl : l ∈ D) (ht : t ∈ D) :
    Start E D Tbl.nil t (part l (.num 0)) none .unit ∧
    Fits sem (Cfg.one Tbl.nil t (wide l) (part l (.num 0)) none) emp :=
  Proofs.starts hl ht

/-- A reachable empty pool with exactly the original cell in the outbox. -/
theorem ends {t : A} (hl : l ∈ D) (ht : t ∈ D) :
    Ends M sem E D (Cfg.one Tbl.nil t (wide l) (part l (.num 0)) none) .unit
      (Cfg.oneRet Tbl.nil t .unit (part l (.num 0)) none) .unit :=
  Proofs.ends hl ht

end SSA.Refinement.Outbox.N5
