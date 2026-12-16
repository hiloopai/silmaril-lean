module

public import Silmaril.SSA.Refinement.NaturalOrder.TransferDefs
public import Silmaril.SSA.Refinement.NaturalOrder.Sequence
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Transfer
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Shows

/-! N6 of Neel Krishnaswami's *ssa-v2*, concurrent invariant safety §§1.3–1.4.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.NaturalOrder.N6

open Nom SepAlg Outbox.N5 Pool
open scoped ProdAlg
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {D : Finset A} {l : A} {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

/-- The unsafe composite is a sequencing of the transfer and the test. -/
theorem decompose : N6.program l =
    (transfer (occupied l) (Tree.ret .unit : Code A)).bind (fun _ => test l) :=
  Proofs.decompose

/-- The prefix alone equals return at the zero cell. -/
theorem exchange (hl : l ∈ D) :
    Pool.EquivSRev M sem (fun _ => ∅) D (transfer (occupied l) (Tree.ret .unit : Code A))
      (Tree.ret .unit) (part l (.num 0)) :=
  Proofs.exchange hl

/-- Repair N6 by transferring the exact singleton. -/
theorem narrow (hl : l ∈ D) :
    (M).SafeDRev sem (fun _ => {z | z.2 ∈ sem (zero l)}) (fun _ => ∅)
      D (transfer (zero l) (test l)) (part l (.num 0)) :=
  Proofs.narrow hl

/-- Every reachable prefix is fault-free and locally framed. Each outbox preserves the zero cell. -/
theorem runs (hl : l ∈ D) :
    Outbox.Valid M sem (fun _ => {z | z.2 ∈ sem (zero l)}) (fun _ => ∅)
      D (N6.program l) (part l (.num 0)) :=
  Proofs.runs hl

/-- Value 1 after the join leads to an absent-cell read, for any indexed exit and stop posts. -/
theorem not_safe {Q : Finset A → Set (PUnit × Resources A)} :
    ¬ (M).SafeDRev sem Q Sp D (N6.program l) (part l (.num 0)) :=
  Proofs.not_safe

/-- The safety domain excludes this tree on both sides, even for reflexivity. -/
theorem outside (c : Code A) :
    ¬ LeSRev M sem Sp D (N6.program l) c (part l (.num 0)) ∧
    ¬ LeSRev M sem Sp D c (N6.program l) (part l (.num 0)) :=
  ⟨fun h => not_safe h.safe, fun h => not_safe h.safe'⟩

/-- Open fork–join observations for an immediate stop. The continuation must be safe on
the actual part. The parent need not pass the universal join check. -/
theorem transfer_shows {F : Std.Fml A} {r : Program A X} {p : Resources A}
    (hF : Supports (↑D : Set A) F) (hp : p ∈ sem F)
    (hs : (M).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D r p) :
    ShowsLeS M sem (fun _ => ∅) D (transfer F r) r p ∧
      ShowsLeS M sem (fun _ => ∅) D r (transfer F r) p :=
  Proofs.transfer_shows hF hp hs

/-- The conditional alone equals return at the zero cell. -/
theorem test_eq (hl : l ∈ D) :
    EquivSRev M sem (fun _ => ∅) D (test l) (Tree.ret .unit) (part l (.num 0)) :=
  Proofs.test_eq hl

/-- Agreement of all four observations, without the safety domain of `LeSRev`. -/
theorem observations (hl : l ∈ D) :
    ShowsLeS M sem (fun _ => ∅) D (N6.program l) (Tree.ret .unit) (part l (.num 0)) ∧
      ShowsLeS M sem (fun _ => ∅) D (Tree.ret .unit) (N6.program l) (part l (.num 0)) :=
  Proofs.observations hl

local notation "E" => Pool.Env.still PUnit (emp : Resources A)

/-- The exact exit is reachable with an empty table and a still environment. -/
theorem ends {t : A} (hl : l ∈ D) (ht : t ∈ D) :
    Ends M sem E D (Cfg.one Tbl.nil t (N6.program l) (part l (.num 0)) none) .unit
      (Cfg.oneRet Tbl.nil t .unit (part l (.num 0)) none) .unit :=
  ((Outbox.N5.observations hl).1.shows.trans (observations hl).2).ends E D .unit t Tbl.nil none
    (Finset.Subset.refl _) (starts hl ht).1 (stopOk_empty _) (starts hl ht).2 _ _ (Outbox.N5.ends hl ht)

end SSA.Refinement.NaturalOrder.N6
