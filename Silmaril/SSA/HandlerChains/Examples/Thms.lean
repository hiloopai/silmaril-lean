module

public import Silmaril.SSA.HandlerChains.Thms
public import Silmaril.SSA.HandlerChains.Examples.Defs
public import Silmaril.SSA.RecordBasis.Example.Thms
import Silmaril.Proofs.SSA.HandlerChains.Cells
import Silmaril.Proofs.SSA.HandlerChains.Outcomes
import Silmaril.Proofs.SSA.HandlerChains.Tags

/-! # A union-typable third label and a limit of stage extraction

Independent work on Neel Krishnaswami's *ssa-v2* base record equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/handler-chains.md`.
-/

public section

namespace SSA.HandlerChains.Cells
open SSA.Std Ref BaseStructure SepAlg Nom RecordDerivations
open RecordBasis.Example (Loc)
local notation "C" => SSA.RecordBasis.Example.cell
local notation "I" => model ℕ
local notation "St" => specs ℕ

theorem noPrivate : NoPrivate offered :=
  Proofs.noPrivate

theorem supports : Supported left right :=
  ⟨.inl (.jump _), .inr (.inhale noPrivate (.jump _)), trivial⟩

/-- The synthesized first interface is exactly the admitted input,
with neither auxiliary color added. -/
theorem least_relay (P : In) : least relay P = P :=
  Proofs.least_relay P

/-- The argument address is retained only in the heap after acquisition. -/
theorem least_put (P : In) : least put P = deposited P :=
  Proofs.least_put P

/-- The first interface also admits a singleton containing 2. -/
theorem start {i : ℕ} (h : i = 0 ∨ i = 1) : Proof i left (middle i) :=
  Proofs.start h

/-- The final interface instead admits 3. Inhale preserves the input cell. -/
theorem finish {i : ℕ} (h : i = 0 ∨ i = 1) : Proof i (middle i) right :=
  Proofs.finish h

theorem side {i : ℕ} (h : i = 0 ∨ i = 1) : Proof i left right :=
  .step (.transLab (start h) (finish h)) trivial

/-- Exact binary conclusion for cell 0 and cell 1, with arbitrary grades. -/
theorem joined (φ ψ : Fx) :
    D St (.eqLab Out (label left) (label right)
      ((LTyR.arr Loc (C 0) φ).meet (.arr Loc (C 1) ψ))) :=
  meet supports (.step (.effEqLab (side (.inl rfl)) rfl rfl) trivial)
    (.step (.effEqLab (side (.inr rfl)) rfl rfl) trivial)

/-- Both premises and the requested original meet. -/
theorem result (φ ψ : Fx) :
    let T := LTyR.arr Loc (C 0) φ
    let U := LTyR.arr Loc (C 1) ψ
    D St (.eqLab Out (label left) (label right) T) ∧
    D St (.eqLab Out (label left) (label right) U) ∧
    D St (.eqLab Out (label left) (label right) (T.meet U)) :=
  ⟨(side (.inl rfl)).derive.effEqLab rfl rfl, (side (.inr rfl)).derive.effEqLab rfl rfl, joined φ ψ⟩

/-- Both halves of the new comparison on the union, with a typing of the middle label. -/
theorem new_cut :
    RecordBasis.EqAt Out (label left) mixed both ∧ D St (.lab .part Out mixed (port both)) ∧
      RecordBasis.EqAt Out mixed (label right) both :=
  through_cross (standard ℕ) (Sender.complete (Sender.jump _)) supports.anchors.2
    (extract (side (.inl rfl))) (extract (side (.inr rfl)))

/-- No original derivation can reuse either of the supplied middle
programs at the union, even by choosing new exits, effects or modes. -/
theorem no_reuse (i : ℕ) (L : LTyR I [] Stop) (m : Mode) (φ : Fx) :
    ¬ D St (.lab m L (label (middle i)) (.arr Loc both φ)) :=
  Proofs.no_reuse i L m φ

theorem distinct (i : ℕ) : mixed ≠ label (middle i) ∧ mixed ≠ label left ∧ mixed ≠ label right :=
  Proofs.distinct i new_cut.2.1

theorem incomparable {i : ℕ} (h : i = 0 ∨ i = 1) :
    ¬ (interface i 2).Entails (interface i 3) ∧ ¬ (interface i 3).Entails (interface i 2) :=
  Proofs.incomparable h

theorem reduced : RecordBasis.core (C 0) (C 1) = both :=
  RecordBasis.core_eq (RecordBasis.Example.cells_reduced Nat.zero_ne_one)

/-- Ordinary return witnesses for each input color, provided the argument address is free. -/
theorem returns {i : ℕ} (h : i = 0 ∨ i = 1) {w : Heap ℕ} {a : ℕ}
    (hw : w ∈ (C i).sat ((), a)) (room : a ∉ w.dom) :
    let o := Res.mk ∅ ((), w.set a (.num 8))
    (model ℕ).M.ExitsTo ((label left).den () a) w o ∧
      (model ℕ).M.ExitsTo ((label right).den () a) w o :=
  Proofs.returns h hw room

theorem sample {i : ℕ} (h : i = 0 ∨ i = 1) :
    let w := Heap.single 9 (.num i)
    let o := Res.mk ∅ ((), w.set 6 (.num 8))
    (model ℕ).M.ExitsTo ((label left).den () 6) w o ∧ (model ℕ).M.ExitsTo ((label right).den () 6) w o :=
  returns h ⟨9, rfl⟩ (by simp)

theorem at_larger_table (T : Specs I) (φ ψ : Fx) :
    D (extended T) (.eqLab Out (label left) (label right)
      ((LTyR.arr Loc (C 0) φ).meet (.arr Loc (C 1) ψ))) :=
  extend T (joined φ ψ)

open RuleCorrespondence

/-- The concrete empty-table proof already suffices at the larger table. -/
theorem with_heap (φ ψ : Fx) :
    D (baseSpecs ℕ) (.eqLab Out (label left) (label right)
      (.arr RecordBasis.Example.Loc both (φ.both ψ))) :=
  at_larger_table (baseSpecs ℕ) φ ψ

end SSA.HandlerChains.Cells

namespace SSA.HandlerChains.Limit
open Ref SSA.Std SepAlg Nom RecordDerivations
open RecordBasis.Example (Loc)
open Cells (Stop Out In leave both)
local notation "I" => model ℕ
local notation "St" => specs ℕ
local notation "C" => SSA.RecordBasis.Example.cell

/-- Unrestricted premises and conclusion hold, by stoup β. -/
theorem same (P : In) (φ : Fx) :
    D St (.eqLab Out (label one) (label two) (.arr Loc P φ)) :=
  Proofs.same P φ

theorem supported : Supported one two := ⟨.inl (.jump _), trivial⟩

/-- The first sender returns a left tag and the other a right tag.
A nonempty input precludes agreement at that boundary. -/
theorem no_walk {P : In} {δ : (model ℕ).env [Loc]} {w : Heap ℕ} (h : w ∈ P.sat δ) :
    ¬ Walk St Out P one two :=
  Proofs.no_walk h

/-- No choice of cuts gives a stage-preserving comparison on this input. -/
theorem no_extraction (i : ℕ) (φ : Fx) :
    ¬ Outer StageRule (.eqLab Out (label one) (label two) (.arr Loc (C i) φ)) :=
  fun d => no_walk (P := C i) (δ := ((), 0)) (w := Heap.single 1 (.num i)) ⟨1, rfl⟩ (extract d)

/-- The union equation holds even though no walk can witness it. -/
theorem both_cases (φ ψ : Fx) :
    D St (.eqLab Out (label one) (label two) ((LTyR.arr Loc (C 0) φ).meet (.arr Loc (C 1) ψ))) ∧
      ¬ Walk St Out both one two :=
  ⟨same both (φ.both ψ), no_walk (δ := ((), 0)) (w := Heap.single 1 (.num 0)) (.inl ⟨1, rfl⟩)⟩

end SSA.HandlerChains.Limit
