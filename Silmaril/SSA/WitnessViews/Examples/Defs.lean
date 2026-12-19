module

public import Silmaril.SSA.WitnessViews.Thms
public import Silmaril.SSA.EntryExchange.Defs
public import Silmaril.SSA.WitnessPackets.Names.Defs

/-! # Small inputs for the original hiding rule

Independent extension of **Neel Krishnaswami**’s *ssa-v2* base label equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-views.md`.
-/

@[expose] public noncomputable section

namespace SSA.WitnessViews.Cycle

open Ref Nom SSA.Std SepAlg RecordBasis RecordSaturation

abbrev Loc : sig.Ty := .base .loc

abbrev I := model ℕ

def heap (x y : ℕ) : Heap ℕ :=
  (Heap.single x (.name y)).union (Heap.single y (.name x))

/-- Either endpoint of the two-way link is a possible argument. -/
def edge : Assn I [Loc, Loc] where
  sat δ := {w | δ.2 ≠ δ.1.2 ∧ w = heap δ.2 δ.1.2}
  smul_mem π δ _ h := by
    refine ⟨fun e => h.1 (smul_left_cancel π e), ?_⟩
    change π • _ = heap (π δ.2) (π δ.1.2)
    rw [h.2]
    simp only [heap, Heap.smul_union, Heap.smul_single, Val.smul_name]

end SSA.WitnessViews.Cycle

namespace SSA.WitnessViews.Tagged

open Ref Nom SSA.Std SepAlg RecordBasis RecordSaturation
open Cycle (I Loc edge heap)

abbrev Bit : sig.Ty := .sum .unit .unit

abbrev Arg : sig.Ty := .prod Loc Bit

/-- Two distinct inputs at the very same heap and witness. -/
def domain : Assn I [Arg, Loc] :=
  edge.map (fun δ => (δ.1, δ.2.1)) (fun _ _ => rfl)

/-- Carry the tag, but replace the client's address by its partner. -/
def graph : Assn I [Arg, Arg] :=
  (domain.map (fun δ : I.env [Arg, Arg] => ((δ.1.1, δ.1.2.1), δ.2)) (fun _ _ => rfl)).and
    (.pure (fun δ => δ.1.2.2 = δ.2.2) (by
      intro π δ e
      change π • δ.1.2.2 = π • δ.2.2
      rw [e]))

/-- Only the link from the argument address to the returned address is required. -/
def outward : Assn I [Loc, Arg] where
  sat δ := {w | w.val δ.1.2.1 = some (.name δ.2)}
  smul_mem π δ w h := by
    change (π • w).val (π δ.1.2.1) = some (.name (π δ.2))
    rw [Heap.smul_val, FinPerm.inv_apply_self, h]
    rfl

/-- The intermediate label passes the free witness to the exit. -/
def byWitness : RTm I [Loc] (.arr Loc) (.lab (.arr Arg)) :=
  .lam (.app .stoup (.var (.s .z)))

end SSA.WitnessViews.Tagged

namespace SSA.WitnessViews.Unlinked

open Ref Nom SSA.Std SepAlg RecordBasis RecordSaturation
open Cycle (I Loc)

/-- The argument differs from the one owned address. -/
def loose : Assn I [Loc, Loc] where
  sat δ := {w | δ.2 ≠ δ.1.2 ∧ w = Heap.single δ.1.2 (.num 0)}
  smul_mem π δ _ h := by
    refine ⟨fun e => h.1 (smul_left_cancel π e), ?_⟩
    change π • _ = Heap.single (π δ.1.2) (.num 0)
    rw [h.2, Heap.smul_single]
    rfl

end SSA.WitnessViews.Unlinked

namespace SSA.WitnessViews.Twins

open Ref Nom SSA.Std SepAlg RecordBasis RecordSaturation
open Cycle (Loc I)

def pairHeap (x y z : ℕ) : Heap ℕ :=
  (Heap.single y (.name x)).union (Heap.single z (.name x))

/-- Either owned cell can serve as the witness. Both store the argument. -/
def pairInput : Assn I [Loc, Loc] where
  sat δ := {w | ∃ z : ℕ, δ.2 ≠ δ.1.2 ∧ δ.2 ≠ z ∧ δ.1.2 ≠ z ∧ w = pairHeap δ.2 δ.1.2 z}
  smul_mem π δ _ h := by
    obtain ⟨z, a, b, c, rfl⟩ := h
    refine ⟨π z, fun h => a (π.injective h), fun h => b (π.injective h), fun h => c (π.injective h), ?_⟩
    change π • pairHeap _ _ _ = pairHeap (π δ.2) (π δ.1.2) (π z)
    simp only [pairHeap, Heap.smul_union, Heap.smul_single, Val.smul_name]

end SSA.WitnessViews.Twins
