module

import Silmaril.SSA.TotalRuns.Thms
import Silmaril.SSA.RunCong.Closed.Examples.Thms
import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms

/-! Clients of P1 and P2 in Neel Krishnaswami's proposal for total runs.
The fork and join are from the public N6 example. -/

namespace SSA.TotalRuns.Client
open Nom SepAlg Pool Refinement.NaturalOrder.N6
open scoped Pointwise ProdAlg

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 ℕ)
local notation "Cell" => Part ℕ (Heap ℕ) (Std.Fml ℕ)
local instance : SepAlg (Tok ℕ (Std.Fml ℕ)) := NomSepAlg.toSepAlg ℕ

/-- The total scheduler triple guarantees a returned zero cell under any
frame. Even threadwise partial safety fails for every postcondition. -/
theorem joined (l : ℕ) {D : Finset ℕ}
    {Q : Finset ℕ → Set (PUnit × Cell)} {Sp : Finset ℕ → Set Cell} :
    (M).withSched.TripleTotal (run (St.init (program l).forget)) {Heap.single l (.num 0)}
      (Machine.plus ({(PUnit.unit, (Heap.single l (.num 0), emp))} : Set (PUnit × Cell))) ∧
    ¬ (M).SafeDRev Std.Fml.sem Q Sp D (program l) (Heap.single l (.num 0), emp) := by
  refine ⟨?_, not_safe⟩
  let x : PUnit × Cell := (.unit, Heap.single l (.num 0), emp)
  have hs : Supports (↑(supp x : Finset ℕ) : Set ℕ) ({x} : Set (PUnit × Cell)) := by
    intro π hπ
    simp [Set.smul_set_singleton, supp_supports x π hπ]
  apply closed (sem := Std.Fml.sem) (lvl := fun _ => 0) Std.mt_equivariantD16
    Std.mt_noInventD16 Heap.w1 Designated.SC.Std.mt_not_blocked hs
  rintro _ rfl
  refine ⟨{l}, Tree.ret .unit, {l}, (RunCong.Closed.Examples.n6_equiv (by simp)).1, ?_, ?_⟩
  · simp [Heap.supp_single, Val.supp_num]
  · exact Machine.safeDTot_retRev (Tree.supports_ret_iff.mpr (by intro π hπ; rfl)) ⟨rfl, fun _ => rfl⟩

local instance : SepAlg Cell := NomSepAlg.toSepAlg ℕ
noncomputable section

private def watcher : Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) PUnit where
  Q := PUnit
  part := fun _ => emp
  move := fun _ B N l b _ => B = ∅ ∧ N = ∅ ∧ l = .quiet ∧ b = true

private abbrev pool := Pool.sys M Std.Fml.sem watcher
private abbrev tree : Tree (thrSigF ℕ (Std.Fml ℕ) (Std.modelD16 ℕ).sig).R PUnit := Tree.ret .unit
private abbrev initial := (({0} : Finset ℕ), Cfg.one Tbl.nil 0 tree (emp : Cell) none, (PUnit.unit : watcher.Q))

/-- The observer can keep making marked moves without scheduling even an immediate return. -/
private theorem spinning :
    FiniteSteps pool initial ∧ pool.move initial true initial ∧
      ¬ pool.step initial initial ∧ pool.Inf initial := by
  have ht : (M).SafeDTotRev True Std.Fml.sem (fun _ => 0) (retPost True Set.univ)
      (fun _ _ => ∅) ∅ tree (emp : Cell) ⊤ ∅ :=
    Machine.safeDTot_retRev (Tree.supports_ret_iff.mpr (by intro π hπ; rfl))
      ⟨Set.mem_univ _, fun _ => rfl⟩
  have hf : FiniteSteps pool initial :=
    finiteSteps (E := watcher) (D' := {0}) ht (by simp) Tbl.nil 0 none .unit
  have fit : FitsAt Std.Fml.sem initial.2.1 (watcher.part .unit) (emp : Cell) :=
    fitsAt_closed (join_emp (emp : Cell))
  have move : pool.move initial true initial := by
    have m := EMove.mk (D := ({0} : Finset ℕ)) (part := watcher.part)
      (mv := fun q B N l q' => watcher.move q B N l true q')
      (q := .unit) (q' := .unit) (l := .quiet) (B := ∅) (N := ∅) fit
      ⟨rfl, rfl, rfl, rfl⟩ (Move.quiet rfl) ⟨_, fit⟩ (Finset.disjoint_empty_left _)
    have hempty : (emp : Cell).1 = (emp : Heap ℕ) := rfl
    rw [hempty, supp_emp, Finset.union_empty, Finset.union_empty] at m
    exact m
  obtain ⟨n, hn⟩ := eventually_moves (f := fun _ => initial) hf
    (fun _ => Or.inr ⟨true, move⟩)
  refine ⟨hf, move, hn n le_rfl, (· = initial), rfl, ?_⟩
  rintro _ rfl
  exact ⟨initial, initial, .refl _, move, rfl⟩
end

end SSA.TotalRuns.Client
