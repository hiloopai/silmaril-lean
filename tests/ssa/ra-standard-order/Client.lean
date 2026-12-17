module

import Silmaril.SSA.RAStandardOrder.Thms
import Silmaril.SSA.Refinement.ClosedOverPlus.Context.Defs
import Silmaril.SSA.RunCong.Closed.Examples.Thms

/-! Neel Krishnaswami's (G1) on the standard release–acquire heap. -/

namespace SSA.RAStandardOrder.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std
open RunEffects.TotalInvariant Nom SepAlg
open Refinement.ClosedOverPlus (closed)
open scoped ProdAlg

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
local notation "R" => RAV.overT ℕ

-- The derivable total typing and the two sides of the outer equation.
example : (CJudg.reg (𝓔 := eff ℕ) .tot post parallel pre initialFx).RSafe R :=
  rsafe R typed

example : (CJudg.eqReg (𝓔 := eff ℕ) true post parallel serial pre).RSafe R ∧
    CtxEq R T.sem (regTy post pre) ∅ (regFill parallel) (regFill serial) :=
  ⟨rsafe R equation, regionEq R equation⟩

-- Ask for the original zero cell instead of the child's wider contract.
private theorem stronger :
    CtxEq R T.sem (regTy target start) ∅ (regFill parallel) (regFill serial) := by
  have sub : ∀ γ, start.sat γ ⊆ pre.sat γ := by
    rintro γ p ⟨q, _, h, rfl, j⟩
    rw [join_func j (join_emp q)]
    exact h.1
  exact (regionEq_at_iff R mt_not_blocked (RunEffects.Judgment.standard equation) sub).mpr
    partialInvariant.1

-- Threadwise safety also tests a join handing back a cell containing one.
private theorem excluded :
    ¬ Refinement.ClosedOverPlus.CtxEq R T.sem (regTy target start) ∅ (regFill parallel) (regFill serial) := by
  intro e
  apply not_threadwise
  intro γ q hq D hg hp
  have hs : supp (γ, q.2) ⊆ D := by simpa only [supp_prod, Obs.supp_eq, Finset.union_empty] using hg
  exact e.1.2 .unit (γ, q.2) D q.1 (Finset.empty_subset D) hs hp hq

private noncomputable abbrev invoke (l : ℕ) (f : Pool.Fill ℕ (model ℕ).sig T.Fml (regHoles (model ℕ) Γ K)) :
    T.Tr ((model ℕ).lab K) :=
  f PUnit.unit ((.unit, l), .obs ⊤ ∅)

-- Compute the full outcome set, including the possible-deadlock tag.
private theorem observed (l : ℕ) {V : RA.View ℕ} {m : RAV.Mem ℕ}
    (hc : (R).CurAt V (Heap.single l (.num 0)) m) :
    closed R (parallel.den (.unit, l)) V m = some {some (some (Res.mk ∅ ((), (R).erase m)))} := by
  let arg : (model ℕ).env Γ × Obs := ((.unit, l), .obs ⊤ ∅)
  let D : Finset ℕ := supp arg ∪ supp (RunEffects.TotalInvariant.cell l 0)
  have ctx : Pool.HoledRuns (model ℕ).Mt T.sem (regTy target start) (invoke l)
      (fun _ => Set.univ) (fun _ => ∅) D (RunEffects.TotalInvariant.cell l 0) :=
    .hole (join_emp _) (admits l) Finset.subset_union_left Finset.subset_union_right
      (fun _ => Set.subset_univ _)
  have eq := stronger.closed ctx (Finset.empty_subset D) hc
  have sc := (holed R T.sem_smul stronger.1.right ctx (Finset.empty_subset D) hc).2
  have ret : serial.den (.unit, l) = Tree.ret () := by
    rw [serial, den_seq_wk]
    exact Tree.ret_bind _ _
  change closed R (parallel.den (.unit, l)) V m = closed R (serial.den (.unit, l)) V m at eq
  change closed R (serial.den (.unit, l)) V m =
    (model ℕ).Mt.withSched.outPlus (run (St.init (serial.den (.unit, l)).forget)) ((R).erase m) at sc
  rw [eq, sc, ret]
  -- Reuse the singleton result for immediate return established by the N6 comparison.
  obtain ⟨_, frame⟩ := hc.sub_erase
  have cmp := RunCong.Closed.Examples.n6_equiv (Finset.mem_singleton_self l)
  exact (cmp.outPlus_closed_runs (R).sc_equivariant (R).sc_noInvent mt_not_blocked (join_comm frame)).1.symm.trans
    (RunCong.Closed.Examples.n6_outPlus (join_comm frame))

example (l : ℕ) :
    let h := Heap.single l (Val.num 0)
    closed R (parallel.den (.unit, l)) ((R).vlift h) ((R).lift h) = some {some (some (Res.mk ∅ ((), h)))} := by
  intro h
  have cur := (R).cur_lift h
  have hc := (R).curAt_of_whole cur (Sub.of_join_left (join_emp ((R).erase ((R).lift h))))
  rw [(R).erase_lift] at hc
  rw [observed l hc, (R).erase_lift]

-- A label projection may be substituted with no restriction on its inputs.
open RunEffects.Judgment.Label (ty fill)

example (b : Bool) (L : LTyR T.parts Γ K) :
    CtxEq R T.sem (ty L L) ∅ (fill (CTm.fst (.pair .stoup .stoup) : CTm T Γ (Comp.all Γ) K (.lab K)))
      (fill (CTm.stoup (ξ := Comp.all Γ))) := by
  have h : Der (.lab .part L (CTm.stoup (ξ := Comp.all Γ)) L) := .stoup trivial .part
  exact labelEq R (b := b) (.andBeta1 trivial (.fst trivial .part (.pair trivial .part h h)) h)

end SSA.RAStandardOrder.Example
