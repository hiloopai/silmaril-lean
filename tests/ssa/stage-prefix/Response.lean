module

import Silmaril.SSA.StagePrefix.Thms
import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwdStart.Thms
import all tests.ssa.«stage-prefix».Heap
import all tests.ssa.«stage-link».Suffix
import all tests.ssa.«stage-link».Binding
import all tests.ssa.«stage-link».Boundary

/-! A marked move with feedback pending in Neel Krishnaswami's split
relation. Both round outboxes retain the key. The response has empty tail. -/

namespace SSA.Pool.StagePrefix.Example

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding
open scoped ProdAlg
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

abbrev go := SSA.Vc314fd3e.SC.Pool.Env.goOn M Std.Fml.sem E F (Tree.go repeatRound)
abbrev real := beside (E := E) shut

theorem related : SSA.Vf590ad4c.SC.Pool.FwdAt M Std.Fml.sem E Heap.dom ∅
    (StageLink.Rs ∅ J StageLink.Binding.body read) F (Sum.map id id) (Tree.go repeatRound)
    1 [] ⟨∅⟩ StageLink.Binding.before real initial := by
  have part : (emp : R) = lib.part old := (SSA.SC.Pool.stripTok_empty _).symm
  have h := laws.back
  have map : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) repeatRound := fun π _ _ => Tree.smul_ret π _
  have libN := SSA.SC.Pool.Env.Named.liberal h.w1 h.pers h.equiv h.noInv h.semEq h.named laws.fEq
  have named : go.Named ∅ :=
    Env.Named.resume h.w1 h.pers h.equiv h.noInv h.semEq map.resume subset_rfl libN (fun _ _ _ h => h)
  have known : Known go D pending (old.pool, emp, old) := by
    obtain ⟨hp, he, ho, _⟩ := LzSt.supports_iff.mp (supports_lzOf pre.known.state)
    exact ⟨named.mono (Finset.empty_subset _), knownPool, fun π hπ =>
      Prod.ext (hp π hπ) (Prod.ext (he π hπ) (ho π hπ))⟩
  have round : RoundPool (Sum.map id id) pending pending := by
    refine ⟨fun _ => rfl, fun i => ?_, rfl, rfl⟩
    generalize pending.out.val i = v
    rcases v with _ | ⟨z, p⟩
    · rfl
    · cases z <;> rfl
  exact SSA.Vf590ad4c.SC.Pool.fwdStartOk E Heap.dom ∅ _ F _ _ D pending pending emp old D
    round rfl pre pre.known pre.libConf pre.tkFree pre.gFree (Finset.disjoint_empty_right _)
    (fun _ _ => Finset.disjoint_empty_right _) (Finset.empty_subset _) ⟨_, fit⟩ part known

theorem response : (sys M Std.Fml.sem H).move shut true ready := by
  have r : (sys M Std.Fml.sem go).move real true real :=
    (move (Tree.go repeatRound) (show AtStart (E := E) shut from rfl) (tick false)).2.1
  have entry : (sys M Std.Fml.sem (go.gate (fun _ => False))).move
      (flagged real false) true (flagged real (false || true)) :=
    gate_move_iff.mpr ⟨r, .inr (.inr (fun _ _ _ hv => FMap.mem_dom_iff.mpr ⟨_, hv⟩))⟩
  exact (gate_response related.toFwdAtW related.toFwdAtW (fun _ _ _ => rfl) entry quiet .refl).1

end
end SSA.Pool.StagePrefix.Example
