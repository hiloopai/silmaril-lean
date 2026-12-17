module

public import Silmaril.SSA.DeterministicThrough.Defs
public import Silmaril.SSA.Refinement.DeterministicPools.Through.Thms
import Silmaril.SSA.Krishnaswami.Par.Nest.Thms

/-! The base case of Neel Krishnaswami's §7.14 (T1), for both predicates. -/

public section

universe u

namespace SSA.Pool.DeterministicThroughProofs

open Nom SepAlg Refinement
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}
  (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable (hi : M.NoInvent) {b : Tree S.R X}

include hw he hs hi

/-- Only the terminating branch needs progress. A single outcome on the owned world
and persistence along the tree suffice when an exit implies totality on runs. -/
theorem through_of_exit_total (acts : Machine.Acts M.PersAct b)
    (hb : Supports (↑D : Set A) b) (one : M.OneOut b p.1)
    (progress : ∀ K, D ⊆ K → (∃ B x w, M.Exits b p.1 B x w) →
      NoFault.RunTotal M sem Set.univ (fun _ => ∅) K b.thrF p) :
    DetThru M sem D b.thrF p ∧ DetThruDone M sem D b.thrF p := by
  have thru : DetThru M sem D b.thrF p := by
    intro E _ K q t T o sub st fit L σ run empty
    have exit := DeterministicPools.exit_of_interaction hw acts hi hs (st := st)
      (hb.mono sub) one.1 fit ⟨empty, L, run.reach⟩
    exact DeterministicPools.shown_of_solo hw acts he hi hs (hb.mono sub) one
      (progress K sub exit) st fit run empty
  refine ⟨thru, fun E _ K q t T o sub st fit => ⟨?_, ?_⟩⟩
  · rintro ⟨σ, q', endRun⟩
    have exit := DeterministicPools.exit_of_interaction hw acts hi hs (hb.mono sub) one.1 st fit endRun
    exact DeterministicPools.clean_of_total (progress K sub exit) st fit
  · exact fun L z r run => thru E K q t T o sub st fit L _ run rfl

theorem both_thrF (acts : Machine.Acts M.PersAct b) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1}) :
    DetThru M sem D b.thrF p ∧ DetThruDone M sem D b.thrF p := by
  have one := det _ rfl _ _ (join_emp p.1)
  refine through_of_exit_total hw he hs hi acts hb one ?_
  rintro K sub ⟨_, _, _, exit⟩
  exact DeterministicPools.total_of_progress hw acts h0 (hb.mono sub) one.1 (one.of_exit exit).1

theorem both_ret {x : X} (hx : Supports (↑D : Set A) x) :
    DetThru M sem D (Tree.ret x) p ∧ DetThruDone M sem D (Tree.ret x) p := by
  have hb : Supports (↑D : Set A) (Tree.ret x : Tree S.R X) := Tree.supports_ret_iff.mpr hx
  have one := Machine.psiDet_iff.mp (M.psiDet_ret D x p.1) _ _ (join_emp p.1)
  have h := through_of_exit_total hw he hs hi (Machine.Acts.ret _ x) hb one (p := p)
    fun K sub _ => DeterministicPools.total_of_local hw (Machine.Acts.ret _ x)
      (hb.mono sub) one.1 M.not_blocked_ret' M.not_diverges_ret
  rwa [Tree.thrF_ret] at h

end SSA.Pool.DeterministicThroughProofs
