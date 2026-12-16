module

import Silmaril.SSA.ConcurrentAudit.Thms
import Silmaril.SSA.HeapOwnership.Thms

/-! Public clients of the new proofs for Neel Krishnaswami's concurrent *ssa-v2*. -/

namespace SSA.ConcurrentAudit.Client

open Nom SepAlg Machine SSA.Std
open scoped ProdAlg

open ExecutionComparison.Choice in
example : M.TripleTotal (Tree.dagger Variant.body (.inl ())) {emp} (emptyPart Unit) ∧
    ¬ ∃ (I : ℕ → Set (Variant.State × W)) (k : ℕ), (Sum.inl (), emp) ∈ I k ∧
      ∀ x n, M.Triple (Variant.body x) {h | (x, h) ∈ I n}
        (sumPost (emptyPart Unit) {p | ∃ j, j < n ∧ p ∈ I j}) := by
  refine ⟨Variant.total _, ?_⟩
  rintro ⟨I, k, mem, dec⟩
  exact Variant.no_nat_variant I _ dec k mem

-- The cell is absent. No valid typing of a first exhale is asserted.
private noncomputable abbrev Q := ptF (0 : ℕ) (.num 1)

example :
    let take := (model ℕ).exhale .unit Q
    let give := (model ℕ).inhale .unit Q
    (model ℕ).Mt.AgreeNom {0} (take.bind fun _ => give.bind fun _ => take.bind fun _ => give)
      (take.bind fun _ => give) emp := by
  exact havoc_idem equivariant noInvent Heap.w1 Std.w2 (HeapOwnership.ptF_determinate ..)
    ((supp_ptF 0 (.num 1)).trans (by simp [Val.supp_num])) (by simp [NomSepAlg.supp_emp])

example {c d : Guess.T} {D : Finset ℕ} {h : Heap ℕ}
    (hc : Supports (↑D : Set ℕ) c) (hd : Supports (↑D : Set ℕ) d)
    (hs : ∀ (π : FinPerm ℕ) (φ : Guess.F) (p : Part ℕ (Heap ℕ) Guess.F),
      p ∈ (thr ℕ).sem φ → π • p ∈ (thr ℕ).sem (π • φ))
    (e : Pool.Equiv Guess.M (thr ℕ).sem D (Tree.thrF c) (Tree.thrF d)
      (h, (Guess.observer.part false).2)) :
    Guess.M.Agree c d {h} :=
  pool_fixed mt_equivariant mt_noInvent Heap.w1 hs hc hd e

-- A second copy of the occupied cell is an incompatible stationary frame.
example (a : Guess.S.Act) (k : Guess.S.R a → Guess.T) :
    let h := Heap.single (0 : ℕ) (.num 0)
    ¬ Guess.M.AEnds (NonblockingPaths.Op.stationary ℕ h) {0} (Tree.node a k) h .unit .unit := by
  dsimp only
  refine (incompatible_start (a := a) (k := k) ?_).2
  rintro ⟨_, j⟩
  exact Heap.not_mem_right j (mem_dom_single _ _) (mem_dom_single _ _)

open Observations in
example : (Seg.Obs.dagger (fun _ _ => True) (feedback 1) ()).inf = False :=
  propext ((feedback_inf 1).trans (by decide))

open Guess in
example : Pool.Ends M (thr ℕ).sem observer {0, 2} (one before emp) false (done 1) true ∧
    ¬ Pool.Ends M (thr ℕ).sem observer {0, 2} (one after emp) false (done 1) true ∧
    ¬ observer.Named {0, 2} :=
  ⟨ends_before, not_ends_after _, not_named⟩

open Ref DeterministicRule in
example (ε : (eff ℕ).E Release.Γ) :
    CValidRegT (unitExit (thr ℕ) Release.Γ) (Release.term ℕ) (Release.pre ℕ) ∧
    ¬ CDer (specs ℕ) (eff ℕ) (ax ℕ) (.reg .tot (unitExit (thr ℕ) Release.Γ)
      (Release.term ℕ) (Release.pre ℕ) ε) :=
  ⟨Release.valid ℕ, Release.not_typed ℕ ε .tot⟩

open Ref DeterministicRule in
example (b : Bool) :
    CDer (specs ℕ) (eff ℕ) (ax ℕ) (.eqReg b (unitExit (thr ℕ) [])
      (Fork.parallel ℕ) (Fork.serial ℕ) (Fork.pre ℕ)) ↔ b = true := by
  cases b
  · exact iff_of_false (Fork.no_inner ℕ) (by decide)
  · exact iff_of_true (Fork.outer ℕ) rfl

example : (∀ a, Ends.M.PersAct a) ∧ ¬ Ends.M.KeepsSeg Ends.sem Ends.M.psiDet Ends.gen :=
  ⟨fun a => (Ends.localAct a).persAct, Ends.not_keepsSeg⟩

open Witness in
example : envOnly ℕ (exit ℕ).wk (term ℕ).wk (pre ℕ) ∧
    ¬ envOnly ℕ (exit ℕ) (term ℕ) (pre ℕ).ex ∧
    Ref.CValidReg (exit ℕ) (term ℕ) (pre ℕ).ex :=
  ⟨visible ℕ, hidden ℕ, restored ℕ⟩

open Ordered in
example :
    Pool.Le I.Mt T.sem {0} source target input ∧
    I.Mt.SafeD T.sem post (fun _ => ∅) {0} source input ∧
    (∀ G b p, (b, p) ∈ post G → Pool.Le I.Mt T.sem G (suffix b) (suffix b) p) ∧
    ¬ Pool.Le I.Mt T.sem {0} (source.bind suffix) (target.bind suffix) input :=
  ⟨prefixes _, source_safe _, continuation, bind_fails _⟩

-- The same two prefixes with a safe continuation at either result.
open Ordered in
example (k : Bit → T.Tr Unit) (hk : FunSupports (↑({0} : Finset ℕ) : Set ℕ) k)
    (ret : ∀ G b p, 0 ∈ G → Pool.SafeRet I.Mt T.sem G (k b) p) :
    Pool.Le I.Mt T.sem {0} (source.bind k) (target.bind k) input := by
  have le := prefixes {0}
  exact bind_order Heap.w1 (Ref.Model.mt_persAct localAct Heap.w1) mt_equivariant mt_noInvent
    T.sem_smul (fun _ _ _ => Set.Subset.rfl) hk hk le le.safe le.safe'
    (fun G x p sub _ _ => Pool.LeS.refl (ret G x p (sub (by simp))))

end SSA.ConcurrentAudit.Client
