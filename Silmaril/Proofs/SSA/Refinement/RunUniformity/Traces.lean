module

public import Silmaril.SSA.Refinement.RunUniformity.Budget.Thms
public import Silmaril.SSA.LocalDivergence.Orbits.Thms
public import Silmaril.SSA.PoolTraces.Thms
public import Silmaril.Proofs.SSA.Refinement.RunUniformity.Moves
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-!
# Finite branching of named schedule tests

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.PoolTraces.MarkBudget

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A]

variable [Infinite A] {S : ActSig.{u}} {W F X : Type u} [NomSepAlg A W] [Nominal A F]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F X}
  [MulAction (FinPerm A) E.Q] {D G : Finset A} {σ : Cfg A S W F X} {q : E.Q}

variable (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (f : F) (p : Part A W F), p ∈ sem f → π • p ∈ sem (π • f))
  (hf : LocalDivergence.FiniteBranching M sem X)

open Sys.MarkBudget (FiniteReps Bounded)

namespace Proofs

private theorem fixes_start (k : Known E D σ q) {π : FinPerm A} (h : ∀ a ∈ D, π a = a) :
    stSmul π (D, σ, q) = (D, σ, q) := by
  exact Prod.ext (FinPerm.map_eq_of_fixes h) (Prod.ext (k.pool π h) (k.state π h))

include he hs hf in
private theorem step_reps (k : Known E D σ q) (g : Good M sem D σ (E.part q)) :
    FiniteReps (sys M sem E) ((sys M sem E).step (D, σ, q)) := by
  classical
  obtain ⟨s, cover⟩ := hf D σ (E.part q) g k.pool (k.env.supp_part (Finset.Subset.refl _) k.state)
  refine ⟨s.image (fun v => (v.1, v.2, q)), fun v h => ?_⟩
  cases h with
  | @mk _ _ σ' _ t B N z fit step fresh =>
    have sub := (k.supp_whole fit).trans (Finset.subset_union_left (s₂ := N))
    have e : D ∪ N ∪ supp z.1 = D ∪ N := Finset.union_eq_left.mpr sub
    obtain ⟨π, fix, mem⟩ := cover t B N σ' step (fresh.mono_right Finset.subset_union_left)
    have sim := sys_smul he hs k.env fix
    obtain ⟨y, edge, rfl⟩ := sim.step _ _ _ (fixes_start k fix).symm (EStep.mk fit step fresh)
    refine ⟨_, ?_, edge, _, sim, rfl⟩
    rw [e]
    exact Finset.mem_image.mpr ⟨_, mem, Prod.ext rfl (Prod.ext rfl (k.state π fix).symm)⟩

variable {more : Tail E} {v : Cursor E}

include he hs in
private theorem move_reps (k : Known (along G more) D σ v) (b : Bool) :
    let U := sys M sem (along G more)
    FiniteReps U (U.move (D, σ, v) b) := by
  classical
  obtain ⟨s, cover⟩ := read_finite k.env k.state
  let pool := fun (z : Finset A × MvLbl A W F X × Cursor E) => (D ∪ z.1, afterMove σ z.2.1, z.2.2)
  refine ⟨s.image pool, fun u h => ?_⟩
  have m := h
  cases h with
  | @mk _ _ σ' _ v' B N l z fit read act _ _ =>
    have sub := (k.supp_whole fit).trans (Finset.subset_union_left (s₂ := N))
    have e : D ∪ N ∪ supp z.1 = D ∪ N := Finset.union_eq_left.mpr sub
    obtain ⟨π, fix, mem⟩ := cover B N l b v' read
    have sim := sys_smul he hs k.env fix
    have same : (sys M sem (along G more)).move (D, σ, v) b (stSmul π (D ∪ N ∪ supp z.1, σ', v')) := by
      have r := EMove.smul hs π (k.env.part π fix)
        (fun a B N l a' h => k.env.move π fix a B N l b a' h) m
      rw [fixes_start k fix] at r
      exact r
    have move := after_move (act.smul hs π)
    rw [k.pool π fix] at move
    refine ⟨_, Finset.mem_image.mpr ⟨_, mem, ?_⟩, same, _, sim, rfl⟩
    dsimp only [pool, stSmul]
    rw [e, Finset.map_union, FinPerm.map_eq_of_fixes fix, move]
    rfl

private theorem combine {Z : Type*} {U : Sys Z} {x : Z} (s : FiniteReps U (U.step x))
    (m : ∀ b, FiniteReps U (U.move x b)) : FiniteReps U (U.tr x) := by
  classical
  obtain ⟨F, f⟩ := s
  choose A a using m
  refine ⟨F ∪ Finset.univ.biUnion A, fun y h => ?_⟩
  rcases h with e | ⟨b, e⟩
  · obtain ⟨v, hv, edge, r⟩ := f _ e
    exact ⟨v, Finset.mem_union_left _ hv, .inl edge, r⟩
  · obtain ⟨v, hv, edge, r⟩ := a b _ e
    exact ⟨v, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hv⟩), .inr ⟨b, edge⟩, r⟩

include he hs hf in
theorem trace_reps (k : Known (along G more) D σ v) (g : Good M sem D σ (E.part v.state)) :
    let U := sys M sem (along G more)
    FiniteReps U (U.tr (D, σ, v)) ∧ FiniteReps U (U.move (D, σ, v) true) := by
  exact ⟨combine (step_reps he hs hf k g) (move_reps he hs k), move_reps he hs k true⟩

include he hs hf in
theorem trace_iff (hw : NomSepAlg.W1 A W) (k : Known (along G more) D σ v)
    (g : Good M sem D σ (E.part v.state)) :
    Infs M sem (along G more) D σ v ↔ Bounded (sys M sem (along G more)) (D, σ, v) := by
  apply Sys.MarkBudget.inf_iff_bounded
  rintro ⟨_, _, _⟩ r
  exact trace_reps he hs hf (Known.reach hw r k) (Good.reach r g)

end Proofs

end SSA.Pool.PoolTraces.MarkBudget
