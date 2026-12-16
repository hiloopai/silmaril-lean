module

public import Silmaril.SSA.Refinement.DeterministicPools.Thms
public import Silmaril.SSA.PoolBisim.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Safety.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms

/-!
# The deterministic bound can be strict when the base program diverges

**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Thread/DetCounterDiv.lean`.
Lift his one-token example to the five-clause order. The base safety proof
adapts Silmaril's `PoolBisim` strict fork example to revised safety.
-/

public section

namespace SSA.Refinement.DeterministicPools.Proofs

open Nom SepAlg Machine Machine.DetCounter
open scoped ProdAlg

universe u

variable {A : Type u} [DecidableEq A] [Infinite A]

theorem strict_divergent (s : Finset A) :
    let p : Part A Machine.DetCounter.Tok PUnit := (.held, emp)
    let sem := fun _ : PUnit => (Set.univ : Set (Part A Machine.DetCounter.Tok PUnit))
    let Sp := fun _ : Finset A => (∅ : Set (Part A Machine.DetCounter.Tok PUnit))
    let b := Tree.thrF (𝔸 := A) (Fml := PUnit) freeBot
    (mach A).psiDet PUnit s freeBot p.1 ∧ (mach A).Diverges freeBot p.1 ∧
      Pool.LeR (mach A) sem Sp s ⊥ b p ∧ ¬ Pool.LeR (mach A) sem Sp s b ⊥ p := by
  intro p sem Sp b
  obtain ⟨hE, hI, hW, hM, support, hh, ref, _, det, _, ne⟩ := det_nb_false s s
  have bot : Supports (↑s : Set A) (⊥ : Tree sig.R PUnit) := fun π _ => Tree.smul_bot π
  have eqv (π : FinPerm A) (φ : PUnit) (r : Part A Machine.DetCounter.Tok PUnit)
      (_ : r ∈ sem φ) : π • r ∈ sem (π • φ) := Set.mem_univ _
  have hp : supp p ⊆ s := by simpa only [p, supp_prod, supp_emp, Finset.union_empty] using hh
  have lower : (mach A).SafeDRev sem (fun _ => Set.univ) Sp s (⊥ : Tree (thrSigF A PUnit sig).R PUnit) p :=
    safeD_botRev _ _ _ _
  have upper : (mach A).SafeDRev sem (fun _ => Set.univ) Sp s b p := by
    have hs := Tree.thrF_supports (𝔸 := A) (Fml := PUnit) support
    unfold b
    rw [freeBot, Tree.thrF_node] at hs ⊢
    apply safeD_baseRev hs
    intro g w hj
    obtain ⟨rfl, rfl⟩ := join_held hj
    refine ⟨Option.some_ne_none _, fun _ _ w' _ _ => ⟨w', join_emp w', ?_⟩⟩
    rw [Tree.thrF_bot]
    exact safeD_botRev _ _ _ _
  have cmp := TRef.thrF hE hI hW hp bot support (by rw [Tree.thrF_bot]; exact lower.toPinned)
    upper.toPinned ref
  rw [Tree.thrF_bot] at cmp
  have lo := lower.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
  have hi := upper.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
  refine ⟨det, Diverges.step freeBot_step ((mach A).diverges_bot), ?_, ?_⟩
  · have le : NoFault.LeS (mach A) sem Sp s ⊥ b p :=
      (NoFault.on_iff_of_avoids NoFault.avoids_bot).mpr
        ⟨NoFault.Domain.of_safe lower, NoFault.Domain.of_safe upper, (cmp.leS hW hM hE hI eqv).shows⟩
    obtain ⟨shows, stuck⟩ := (RunOrder.on_valid lo hi).mpr le
    exact ⟨lo, hi, shows, stuck⟩
  · intro rev
    apply ne
    have back := rev.shows
    rw [← Tree.thrF_bot] at back
    exact agreeNom_iff.mpr ⟨ref, back.refNom hW hE hI eqv none (Pool.stopOk_empty none)
      (fun _ e => nomatch e) support bot hh⟩

end SSA.Refinement.DeterministicPools.Proofs
