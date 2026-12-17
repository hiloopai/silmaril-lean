module

import Silmaril.SSA.RunEffects.Thms
import Silmaril.SSA.Refinement.DeterministicPools.Allocation.Thms
import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
import Silmaril.SSA.Refinement.DeterministicPools.Sharpness.Thms

/-! Independent clients of Neel Krishnaswami's decision 71.
See `docs/ssa/ssa-v2/run-effects.md`. -/

namespace SSA.RunEffects

open Nom Pool
open scoped ProdAlg

open Example in
example : Reg .part (after (A := ℕ) 1 one_pos (le_refl 1)) takeLock
    (before 1 one_pos (le_refl 1)) Fx.nbOnly :=
  whole

open Example SSA.Std in
example : Reg .part (after (A := ℕ) (1/2) half_pos' half_le_one) takeLock
    (before (1/2) half_pos' half_le_one) Fx.none ∧
    ¬ Reg .part (after (A := ℕ) (1/2) half_pos' half_le_one) takeLock
      (before (1/2) half_pos' half_le_one) Fx.nbOnly :=
  ⟨(half_iff _).mpr Fx.not_has_none, fun h => (half_iff _).mp h .nb trivial⟩

open Example in
example (x : ℚ) (hx : 0 < x) (hu : x ≤ 1) :
    Reg .part (after (A := ℕ) x hx hu) takeLock (before x hx hu) Fx.nbOnly ↔ x = 1 :=
  nb_iff x hx hu

-- Carry an independently typed label across a read-only prefix and then
-- replace the whole region by a refinement. No lower typing derivation.
open Designated Designated.Ref Designated.SC.Std in
example {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr ℕ).parts Γ l} {N : LTyR (thr ℕ).parts Γ k} {P : CAssn (thr ℕ) Γ}
    {t : CTm (thr ℕ) Γ ξ l (.lab k)} {r : CTm (thr ℕ) Γ ξ k .reg}
    {s : CTm (thr ℕ) Γ ξ l .reg} (ht : Lab .part L t N) (hr : Reg .part N r P Fx.one)
    (le : RegLe s (.slet t r) P) : Reg .part L s P Fx.one :=
  Reg.sub Heap.w1 le (Reg.slet_ro SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    SSA.Std.localActD16 ht hr trivial)

-- Fresh allocation is deterministic modulo binding. No fixed address
-- is required, and the lower tree may contain thread operations.
open SSA.Std Refinement in
example (v : Val ℕ) (D : Finset ℕ) (hv : supp v ⊆ D)
    (p : Part ℕ (Heap ℕ) PUnit) (c : Tree (thrSigF ℕ PUnit (asig ℕ)).R ℕ) :
    let b := Tree.op (⟨SEOp.alloc, v⟩ : (asig ℕ).Act)
    let sem := fun _ : PUnit => (Set.univ : Set (Part ℕ (Heap ℕ) PUnit))
    LeRet (mach ℕ) sem D c b.thrF p →
      Det (mach ℕ) sem (fun _ => ∅) D c p ∧ EquivRet (mach ℕ) sem D c b.thrF p := by
  intro b sem le
  obtain ⟨det, _, tot⟩ := DeterministicPools.allocation (sem := sem) (Sp := fun _ => ∅) (p := p) hv
  have upper : Det (mach ℕ) sem (fun _ => ∅) D b.thrF p :=
    Det.base Heap.w1 (fun _ _ _ _ => Set.mem_univ _) (DeterministicPools.supports_base le.valid'.sup)
      (Machine.Acts.mono (fun a _ => (localAct a).persAct) (Machine.acts_true _)) det
  exact ⟨Det.lower le upper, Det.rigid Heap.w1 equivariant noInvent (fun a => (localAct a).persAct)
    (fun a _ e => Set.not_nonempty_empty (step_nonempty a e)) (fun _ _ _ _ => Set.mem_univ _)
    upper tot le⟩

-- A divergent upper term can satisfy Det without forcing reversal.
open Machine.DetCounter in
example {A : Type} [DecidableEq A] [Infinite A] (D : Finset A) :
    let p : Part A Machine.DetCounter.Tok PUnit := (.held, SepAlg.emp)
    let sem := fun _ : PUnit => (Set.univ : Set (Part A Machine.DetCounter.Tok PUnit))
    let b := Tree.thrF (𝔸 := A) (Fml := PUnit) freeBot
    Det (mach A) sem (fun _ => ∅) D b p ∧ LeRet (mach A) sem D ⊥ b p ∧
      ¬ LeRet (mach A) sem D b ⊥ p := by
  obtain ⟨det, _, le, ne⟩ := Refinement.DeterministicPools.strict_divergent D
  exact ⟨⟨_, Refinement.DeterministicPools.supports_base le.valid'.sup, det, .refl le.valid'⟩, le, ne⟩

end SSA.RunEffects
