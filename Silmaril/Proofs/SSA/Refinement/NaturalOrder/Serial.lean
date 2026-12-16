module

public import Silmaril.SSA.Refinement.NaturalOrder.Counter
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Simulation
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Support
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Sufficient

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Pool
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

variable {σ τ : Config A} {a i j t : A} {k k' : Count A} {u v : ℕ}
  {g z : Resources A} {B N : Finset A}

theorem serial_safe (hl : l ∈ D) :
    (M).SafeDRev sem (fun _ => {(.num 2, part l (.num 2))}) (fun _ => ∅)
      D (serial l) (part l (.num 0)) := by
  refine safe_write ?_ fun _ _ => Machine.safeD_retRev (fun π _ => Tree.smul_ret π _) rfl
  intro π h
  rw [smul_write, h l hl, Tree.smul_ret]
  rfl

theorem equiv_serial (hl : l ∈ D) :
    EquivSRev M sem (fun _ => ∅) D (wide l) (serial l) (part l (.num 0)) := by
  have hs := safe hl
  have ht := (serial_safe hl).weaken (Finset.Subset.refl D)
    (fun _ _ _ => Set.subset_univ _) (fun _ _ _ => Set.Subset.rfl)
  refine ⟨⟨hs, ht, showsLeS_iff.mpr ?_⟩, ⟨ht, hs, showsLeS_iff.mpr ?_⟩⟩
  · intro E _ K q t T o hd he _ hf
    exact compare .start .write (he.known (hs.supports.mono hd)) (he.known (ht.supports.mono hd))
      (fits_one_iff.mp hf)
  · intro E _ K q t T o hd he _ hf
    exact compare .write .start (he.known (ht.supports.mono hd)) (he.known (hs.supports.mono hd))
      (fits_one_iff.mp hf)

end SSA.Refinement.NaturalOrder.N8.Proofs
