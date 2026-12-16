module

public import Silmaril.SSA.Refinement.NaturalOrder.Counter
public import Silmaril.SSA.Refinement.NoFault.Validity.Thms
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Simulation
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Count
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Support
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Sufficient

/-! Neel Krishnaswami, *ssa-v2*, concurrent invariant safety §1.3, N8.
Combine the simulations with invariant safety, then exclude joint deadlock. -/

public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Pool
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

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

private theorem stage_total {c : Code A} {n : ℕ}
    (h : ∀ T t o, Stage T l t o (Cfg.one T t c (part l (.num 0)) o) n) :
    NoFault.RunTotal M sem Set.univ Sp D c (part l (.num 0)) := by
  intro E _ K q t T o _ _ _ _ hf q'
  constructor
  · rintro ⟨_, _, hr, dv⟩
    exact (progress (h T t o) hf hr).1 dv
  · rintro ⟨_, _, hr, live, _, disabled⟩
    obtain ⟨_, st⟩ := (progress (h T t o) hf hr).2 live
    exact disabled _ (.inl st)

theorem total :
    NoFault.RunTotal M sem Set.univ Sp D (wide l) (part l (.num 0)) ∧
      NoFault.RunTotal M sem Set.univ Sp D (serial l) (part l (.num 0)) :=
  ⟨stage_total fun _ _ _ => .start, stage_total fun _ _ _ => .write⟩

open Observations

private theorem joint {c d : Code A} (hle : LeSRev M sem Sp D c d (part l (.num 0)))
    (ht : NoFault.RunTotal M sem Set.univ Sp D c (part l (.num 0))) :
    Order M sem {dead} Sp D c d (part l (.num 0)) := by
  refine ⟨hle, ?_⟩
  rintro E _ K q t T o hd he ho hf _ rfl q' h
  exact ((ht E K q t T o trivial hd he ho hf q').2 h).elim

theorem joint_serial (hl : l ∈ D) :
    Order M sem {dead} (fun _ => ∅) D (wide l) (serial l) (part l (.num 0)) ∧
      Order M sem {dead} (fun _ => ∅) D (serial l) (wide l) (part l (.num 0)) :=
  ⟨joint (equiv_serial hl).1 total.1, joint (equiv_serial hl).2 total.2⟩

end SSA.Refinement.NaturalOrder.N8.Proofs
