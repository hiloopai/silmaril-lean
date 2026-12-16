module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Steps

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

public section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Machine NaturalOrder.Proofs
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

variable (π : FinPerm A) (l a : A) (R : Std.Fml A)

omit [DecidableEq A] [Infinite A] in
theorem smul_next (v : Val A) : π • next v = next (π • v) := by cases v <;> rfl

theorem smul_deposit : π • deposit a = deposit (π a) := by
  unfold deposit Pool.releaseN Pool.stopN
  erw [Tree.smul_node, Tree.smul_node, Tree.smul_bot]
  rfl

theorem smul_write (v : Val A) (r : Code A) :
    π • write l v r = write (π l) (π • v) (π • r) := by
  unfold write
  erw [Tree.smul_node]
  rfl

theorem smul_read (k k' : Val A → Code A) (h : ∀ v, π • k v = k' (π • v)) :
    π • read l k = read (π l) k' := by
  unfold read
  erw [Tree.smul_node_mk (S := Tsig)]
  congr 1
  funext v
  change Val A at v
  change π • k (π⁻¹ • v) = k' v
  rw [h, smul_inv_smul]

theorem smul_inc : π • increment l a = increment (π l) (π a) := by
  unfold increment Pool.acquireN
  erw [Tree.smul_node]
  have eq := smul_read π l (fun v => write l (next v) (deposit a))
    (fun v => write (π l) (next v) (deposit (π a))) fun v => by
      rw [smul_write, smul_next, smul_deposit]
  rw [eq]
  rfl

theorem smul_finish : π • finish l a = finish (π l) (π a) := by
  unfold finish Pool.destroyN
  erw [Tree.smul_node, smul_read π l Tree.ret Tree.ret (Tree.smul_ret π)]
  rfl

theorem smul_join (r : Code A) : π • Pool.joinN a r = Pool.joinN (π a) (π • r) := by
  unfold Pool.joinN
  erw [Tree.smul_node]
  rfl

theorem smul_spawn (k k' : A → Code A) (h : ∀ t, π • k t = k' (π t)) :
    π • spawn l a R k = spawn (π l) (π a) (π • R) k' := by
  unfold spawn
  erw [Tree.smul_node_mk (S := Tsig)]
  congr 1
  funext z
  cases z with
  | inl t =>
    change π • k (π⁻¹ t) = k' t
    rw [h]
    simp
  | inr _ => exact smul_inc π l a

theorem smul_parallel : π • parallel l a R = parallel (π l) (π a) (π • R) := by
  refine smul_spawn π l a R _ _ fun t => smul_spawn π l a R _ _ fun u => ?_
  rw [smul_join, smul_join, smul_finish]

theorem support_program {l : A} {R : Std.Fml A} (hl : l ∈ D) (hR : Supports (↑D : Set A) R) :
    Supports (↑D : Set A) (program l R) := by
  refine Pool.supports_node_fun ?_ ?_ (Finset.Subset.refl D)
  · exact fun π hπ => congrArg (fun F => (⟨.inr .newlock, F⟩ : (Tsig).Act)) (hR π hπ)
  · intro π hπ a
    change A at a
    change π • parallel l a R = parallel l (π a) R
    rw [smul_parallel, hπ l hl, hR π hπ]

end SSA.Refinement.NaturalOrder.N8.Proofs
