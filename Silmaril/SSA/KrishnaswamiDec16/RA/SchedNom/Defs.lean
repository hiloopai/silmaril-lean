module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Sched.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SchedNom.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The steps of the RA pool are equivariant

* `Views.smul_view`, `Views.smul_lock`, `Views.smul_setView`, `Views.smul_dropThr`,
  `Views.smul_setLock`, `Views.smul_dropLock`: the operations on the views of a state are
  equivariant.
* `St.tree_smul_node`: the tree of a thread of a permuted state, at a node.
* `RPoolStep.smul`, `RPoolFault.smul`: the steps and the faults of the RA pool over an equivariant
  machine are equivariant.
* `RPoolFaultsIn MR n`: a run of `n` steps reaches a fault.  `RPoolFaultsIn.avoid`: its first step
  may avoid any finite set of names.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
/-- The tree of a thread of a permuted state, at a node. -/
theorem St.tree_smul_node {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type} [Nominal 𝔸 X] {σ : St 𝔸 S X} {i : Thr 𝔸} {k : (thrSig 𝔸 S).Kind}
    {v : (thrSig 𝔸 S).Arg k} {κ : (thrSig 𝔸 S).Ret k → Tree (thrSig 𝔸 S).R X}
    (h : σ.tree i = some (Tree.node (⟨k, v⟩ : (thrSig 𝔸 S).Act) κ)) (π : FinPerm 𝔸) :
    (π • σ).tree (π • i) =
      some (Tree.node (⟨k, π • v⟩ : (thrSig 𝔸 S).Act) fun r => π • κ (π⁻¹ • r)) := by
  rw [St.smul_tree, h]
  exact congrArg some (Tree.smul_node_mk π k v κ)

/-- Names that are new for `x`, permuted, are new for `π • x`. -/
theorem disjoint_map_supp_smul {α : Type*} [Nominal 𝔸 α] {B : Finset 𝔸} {x : α}
    (h : Disjoint B (supp x)) (π : FinPerm 𝔸) :
    Disjoint (B.map π.toEmbedding) (supp (π • x)) :=
  Finset.disjoint_left.2 fun _ ha hs =>
    Finset.disjoint_left.1 h (FinPerm.mem_map.1 ha) (mem_supp_smul.1 hs)

/-- A name that is new for `x`, permuted, is new for `π • x`. -/
theorem not_mem_supp_smul {α : Type*} [Nominal 𝔸 α] {a : 𝔸} {x : α} (h : a ∉ supp x)
    (π : FinPerm 𝔸) : π a ∉ supp (π • x) := fun hs => by
  rw [mem_supp_smul, FinPerm.inv_apply_self] at hs
  exact h hs

namespace RAV

namespace Views

variable (π : FinPerm 𝔸) (𝒱 : Views 𝔸)

theorem smul_eq : π • 𝒱 = mk (π • 𝒱.main) (π • 𝒱.thr) (π • 𝒱.lk) := rfl

end Views

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {X : Type} [Nominal 𝔸 X]

/-! ## Runs that fault, with the number of their steps -/

variable (MR) in
/-- Some run of the RA pool of `n` steps reaches a configuration that faults. -/
def RPoolFaultsIn : ℕ → St 𝔸 S X × Views 𝔸 → Mem → Prop
  | 0, c, m => RPoolFault MR c m
  | n + 1, c, m => ∃ B c' m', RPoolStep MR c m B c' m' ∧ RPoolFaultsIn n c' m'

end RAV

end SSA
