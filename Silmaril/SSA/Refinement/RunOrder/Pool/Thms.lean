module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
public import Silmaril.SSA.Refinement.RunOrder.Thms
public import Silmaril.SSA.Refinement.RunOrder.ChildStops.Thms
public import Silmaril.SSA.Refinement.Reorder.Structural.Thms

/-!
# SC refinement on runs and on the fault-free domain

Neel Krishnaswami, *ssa-v2*, concurrent refinement §4.13 (R0, R5).
Use the released order at `1df3cb17`. These independent equivalences
lift Silmaril's structural rules without going through threadwise safety.
-/

public section

namespace SSA.Refinement.RunOrder

open Nom Pool SepAlg
open scoped Pointwise ProdAlg

universe u

section Trees

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {D s : Finset A} {p f pf : Part A W F}
  {c d : Tree (thrSigF A F S).R X} {P Q : Finset A → Set (X × Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {T : Set (Part A W F)}

/-- Keep both domain proofs and all five observations. -/
theorem of_leR (h : Pool.LeR M sem Sp D c d p) : NoFault.LeS M sem Sp D c d p :=
  (on_valid h.valid h.valid').mp ⟨h.shows, h.stuck⟩

private theorem anyReturn (h : ValidRuns M sem P Sp D c p) :
    ValidRuns M sem (fun _ => Set.univ) Sp D c p :=
  h.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)

/-- On the common domain the two orders agree. The return posts may differ. -/
theorem leR_iff (hc : ValidRuns M sem P Sp D c p) (hd : ValidRuns M sem Q Sp D d p) :
    Pool.LeR M sem Sp D c d p ↔ NoFault.LeS M sem Sp D c d p :=
  ⟨of_leR, fun h => ⟨anyReturn hc, anyReturn hd, ((on_valid hc hd).mpr h).1,
    ((on_valid hc hd).mpr h).2⟩⟩

/-- For a constant stop post, validity above suffices, even without W1.
The upper return post may depend on names. The order allows all returns. -/
theorem leR_fixed_iff (hd : ValidRuns M sem Q (fun _ => T) D d p) :
    Pool.LeR M sem (fun _ => T) D c d p ↔ NoFault.LeS M sem (fun _ => T) D c d p :=
  ⟨of_leR, fun h => (leR_iff (StopTransfer.fixed_down h (anyReturn hd)) hd).mpr h⟩

/-- For arbitrary indexed stops, the lower stop test is exact under W1. -/
theorem leR_indexed_iff (hw : NomSepAlg.W1 A W) (hd : ValidRuns M sem Q Sp D d p) :
    Pool.LeR M sem Sp D c d p ↔ NoFault.LeS M sem Sp D c d p ∧ NoFault.Stops M sem Sp D c p := by
  have test := indexed (c := c) hw (fun _ _ _ _ _ h => h) (anyReturn hd)
  exact ⟨fun h => test.mp ⟨h.valid, h.shows, h.stuck⟩,
    fun h => (leR_iff (test.mpr h).1 hd).mpr h.1⟩

variable (hw : NomSepAlg.W1 A W)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hw hs in
/-- Only the upper tree must rule out returns from fork children. -/
theorem leRet_childStops_iff (hd : Tree.ChildStops d) :
    Pool.LeRet M sem D c d p ↔ NoFault.LeS M sem (fun _ => ∅) D c d p :=
  ⟨of_leR, fun h => (leR_fixed_iff ((childStops_iff hw hs hd).mpr h.right)).mpr h⟩

include hw hs in
/-- For equivalence, the child-stop condition on one side suffices for both directions. -/
theorem equivRet_childStops_iff (hd : Tree.ChildStops d) :
    Pool.EquivRet M sem D c d p ↔ NoFault.EquivS M sem (fun _ => ∅) D c d p :=
  ⟨fun h => ⟨of_leR h.1, of_leR h.2⟩, fun h =>
    let le := (leRet_childStops_iff hw hs hd).mpr h.1
    ⟨le, (leR_iff le.valid' le.valid).mpr h.2⟩⟩

include hw hs in
/-- R5. Add a compatible frame. No equivariance of the machine is needed. -/
theorem frame (h : Pool.LeRet M sem D c d p) (hj : Join p f pf) : Pool.LeRet M sem D c d pf :=
  (leR_fixed_iff (h.valid'.frame hw hs hj)).mpr (Reorder.frame hw hs (of_leR h) hj)

include hw hs in
/-- R5. Drop extra names if the trees are supported and the stop post
reflects renamings fixing D followed by the addition of s. -/
theorem forget (he : M.Equivariant) (hc : Supports (↑D : Set A) c) (hd : Supports (↑D : Set A) d)
    (hSp : ∀ π : FinPerm A, (∀ a ∈ D, π a = a) → ∀ (K : Finset A) (r : Part A W F),
      π • r ∈ Sp (K.map π.toEmbedding ∪ s) → r ∈ Sp K)
    (h : Pool.LeR M sem Sp (D ∪ s) c d p) : Pool.LeR M sem Sp D c d p :=
  (leR_iff (h.valid.forget hw he hs hc (fun _ _ _ _ _ _ => Set.mem_univ _) hSp)
    (h.valid'.forget hw he hs hd (fun _ _ _ _ _ _ => Set.mem_univ _) hSp)).mpr
      (Reorder.forget hw he hs hc hd (of_leR h))

include hw hs in
/-- For the empty principal stop post, enlarging the support set
preserves and reflects refinement. -/
theorem forget_ret_iff (he : M.Equivariant) (hc : Supports (↑D : Set A) c) (hd : Supports (↑D : Set A) d) :
    Pool.LeRet M sem (D ∪ s) c d p ↔ Pool.LeRet M sem D c d p :=
  ⟨forget hw hs he hc hd (fun _ _ _ _ h => h.elim), fun h => h.mono Finset.subset_union_left⟩

end Trees

/-- At region denotations the two five-observation orders are equivalent. -/
theorem leRet_region_iff {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S : Sig} {I : Guarded.Ref.Model A S W} {T : Guarded.Ref.ThrModel I.toInterpretation}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (hw : NomSepAlg.W1 A W)
    (r r' : Guarded.Ref.CTm T Γ ξ l .reg) (γ : I.env Γ) (D : Finset A) (p : Part A W T.Fml) :
    Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) p ↔
      NoFault.LeS I.Mt T.sem (fun _ => ∅) D (r.den γ) (r'.den γ) p :=
  leRet_childStops_iff hw T.sem_smul (r'.den_childStops γ)

end SSA.Refinement.RunOrder
