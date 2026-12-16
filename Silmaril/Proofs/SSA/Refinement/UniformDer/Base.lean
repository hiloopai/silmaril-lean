module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Local.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUnbridgeOrder.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqLaws.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Bisim.Thms

/-!
# Recovering a base tree by bisimulation

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.UniformDer

open Nom Pool
open scoped Pointwise ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}
  {c d : Tree (thrSigF A F S).R X}

namespace Proofs

theorem lift_local (h : Machine.Acts (M.LocalNode F) c) : c = Tree.thrF (Tree.exits c) := by
  let B (u v : Tree (thrSigF A F S).R X) := Machine.Acts (M.LocalNode F) u ∧ v = Tree.thrF (Tree.exits u)
  apply Tree.eq_of_bisim B _ ⟨h, rfl⟩
  rintro u v ⟨hu, rfl⟩
  rcases Tree.cases u with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact .inl (by rw [Tree.exits_bot, Tree.thrF_bot])
  · exact .inl (by rw [Tree.exits_ret, Tree.thrF_ret])
  · obtain ⟨⟨k, z, rfl, _⟩, hk⟩ := hu.node
    exact .inr (.inr (.inr ⟨_, _, _, rfl, Tree.thrF_exits_node k z κ, fun y => ⟨hk y, rfl⟩⟩))

theorem reflect (hw : NomSepAlg.W1 A W) (he : M.Equivariant) (hi : M.NoInvent)
    (hf : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    {Q : Finset A → Set (X × Part A W F)} (hp : supp p ⊆ D)
    (hc : Machine.Acts (M.LocalNode F) c) (hd : Machine.Acts (M.LocalNode F) d)
    (sc : M.SafeDRev sem Q (fun _ => ∅) D c p) (sd : M.SafeDRev sem Q (fun _ => ∅) D d p)
    (eq : Pool.EquivRev M sem D c d (p.1, SepAlg.emp)) :
    M.TEqRev sem Q (fun _ => ∅) D c d p := by
  have pc := Tree.supports_exits sc.supports
  have pd := Tree.supports_exits sd.supports
  have ph : supp p.1 ⊆ D := by rw [supp_prod] at hp; exact Finset.subset_union_left.trans hp
  rw [lift_local hc, lift_local hd] at eq ⊢
  rw [lift_local hc] at sc
  rw [lift_local hd] at sd
  exact Machine.TEqRev.thrF he hi hw hp pc pd sc sd (eq.agreeNom hw he hi hf pc pd ph)

end Proofs

end SSA.Refinement.UniformDer
