module

public import Silmaril.SSA.RunEffects.Bounds.Defs
public import Silmaril.SSA.Refinement.BaseProgress.Thms
public import Silmaril.SSA.Refinement.RunOrder.Pool.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidLoop.Thms
import Silmaril.Proofs.SSA.RunEffects.Bounds

/-!
# Lower sets and the implications between them

Silmaril proofs for Neel Krishnaswami's *ssa-v2*, decisions 66 and 71.
The order requires run validity at both ends. Nonblocking by itself does
not imply validity or termination.
-/

public section

namespace SSA.RunEffects

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

theorem Ro.lower (le : LeR M sem Sp D c d p) (h : Ro M sem Sp D d p) : Ro M sem Sp D c p :=
  h.imp (fun ⟨x, hx⟩ => ⟨x, le.trans hx⟩) le.trans

theorem Det.lower (le : LeR M sem Sp D c d p) (h : Det M sem Sp D d p) : Det M sem Sp D c p :=
  let ⟨b, hb, hd, h⟩ := h
  ⟨b, hb, hd, le.trans h⟩

theorem Nb.lower (le : LeR M sem Sp D c d p) (h : Nb M sem Sp D d p) : Nb M sem Sp D c p :=
  NoFault.On.avoids subset_rfl (Refinement.RunOrder.of_leR le) h

theorem Holds.lower {π : Pred} (le : LeR M sem Sp D c d p) (h : Holds M sem Sp D d p π) :
    Holds M sem Sp D c p π := by
  cases π <;> first | exact Ro.lower le h | exact Det.lower le h | exact Nb.lower le h

theorem Holds.congr (eq : EquivR M sem Sp D c d p) (π : Pred) :
    Holds M sem Sp D c p π ↔ Holds M sem Sp D d p π :=
  ⟨lower eq.2, lower eq.1⟩

/-- Both read-only bounds are rigid for the five observations. -/
theorem Ro.equiv_iff (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
    (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ)) :
    Ro M sem Sp D c p ↔ (∃ x, EquivR M sem Sp D c (Tree.ret x) p) ∨ EquivR M sem Sp D c ⊥ p :=
  Proofs.equiv_iff hw he hs

theorem Ro.ret {x : X} (hx : Supports (↑D : Set A) (Tree.ret x : Tree (thrSigF A F S).R X)) :
    Ro M sem Sp D (Tree.ret x) p :=
  .inl ⟨x, .refl (.ret hx fun _ _ => Set.mem_univ _)⟩

theorem Ro.bot : Ro M sem Sp D (⊥ : Tree (thrSigF A F S).R X) p :=
  .inr (.refl (.bot _ _ _ _))

/-- Frame on the run domain, with no segment-safety hypothesis. -/
theorem Ro.frame (hw : NomSepAlg.W1 A W)
    (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
    {f pf : Part A W F} (h : Ro M sem (fun _ => ∅) D c p) (hj : SepAlg.Join p f pf) :
    Ro M sem (fun _ => ∅) D c pf :=
  h.imp (fun ⟨x, le⟩ => ⟨x, Refinement.RunOrder.frame hw hs le hj⟩)
    (fun le => Refinement.RunOrder.frame hw hs le hj)

theorem Ro.det (h : Ro M sem Sp D c p) : Det M sem Sp D c p :=
  Proofs.ro_det h

theorem Ro.nb (h : Ro M sem Sp D c p) : Nb M sem Sp D c p :=
  h.elim (fun ⟨_, le⟩ => Nb.lower le (NoFault.avoids_ret Observations.dead_laws.2))
    (fun le => Nb.lower le NoFault.avoids_bot)

theorem Ro.holds (h : Ro M sem Sp D c p) (π : Pred) : Holds M sem Sp D c p π := by
  cases π <;> first | exact h | exact h.det | exact h.nb

/-- Under (I0) every valid base bound is nonblocking, even one that diverges. -/
theorem Det.nb (h0 : ∀ a w, M.step a w ≠ some ∅) (h : Det M sem Sp D c p) :
    Nb M sem Sp D c p :=
  let ⟨_, _, _, le⟩ := h
  Nb.lower le (BaseProgress.avoids h0 (Refinement.RunOrder.domain le.valid'))

end SSA.RunEffects
