module

public import Silmaril.SSA.RunEffects.Reservation.Defs
public import Silmaril.SSA.RunEffects.Determinacy.Thms
public import Silmaril.SSA.RunEffects.Sequence.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRFrame.Thms
import Silmaril.Proofs.SSA.RunEffects.Reservation

/-! Lower sets, changes of reservation and determinacy for Neel
Krishnaswami’s §7.1–2 proposal. -/

public section

namespace SSA.RunEffects.Reserved

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

omit [∀ k, Nominal A (S.Arg k)] in
theorem NbR.iff_nb : NbR M sem Sp D c p ↔ Nb M sem Sp D c p :=
  Proofs.nb_iff

theorem DetR.of_fixed (h : Det M sem (fun _ => ∅) D c p) : DetR M sem D c p :=
  ⟨∅, by rwa [Finset.union_empty]⟩

/-- The bound may privately reserve the entire old set. The exit check
of the judgement still requires support by the public set. -/
theorem DetR.reserve (h : DetR M sem D c p) (K : Finset A) : DetR M sem K c p :=
  let ⟨s, b, hb, det, le⟩ := h
  ⟨D ∪ s, b, hb.mono (Finset.coe_subset.mpr Finset.subset_union_right), det,
    le.mono Finset.subset_union_right⟩

theorem DetR.lower (le : LeRet M sem D c d p) (h : DetR M sem D d p) : DetR M sem D c p :=
  let ⟨s, b⟩ := h
  ⟨s, Det.lower (le.mono Finset.subset_union_left) b⟩

theorem NbR.lower (le : LeR M sem Sp D c d p) (h : NbR M sem Sp D d p) : NbR M sem Sp D c p :=
  le.stuck.trans h

theorem UnitR.lower {π : Pred} (le : LeRet M sem D c d p) (h : UnitR M sem D d p π) :
    UnitR M sem D c p π := by
  cases π <;> first | exact Ro.lower le h | exact DetR.lower le h | exact NbR.lower le h

theorem UnitR.of_fixed {π : Pred} (h : Holds M sem (fun _ => ∅) D c p π) :
    UnitR M sem D c p π := by
  cases π <;> first | exact h | exact DetR.of_fixed h | exact NbR.iff_nb.mpr h

theorem RoR.unit (h : RoR M sem D c p) (π : Pred) : UnitR M sem D c p π :=
  UnitR.of_fixed (Ro.holds h π)

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant) (hi : M.NoInvent)
  (hp : ∀ a, M.PersAct a) (h0 : ∀ a w, M.step a w ≠ some ∅)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hw hs in
theorem DetR.frame {f pf : Part A W F} (h : DetR M sem D c p) (hj : SepAlg.Join p f pf) :
    DetR M sem D c pf :=
  let ⟨s, b⟩ := h
  ⟨s, Det.frame hw hs b hj⟩

include hw he hs in
theorem NbR.forget {s : Finset A} (hc : Supports (↑D : Set A) c) (h : NbR M sem Sp (D ∪ s) c p) :
    NbR M sem Sp D c p :=
  ShowsStuckS.forget hw he hs hc (fun π _ => Tree.smul_bot π) h

include hw he h0 hs in
theorem DetR.nb (hc : Supports (↑D : Set A) c) (h : DetR M sem D c p) :
    NbR M sem (fun _ => ∅) D c p :=
  let ⟨_, b⟩ := h
  NbR.forget hw he hs hc (NbR.iff_nb.mpr (Det.nb h0 b))

include hw he hi hp h0 hs in
/-- The conclusion is back at the public reservation. -/
theorem DetR.rigid (det : DetR M sem D d p) (total : NoFault.RunTotal M sem Set.univ (fun _ => ∅) D d p)
    (le : LeRet M sem D c d p) : EquivRet M sem D c d p :=
  Proofs.rigid hw he hi hp h0 hs det total le

end SSA.RunEffects.Reserved
