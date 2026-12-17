module

public import Silmaril.SSA.BasePreservation.JointExits.Defs
import Silmaril.Proofs.SSA.BasePreservation.JointExits.Frames

/-! # Matching framed exits and propagating two ownership splits

New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/inline-loss.md`. -/

public section

namespace SSA.BasePreservation.JointExits
section Machine

open Nom Ref SepAlg
variable {N : Type} [DecidableEq N] [Infinite N] {W : Type} [NomSepAlg N W]
  {X : Type} [Nominal N X] {S : Sig} {I : Model N S W}

/-- There are matching finite runs with the same return and binders. Locality
is required of the real actions only. No restriction on ghost footprints. -/
theorem exits (hW : NomSepAlg.W1 N W) (loc : ∀ a, I.mach.LocalAct a)
    {c : I.T X} {K : Finset N} (hc : Supports (↑K : Set N) c)
    {h g w : W} (j : Join h g w) (p : Running I c h) (q : Running I c w)
    (nd : ¬ I.M.Diverges c h) (D : Finset N) :
    ∃ B x u v, I.M.Exits c h B x u ∧ I.M.Exits c w B x v ∧ Join u g v ∧ Disjoint B D :=
  Proofs.exits hW loc hc j p q nd D

end Machine

open Nom Ref SepAlg SSA.Std BaseStructure.Standard
open scoped Pointwise ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {X Y : Type}
local notation "I" => model N

variable {z : N} {s : Heap N} {P Q : Set (X × Heap N)}

omit [Infinite N] in
/-- Widen either interface independently. -/
theorem Cross.mono {P' Q' : Set (X × Heap N)} (e : Cross z s P Q)
    (p : P ⊆ P') (q : Q ⊆ Q') : Cross z s P' Q' :=
  Proofs.Cross.mono e p q

omit [Infinite N] in
/-- The owned heaps disagree at z under the same result. -/
theorem Cross.varies (e : Cross z s P Q) :
    ∃ x h k, (x, h) ∈ P ∧ (x, k) ∈ Q ∧ z ∉ h.dom ∧ z ∈ k.dom :=
  Proofs.Cross.varies e

omit [Infinite N] in
/-- Transfer part of the common frame to the two owned heaps. -/
theorem Cross.frame {X : Type} {A B : Set (X × Heap N)} {f g s : Heap N}
    {F : Set (Heap N)} (e : Cross z s A B) (j : Join f g s) (h : f ∈ F) :
    Cross z g (starPost A F) (starPost B F) :=
  Proofs.Cross.frame e j h

variable {w : Heap N}

omit [Infinite N] in
/-- Both ownership splits can use the same frame around the offered part. -/
theorem Offers.cross {U F : Set (Heap N)} (e : Offers z U) {p g : Heap N}
    (hp : p ∈ star U F) (j : Join p g w) (hz : z ∉ w.dom) :
    let T : Set (Unit × Heap N) := {b | b.2 ∈ star U F}
    Cross z g T T :=
  Proofs.Offers.cross e hp j hz

/-- Common returns propagate even when the two interfaces were proved independently.
Only the first continuation triple needs to be total. -/
theorem Cross.bind [Nominal N Y] {P' Q' : Set (Y × Heap N)}
    {t : X → (I).T Y} (e : Cross z s P Q)
    (ft : ∀ x, ∃ D : Finset N, Supports (↑D : Set N) (t x))
    {A B : Finset N} (fp : Supports (↑A : Set N) P') (fq : Supports (↑B : Set N) Q')
    (a : ∀ x, (I).M.TripleTotal (t x) {h | (x, h) ∈ P} P')
    (b : ∀ x, (I).M.Triple (t x) {h | (x, h) ∈ Q} Q') : Cross z s P' Q' :=
  Proofs.Cross.bind e ft fp fq a b

/-- Even if other runs acquire key z, one run of a total program must leave it
absent when it starts absent. -/
theorem avoids_key [Nominal N X] {c : (I).T X} {K : Finset N} (hc : Supports (↑K : Set N) c)
    {R : Set (Heap N)} (ht : (I).M.TripleTotal c R Q)
    {h g w : Heap N} (hh : h ∈ R) (j : Join h g w) (hz : z ∉ w.dom) (D : Finset N) :
    ∃ B x w', (I).M.Exits c w B x w' ∧ Disjoint B D ∧ z ∉ w'.dom :=
  Proofs.avoids_key hc ht hh j hz D

variable {Γ : Ctx sig} {A : sig.Ty} {γ : (model N).env Γ}

/-- No replacement exit can have a crossing at a parameter. -/
theorem no_cross {U : Assn I (A :: .base .loc :: Γ)} (φ : Fx) :
    NoChoice U → z ∈ supp γ →
    ¬ Cross z s ((LTyR.arr A (freshExit U) φ).post γ)
      ((LTyR.arr A (freshExit U) φ).post γ) :=
  Proofs.no_cross φ

end SSA.BasePreservation.JointExits
