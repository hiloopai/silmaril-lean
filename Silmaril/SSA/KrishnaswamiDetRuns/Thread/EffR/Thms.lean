module

public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffR.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDetRuns.Thread.EffR

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/EffR.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-det-runs-thread.md. -/

public section

universe u

namespace SSA.V4b3f8f5b.SC.Pool

open Nom SepAlg
open _root_.SSA.Pool hiding DetR UnitR
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- A read-only bound gives a deterministic base-tree bound. -/
theorem RoR.detR (h : RoR M sem D c p) : DetR M sem D c p :=
  RoR.proof_detR h

/-- Use a base-tree witness supported at an enlargement by private names. -/
theorem DetR.of_thr {s : Finset 𝔸} {c₀ : Tree S.R X} (hs : Supports (↑(D ∪ s) : Set 𝔸) c₀)
    (hd : M.Det c₀ {p.1}) (hle : LeRet M sem (D ∪ s) c (Tree.thrF c₀) p) : DetR M sem D c p :=
  .thr c₀ Finset.subset_union_left hs hd hle

/-- A refinement inherits determinacy from its upper bound. -/
theorem DetR.of_le (h : LeRet M sem D c' c p) (hd : DetR M sem D c p) : DetR M sem D c' p :=
  DetR.proof_of_le h hd

/-- Increase the public reservation. -/
theorem DetR.mono (h : DetR M sem D c p) (hD : D ⊆ D') : DetR M sem D' c p :=
  DetR.proof_mono h hD

/-- Move names from the public reservation into the private one. -/
theorem DetR.anti (h : DetR M sem D' c p) (hD : D ⊆ D') : DetR M sem D c p :=
  DetR.proof_anti h hD

/-- Forget a finite extension of the reservation. -/
theorem DetR.forget {s : Finset 𝔸} (h : DetR M sem (D ∪ s) c p) : DetR M sem D c p :=
  h.anti Finset.subset_union_left

/-- Compose a valid deterministic prefix and pointwise deterministic tails.
The result may enter the intermediate post at a later reservation. -/
theorem DetR.bind {Z : Type u} [Nominal 𝔸 Z] {sd : Finset 𝔸} {u : Tree (thrSigF 𝔸 Fml S).R Z}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R X} {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hu : ValidRuns M sem Mid (fun _ => ∅) D u p) (hdu : DetR M sem D u p)
    (hk : ∀ D' z r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → supp r ⊆ D' →
      (∃ D'', D' ⊆ D'' ∧ (z, r) ∈ Mid D'') → DetR M sem D' (d z) r)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind u d) p) :
    DetR M sem D (Tree.bind u d) p :=
  .seq u d Mid subset_rfl hd hsd hu hdu hk (LeR.refl hv)

/-- A valid loop inherits determinacy from its supported rounds. -/
theorem DetR.dagger {A : Type u} [Nominal 𝔸 A] {sd : Finset 𝔸}
    {b : A → Tree (thrSigF 𝔸 Fml S).R (X ⊕ A)} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {a : A}
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (hb : FunSupports (↑sd : Set 𝔸) b)
    (hc : ∀ D' a' r, sd ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret a' : Tree (thrSigF 𝔸 Fml S).R A) → (a', r) ∈ J D' →
      ValidRuns M sem (fun D => sumPost (Set.univ : Set (X × Part 𝔸 W Fml)) (J D)) (fun _ => ∅) D'
        (b a') r)
    (hd : ∀ D' a' r, sd ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret a' : Tree (thrSigF 𝔸 Fml S).R A) → (a', r) ∈ J D' →
      DetR M sem D' (b a') r)
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J D)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger b a) p) :
    DetR M sem D (Tree.dagger b a) p :=
  .loop b J a subset_rfl hJ hb hsd hc hd ha hm (LeR.refl hv)

/-- Each effect predicate is downward closed. -/
theorem UnitR.of_le {π : Pred} (h : LeRet M sem D c' c p) (hu : UnitR M sem π D c p) :
    UnitR M sem π D c' p :=
  UnitR.proof_of_le h hu

/-- Each effect predicate persists at larger reservations. -/
theorem UnitR.mono {π : Pred} (h : UnitR M sem π D c p) (hD : D ⊆ D') : UnitR M sem π D' c p :=
  UnitR.proof_mono h hD

/-- A read-only computation satisfies every effect predicate. -/
theorem UnitR.of_ro (h : RoR M sem D c p) (π : Pred) : UnitR M sem π D c p :=
  UnitR.proof_of_ro h π

/-- Mutual refinement preserves determinacy. -/
theorem EquivRet.detR_iff (h : EquivRet M sem D c c' p) :
    DetR M sem D c p ↔ DetR M sem D c' p :=
  ⟨DetR.of_le h.2, DetR.of_le h.1⟩

/-- Mutual refinement preserves each effect predicate. -/
theorem EquivRet.unitR_iff (h : EquivRet M sem D c c' p) (π : Pred) :
    UnitR M sem π D c p ↔ UnitR M sem π D c' p :=
  ⟨UnitR.of_le h.2, UnitR.of_le h.1⟩

end SSA.V4b3f8f5b.SC.Pool
