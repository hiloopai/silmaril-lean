module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/EffR.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-det-runs-thread.md. -/

@[expose] public section

universe u

namespace SSA.V4b3f8f5b.SC.Pool

open Nom SepAlg
open _root_.SSA.Pool hiding DetR UnitR
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- Krishnaswami's least predicate (F). Each clause compares the thread with a
bound at a private enlargement. A bind tests the intermediate post at every
later reservation. A loop tests a supported entry and a growing invariant. -/
inductive DetR (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) :
    ∀ {X : Type u} [Nominal 𝔸 X], Finset 𝔸 → Tree (thrSigF 𝔸 Fml S).R X → Part 𝔸 W Fml → Prop
  | thr {X : Type u} [Nominal 𝔸 X] {D D₁ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
      {p : Part 𝔸 W Fml} (c₀ : Tree S.R X) :
      D ⊆ D₁ → Supports (↑D₁ : Set 𝔸) c₀ → M.Det c₀ {p.1} →
      LeRet M sem D₁ c (Tree.thrF c₀) p → DetR M sem D c p
  | seq {X Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Z] {D D₁ sd : Finset 𝔸}
      {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
      (u : Tree (thrSigF 𝔸 Fml S).R Z) (κ : Z → Tree (thrSigF 𝔸 Fml S).R X)
      (Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) :
      D ⊆ D₁ → FunSupports (↑sd : Set 𝔸) κ → sd ⊆ D₁ →
      ValidRuns M sem Mid (fun _ => ∅) D₁ u p → DetR M sem D₁ u p →
      (∀ D' z r, D₁ ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → supp r ⊆ D' →
        (∃ D'', D' ⊆ D'' ∧ (z, r) ∈ Mid D'') → DetR M sem D' (κ z) r) →
      LeRet M sem D₁ c (Tree.bind u κ) p → DetR M sem D c p
  | loop {X A : Type u} [Nominal 𝔸 X] [Nominal 𝔸 A] {D D₁ sd : Finset 𝔸}
      {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
      (b : A → Tree (thrSigF 𝔸 Fml S).R (X ⊕ A)) (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml))
      (a : A) :
      D ⊆ D₁ → (∀ D₂ D₃, D₂ ⊆ D₃ → J D₂ ⊆ J D₃) → FunSupports (↑sd : Set 𝔸) b → sd ⊆ D₁ →
      (∀ D' a' r, sd ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret a' : Tree (thrSigF 𝔸 Fml S).R A) → (a', r) ∈ J D' →
        ValidRuns M sem (fun D => sumPost (Set.univ : Set (X × Part 𝔸 W Fml)) (J D))
          (fun _ => ∅) D' (b a') r) →
      (∀ D' a' r, sd ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret a' : Tree (thrSigF 𝔸 Fml S).R A) → (a', r) ∈ J D' →
        DetR M sem D' (b a') r) →
      Supports (↑D₁ : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D₁ →
      LeRet M sem D₁ c (Tree.dagger b a) p → DetR M sem D c p

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

/-- Read the determinacy tag using (F). The other two tags keep their meanings. -/
def UnitR (π : Pred) (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    Prop :=
  match π with
  | .ro => RoR M sem D c p
  | .det => DetR M sem D c p
  | .nb => NbR M sem (fun _ => ∅) D c p

end SSA.V4b3f8f5b.SC.Pool
