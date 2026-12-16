module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolRoCutR.lean
   Revision 1437ced5a34f59ff638b18c8e1dd785e2d748ac7. See docs/ssa/ssa-v2/krishnaswami-run-triples.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

open Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- **`discard`**, on runs: a read-only region whose first segment does not diverge from the part
alone can be left out, where no action of the model is blocked. -/
theorem EquivR.discard_ro (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {r : Tree (thrSigF 𝔸 Fml S).R Y} (hp : supp p ⊆ D)
    (hc : Supports (↑D : Set 𝔸) c) (hro : M.RoSeg D c p.1)
    (htot : ¬ M.Diverges (Tree.cut c) p.1)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind c fun _ => r) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D r p) :
    EquivR M sem Sp D (Tree.bind c fun _ => r) r p :=
  EquivR.of_cut hW hE hI hsem hnb (hs.validRuns (fun _ _ _ => subset_rfl) hSp)
    (hs'.validRuns (fun _ _ _ => subset_rfl) hSp)
    (cut_discard_ro hE hI hW hP hc hs'.supports (supp_fst_sub hp) hro htot)

/-- **`duplicate`**, on runs: a read-only region run twice is the region run once, with its result
used twice, where no action of the model is blocked. -/
theorem EquivR.duplicate_ro (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {r : X → X → Tree (thrSigF 𝔸 Fml S).R Z}
    (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × X => r z.1 z.2) (hro : M.RoSeg D c p.1)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.bind c fun x => Tree.bind c fun y => r x y) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind c fun x => r x x) p) :
    EquivR M sem Sp D (Tree.bind c fun x => Tree.bind c fun y => r x y)
      (Tree.bind c fun x => r x x) p :=
  EquivR.of_cut hW hE hI hsem hnb (hs.validRuns (fun _ _ _ => subset_rfl) hSp)
    (hs'.validRuns (fun _ _ _ => subset_rfl) hSp)
    (cut_duplicate_ro hE hI hW hP hc hr (supp_fst_sub hp) hro)

/-- **`commute-ro`**, on runs: two read-only regions, at one part, in either order, where no action
of the model is blocked. -/
theorem EquivR.commute_ro (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ (a : S.Act) (w : W), M.step a w ≠ some ∅)
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {c₂ : Tree (thrSigF 𝔸 Fml S).R Y}
    {r : X → Y → Tree (thrSigF 𝔸 Fml S).R Z} (hp : supp p ⊆ D)
    (hc₁ : Supports (↑D : Set 𝔸) c₁) (hc₂ : Supports (↑D : Set 𝔸) c₂)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × Y => r z.1 z.2) (hro₁ : M.RoSeg D c₁ p.1)
    (hro₂ : M.RoSeg D c₂ p.1)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p) :
    EquivR M sem Sp D (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p :=
  EquivR.of_cut hW hE hI hsem hnb (hs.validRuns (fun _ _ _ => subset_rfl) hSp)
    (hs'.validRuns (fun _ _ _ => subset_rfl) hSp)
    (cut_commute_ro hE hI hW hP hc₁ hc₂ hr (supp_fst_sub hp) hro₁ hro₂)

end Pool

end SSA
