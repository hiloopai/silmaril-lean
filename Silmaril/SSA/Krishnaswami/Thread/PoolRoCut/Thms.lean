module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRo.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolRoCut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolRoCut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `discard`, `duplicate`, `commute-ro` for pools, by the first segments
(notes/concurrent/theorems.md (L3) (c); proofs-pools.md (P7), "A segment")

Two thread trees whose first segments agree along frames, with the same ends, are equal as pools
(`Pool.EquivS.of_cut`, `Thread/PoolBridgeCut.lean`).  In each of the three laws of a read-only
region the two sides are such trees: the first segment of the region agrees with `⊥` or with one
`ret (inl x)` (`Machine.RoSeg.cases`), so the first segment of each side agrees with `⊥`, or with
the first segment of the common continuation at the results (`Machine.cut_bind_bot`,
`Machine.cut_bind_ret`).  The continuation is one tree on both sides, so nothing is asked of it:
no equality at a type, no precise formula, no safety of the continuation alone.

The agreements are all at the part of the entry: a first segment that agrees with `ret (inl x)`
leaves the part, so the second region of `duplicate` and of `commute-ro` starts where the first
did, and each region is asked to be read-only at that one part.

* `Machine.cut_discard_ro`, `Machine.cut_duplicate_ro`, `Machine.cut_commute_ro`: the first
  segments of the two sides agree along frames.
* `Pool.EquivS.discard_ro`, `Pool.EquivS.duplicate_ro`, `Pool.EquivS.commute_ro`: the two sides
  are equal as pools, if both are safe.

`Machine.RoSeg`, `Machine.RoSeg.cases`, `Machine.cut_bind_bot`, `Machine.cut_bind_ret` and
`Machine.SafeDTot.not_diverges_cut` are in `Thread/TEqRo.lean`; they do not use `≈_T`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {Fml : Type u} [Nominal 𝔸 Fml] {D : Finset 𝔸} {h : W}

/-! ## The first segments of the two sides -/

/-- `discard`: the first segment of `c ; r` agrees along frames with that of `r`, for `c` read-only
whose first segment does not diverge from the part alone. -/
theorem cut_discard_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {c : Tree (thrSigF 𝔸 Fml S).R X} {r : Tree (thrSigF 𝔸 Fml S).R Y}
    (hc : Supports (↑D : Set 𝔸) c) (hr : Supports (↑D : Set 𝔸) r) (hh : supp h ⊆ D)
    (hro : M.RoSeg D c h) (htot : ¬ M.Diverges (Tree.cut c) h) :
    M.AgreeNom D (Tree.cut (Tree.bind c fun _ => r)) (Tree.cut r) h := by
  rcases hro.cases hE hW hP hc hh with h0 | ⟨x, hx⟩
  · exact (htot h0.diverges_of_bot).elim
  · exact cut_bind_ret hE hI hW hc hh (funSupports_const hr) hx

/-- `duplicate`: the first segments of `c ; x. c ; y. r x y` and of `c ; x. r x x` agree along
frames, for `c` read-only. -/
theorem cut_duplicate_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {c : Tree (thrSigF 𝔸 Fml S).R X}
    {r : X → X → Tree (thrSigF 𝔸 Fml S).R Z} (hc : Supports (↑D : Set 𝔸) c)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × X => r z.1 z.2) (hh : supp h ⊆ D)
    (hro : M.RoSeg D c h) :
    M.AgreeNom D (Tree.cut (Tree.bind c fun x => Tree.bind c fun y => r x y))
      (Tree.cut (Tree.bind c fun x => r x x)) h :=
  proof_cut_duplicate_ro hE hI hW hP hc hr hh hro

/-- `commute-ro`: the first segments of `c₁ ; x. c₂ ; y. r x y` and of `c₂ ; y. c₁ ; x. r x y`
agree along frames, for `c₁` and `c₂` read-only at the one part. -/
theorem cut_commute_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {c₁ : Tree (thrSigF 𝔸 Fml S).R X}
    {c₂ : Tree (thrSigF 𝔸 Fml S).R Y} {r : X → Y → Tree (thrSigF 𝔸 Fml S).R Z}
    (hc₁ : Supports (↑D : Set 𝔸) c₁) (hc₂ : Supports (↑D : Set 𝔸) c₂)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × Y => r z.1 z.2) (hh : supp h ⊆ D)
    (hro₁ : M.RoSeg D c₁ h) (hro₂ : M.RoSeg D c₂ h) :
    M.AgreeNom D (Tree.cut (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y))
      (Tree.cut (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y)) h :=
  proof_cut_commute_ro hE hI hW hP hc₁ hc₂ hr hh hro₁ hro₂

end Machine

/-! ## The pools of the two sides -/

namespace Pool

open Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- **`discard`**, for pools: a read-only region whose first segment does not diverge from the
part alone can be left out. -/
theorem EquivS.discard_ro (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c : Tree (thrSigF 𝔸 Fml S).R X} {r : Tree (thrSigF 𝔸 Fml S).R Y} (hp : supp p ⊆ D)
    (hc : Supports (↑D : Set 𝔸) c) (hro : M.RoSeg D c p.1)
    (htot : ¬ M.Diverges (Tree.cut c) p.1)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (Tree.bind c fun _ => r) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D r p) :
    EquivS M sem Sp D (Tree.bind c fun _ => r) r p :=
  EquivS.of_cut hW hE hI hsem hs.supports hs'.supports hs hs'
    (cut_discard_ro hE hI hW hP hc hs'.supports (supp_fst_sub hp) hro htot)

/-- **`duplicate`**, for pools: a read-only region run twice is the region run once, with its
result used twice. -/
theorem EquivS.duplicate_ro (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c : Tree (thrSigF 𝔸 Fml S).R X} {r : X → X → Tree (thrSigF 𝔸 Fml S).R Z}
    (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × X => r z.1 z.2) (hro : M.RoSeg D c p.1)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D
      (Tree.bind c fun x => Tree.bind c fun y => r x y) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D (Tree.bind c fun x => r x x) p) :
    EquivS M sem Sp D (Tree.bind c fun x => Tree.bind c fun y => r x y)
      (Tree.bind c fun x => r x x) p :=
  EquivS.of_cut hW hE hI hsem hs.supports hs'.supports hs hs'
    (cut_duplicate_ro hE hI hW hP hc hr (supp_fst_sub hp) hro)

/-- **`commute-ro`**, for pools: two read-only regions, at one part, in either order. -/
theorem EquivS.commute_ro (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {c₂ : Tree (thrSigF 𝔸 Fml S).R Y}
    {r : X → Y → Tree (thrSigF 𝔸 Fml S).R Z} (hp : supp p ⊆ D)
    (hc₁ : Supports (↑D : Set 𝔸) c₁) (hc₂ : Supports (↑D : Set 𝔸) c₂)
    (hr : FunSupports (↑D : Set 𝔸) fun z : X × Y => r z.1 z.2) (hro₁ : M.RoSeg D c₁ p.1)
    (hro₂ : M.RoSeg D c₂ p.1)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D
      (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p) :
    EquivS M sem Sp D (Tree.bind c₁ fun x => Tree.bind c₂ fun y => r x y)
      (Tree.bind c₂ fun y => Tree.bind c₁ fun x => r x y) p :=
  EquivS.of_cut hW hE hI hsem hs.supports hs'.supports hs hs'
    (cut_commute_ro hE hI hW hP hc₁ hc₂ hr (supp_fst_sub hp) hro₁ hro₂)

end Pool

end SSA
