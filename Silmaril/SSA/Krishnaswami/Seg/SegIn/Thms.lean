module

public import Silmaril.SSA.Krishnaswami.Seg.SegMarks.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Trees.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Seg.SegIn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegIn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# What the runs of a tree show is a family of the segments (model 5.8, "Segments with names")

* `segKnown_smul`: the names known at a position, carried by a permutation that fixes the names of
  the environment.
* `nsupp_segFam`: for a function `f` into the trees with the support `s`, the family
  `y, p ↦ segFam E G (f y) p` has the support `G ∪ s`: a permutation that fixes `G ∪ s` commutes
  with it, and what it shows from `p` at `y` has its names in `G ∪ s`, `y` and `p`: it guesses no
  name.
* `inSeg_segFam`: `segFam E G c` is in the carrier of the families: it has the finite support
  `G ∪ supp c`, uniform in the position, and an end with no move of the environment is at the
  state of the environment where the run began.
* `segEl`: `segFam E G c` as an element of the carrier.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y]
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

omit [NomSepAlg 𝔸 W] in
/-- The names known at a position, carried by a permutation that fixes the names of the
environment. -/
theorem segKnown_smul [NomSepAlg 𝔸 W] {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a) (c : FsTree 𝔸 S X)
    (p : W × E.FsQ) : segKnown G (π • c) (π • p) = (segKnown G c p).map π.toEmbedding :=
  proof_segKnown_smul hπ c p

/-- The names of a tree that a function with a finite support gives. -/
theorem supp_apply_subset {s : Finset 𝔸} {f : Y → FsTree 𝔸 S X}
    (hf : FunSupports (↑s : Set 𝔸) fun y => (f y).1) (y : Y) : supp (f y) ⊆ s ∪ supp y :=
  proof_supp_apply_subset hf y

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A function into the trees with a finite support commutes with the permutations that fix
it. -/
theorem apply_smul {s : Finset 𝔸} {f : Y → FsTree 𝔸 S X}
    (hf : FunSupports (↑s : Set 𝔸) fun y => (f y).1) {π : FinPerm 𝔸} (hπ : ∀ a ∈ s, π a = a)
    (y : Y) : f (π • y) = π • f y :=
  proof_apply_smul hf hπ y

/-- The family of what the runs of `f y` show has the support `G ∪ s`, if `f` has the support
`s`: it commutes with the permutations that fix `G ∪ s`, and guesses no name. -/
theorem nsupp_segFam (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) {s : Finset 𝔸} {f : Y → FsTree 𝔸 S X}
    (hf : FunSupports (↑s : Set 𝔸) fun y => (f y).1) :
    Seg.NSupp (G ∪ s) fun y p => M.segFam E G (f y) p :=
  proof_nsupp_segFam hE hI hW hN hf

/-- What the runs of a tree show is in the carrier of the families: it has a finite support,
uniform in the position, and an end with no move of the environment is at the state where the
run began. -/
theorem inSeg_segFam (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) : Seg.InSeg (E.nenv hN).div (M.segFam E G c) :=
  proof_inSeg_segFam hE hI hW hN c

/-- What the runs of a tree beside `E` show, as an element of the carrier of the families. -/
noncomputable def segEl (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) : Seg.NSeg (E.nenv hN).div X :=
  ⟨M.segFam E G c, inSeg_segFam hE hI hW hN c⟩

/-- A function into the trees with a finite support gives an admissible Kleisli map of the
families. -/
theorem adm_segEl (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) {Z : Type u} [Nominal 𝔸 Z] {f : Z → FsTree 𝔸 S X} (hf : FsTree.Adm f) :
    Seg.NSeg.Adm fun z => segEl hE hI hW hN (f z) := by
  obtain ⟨s, hs⟩ := hf
  exact ⟨G ∪ s, nsupp_segFam hE hI hW hN hs⟩

end Machine

end SSA
