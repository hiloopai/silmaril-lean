module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEqFrameRun.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeNames.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRoEnd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeTEq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `π`-safety is kept by `≈_T` (notes/concurrent/theorems.md (T4) (b))

If `c ≈_T c'` at a part and `c'` is `π`-safe there, then `c` is `π`-safe there.  The proof is a
coinduction on `π`-safety that follows the two trees through their thread nodes; the predicate on
segments `Ψ` enters at one place, the first segment (`KeepsSeg`).

What is used of the trees:

* `SafeD.not_faults_cut`: the first segment of a safe tree does not fault, from the part in any
  frame.
* `SegEnd.aexits_triv`: an end of a segment is the exit of a run beside the environment that does
  nothing, knowing any names that the names of the end avoid.
* `TEq.segEnd`: **the ends correspond.**  An end of the first segment of `c` is matched by an end
  of the first segment of `c'`, at the same part, and the two are related: the same exit, or the
  same thread node with continuations equal at the type.  The names that the run of `c'` makes
  avoid any finite set.
* `Gives.change_le`: what a clause of safety gives does not depend on the names known, with a
  bound on the names known after.
* `SafeDF.of_gives`: the clause of a thread node, from a clause for the same node and part (which
  has the split) and the relation at each thing that the clause gives.

And the theorem:

* `KeepsSeg M sem Ψ gen`: the first segment of `c` has `Ψ`, if `c ≈_T c'` and `c'` is `π`-safe.
  The two facts may know different names, both among those of the equality.
* `PiSafe.of_teq`: **`π`-safety is kept by `≈_T`**, for a `Ψ` with `KeepsSeg`.  The postconditions
  read the names known only as a bound on the names of the part (as `namesPost` does); the locks of
  the part, and of the parts of the formulas, have precise formulas.

## Names

The two trees make names of their own.  After a thread node the continuation of `c'` may know
names that the continuation of `c` does not, and the next run of `c` may make one of them.  No
tree is renamed for this: the invariant of the coinduction says that for every finite set `F`
there is a tree `c'`, equal to `c` and `π`-safe, whose names that `c` does not know avoid `F`.  It
holds at the start, where `c'` knows what `c` knows, and it is kept because the run of `c'` that
matches a run of `c` can be taken with names that avoid any finite set (`RelHalf.exits`).  So the
postcondition is not asked to be closed under any permutation.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X] {Z : Type u} [Nominal 𝔸 Z]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-! ## The ends of the first segments of two equal trees -/

variable {R : TEqRel 𝔸 S W Fml X} {G : Finset 𝔸} {p : Part 𝔸 W Fml}

/-! ## `π`-safety is kept by `≈_T` -/

variable (M sem) in
/-- The predicate on segments `Ψ` is kept by `≈_T` at the first segment: if `c ≈_T c'` at the part
`p`, knowing `De`, and `c'` is `π`-safe with `p`, knowing `D''`, then the first segment of `c` has
`Ψ` at the state of `p`, knowing `D`.  The tree `c` is safe knowing `D`; `D` and `D''` are among
`De`, and the names of `p` are in both.  The postconditions of the equality are the weakest. -/
def KeepsSeg (Ψ : SegPred M) (gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop) : Prop :=
  ∀ {X : Type u} [Nominal 𝔸 X] {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D De D'' : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}, D ⊆ De → D'' ⊆ De →
    M.SafeD sem (fun _ => Set.univ) (fun _ => Set.univ) D c p → supp p ⊆ D → supp p ⊆ D'' →
    M.TEq sem (fun _ => Set.univ) (fun _ => Set.univ) De c c' p →
    M.PiSafe sem Ψ gen Q Sp D'' c' p → Ψ (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1

end Machine

end SSA
