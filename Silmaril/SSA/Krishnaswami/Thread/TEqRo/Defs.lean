module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRoLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRoEnd.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDTotLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqRo.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `≈_T` and a thread whose first segment is read-only (notes/concurrent/theorems.md (L3) (c))

The laws `discard`, `duplicate` and `commute-ro` of a read-only region, as equalities at a type of
thread trees.  The region is a thread tree `c`; what is known of it is about its first segment
`Tree.cut c`, at the part of the entry:

* `RoSeg M D c h`: the first segment has `Ψ_ro` at `h`, and each of its ends is an exit (not a
  thread node).  This is what the effect clause of the typing gives at `ro`.
* `RoSeg.cases`: so the first segment agrees along frames with `⊥`, or with one `ret (inl x)`.

A first segment that agrees with `ret (inl x)` can be replaced by it before `;`, and one that agrees
with `⊥` makes the whole agree with `⊥`:

* `RelNom.of_bot`, `TEq.of_bot`: two trees whose first segments agree with `⊥` are equal at the
  type, if both are safe.
* `cut_bind_bot`, `cut_bind_ret`: the first segment of `c ; d`.
* `TEq.bind_ret_left`: if the first segment of `c` agrees with `ret (inl x)`, and `d x ≈_T t'`,
  then `c ; d ≈_T t'`.
* `SafeD.of_bind_segEnd`, `SafeD.of_bind_ret`: safety of `c ; d` gives safety of `d x` at an exit
  of the first segment of `c`; with the agreement, at the part of the entry and knowing the names
  known at the entry.
* `SafeDTot.not_diverges_cut`: in the total mode the first segment of a safe thread has no run
  that diverges, from the part in any frame.

The laws:

* `TEq.discard_ro`: `c ; r ≈_T r`, for `c` whose first segment does not diverge.
* `TEq.duplicate_ro`: `c ; x. c ; y. r x y ≈_T c ; x. r x x`.
* `TEq.commute_ro`: `c₁ ; x. c₂ ; y. r x y ≈_T c₂ ; y. c₁ ; x. r x y`.

The common continuation is equal to itself by `TEq.refl`, which asks that the locks of the part,
and of the parts of the formulas, have precise formulas.  In `duplicate` and `commute-ro` the two
sides are asked to be safe, and the continuation is safe by `SafeD.of_bind_ret`; that takes
postconditions that do not read the names known.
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

variable {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## A read-only first segment -/

variable (M) in
/-- The first segment of the thread tree `c` is read-only at the part `h`, knowing `D`: it has
`Ψ_ro`, and each of its ends is an exit. -/
structure RoSeg (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (h : W) : Prop where
  /-- `Ψ_ro` of the first segment -/
  psi : M.psiRo (Tree.End 𝔸 Fml S X) D (Tree.cut c) h
  /-- an end is an exit -/
  exit : ∀ D' e h', M.SegEnd D (Tree.cut c) h D' e h' → ∃ x : X, e = Sum.inl x

end Machine

end SSA
