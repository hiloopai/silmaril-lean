module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqThrF.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `≈_T` of two trees of the model before one continuation
(notes/concurrent/theorems.md (G5), (L1); the bridge of the laws that are not laws of threads)

A law of the ghost operations, or of the heap, is between two trees of the model `a` and `a'`,
before one continuation `d`.  The two trees agree along frames at the state of the part
(`Machine.AgreeNom`).  For pools what takes that to the two regions is (P9) (a); for `≈_T` it is
`TEq.thrF`, sequencing and reflexivity:

* `SafeD.thrF_bind_inv`: a tree of the model before a continuation: if the whole is safe, the tree
  of the model is safe for the postcondition "the continuation is safe from here, and the part of
  the thread is the one of the entry".  A tree of the model does not stop its thread, so the
  postcondition of `stop` is any.
* `TEq.thrF_bind`: if `a` and `a'` agree along frames at the state of the part, and `a ; d` and
  `a' ; d` are safe, then `a ; d ≈_T a' ; d`.  The continuation is equal to itself by `TEq.refl`,
  which asks that the locks of the part have precise formulas; a tree of the model leaves the
  part of the thread as it is, so that is asked of the part of the entry only.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

variable (M sem) in
/-- The postcondition of a tree of the model before the continuation `d`: the continuation is safe
from the part, and the part of the thread is `τ`. -/
def contPost (Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (d : X → Tree (thrSigF 𝔸 Fml S).R Y) (τ : Tok 𝔸 Fml) :
    Finset 𝔸 → Set (X × Part 𝔸 W Fml) :=
  fun D => {y | y.2.2 = τ ∧ M.SafeD sem Q' Sp D (d y.1) y.2}

omit [Nominal 𝔸 X] in
/-- The postcondition of a tree of the model before a continuation grows with the names known. -/
theorem monotone_contPost (hQ : Monotone Q') (hSp : Monotone Sp)
    (d : X → Tree (thrSigF 𝔸 Fml S).R Y) (τ : Tok 𝔸 Fml) :
    Monotone (M.contPost sem Q' Sp d τ) := fun _ _ h _ hy =>
  ⟨hy.1, hy.2.weaken h (fun _ _ h' => hQ h') fun _ _ h' => hSp h'⟩

end Machine

end SSA
