module

public import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms
public import Silmaril.SSA.Krishnaswami.Par.Agree.Thms
public import Silmaril.SSA.Krishnaswami.Par.Along.Thms
public import Silmaril.SSA.Krishnaswami.Par.Safe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Refine.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Refinement (lab-assertions-par.md 9.5)

Two orders on trees.  Each is the order of which an equivalence of the development is the
symmetric part.

* `RefAt c c' w`: `c` refines `c'` at the state `w`.  `c'` faults, or `c` does not fault, every outcome of
  `c` is one of `c'`, and `c'` diverges if `c` does.  This is the order on `out` in which a fault is the
  top.
* `Refines c c' P`: at every state `h · g` with `h ∈ P`.  `agree_iff_refines`: `≈` is refinement both
  ways.
* `RefAt.refl`, `RefAt.trans`, `Refines.refl`, `Refines.trans`: preorders.
* `Refines.triple`: a triple of `c'` is one of `c`.
* `Refines.safe`: so is safety with nothing shared, for a tree whose actions may be moved to
  another frame.  With a shared part safety is not kept: the note has the counterexample.
* `RefAt.bind_left`, `RefAt.bind_right'`, `Refines.bind`, `Refines.bind_post`: `;` is monotone.  The first
  needs (I8), as the congruence for `≈` does.  The continuations need refine only from the states
  of a postcondition of the prefix.
* `par_mono`: `∥` is monotone for `⊑`, in its first thread, beside a local thread, as a statement about
  the pool.  This is par 6.4 (c) in one direction.
* `RefAlong c c' h`: beside every environment (par 7.1), from a state whose frame fits `h`, the
  exits of `c` are exits of `c'`, `c'` covers the states that `c` covers, diverges at the states at
  which `c` does, and has an infinite run if `c` has one.  `agreeAlong_iff`: `≈_∥` is this both
  ways.  `RefAlong.refl`, `RefAlong.trans`.
* `par_mono_along`: `∥` is monotone for it, in its first thread, as a statement about the pool.
* `Sched.inter_mono`, `Sched.inter_mono_along`: the same as statements about trees: the interleaving
  `c₁ ∥ c₂` (`Par/Interleave.lean`) refines `c₁' ∥ c₂`, at `h₁ · h₂ · u`.

Beside a thread that inhales, `⊑` is not enough: par 6.3 is the counterexample, for `≈`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- `c` refines `c'` at `w`. -/
def RefAt (c c' : Tree S.R X) (w : W) : Prop :=
  M.Faults c' w ∨ (¬ M.Faults c w ∧ (∀ o, M.ExitsTo c w o → M.ExitsTo c' w o) ∧
    (M.Diverges c w → M.Diverges c' w))

/-- `c ⊑ c'` on `P`: `c` refines `c'` at every state `h · g` with `h ∈ P`. -/
def Refines (c c' : Tree S.R X) (P : Set W) : Prop :=
  ∀ h ∈ P, ∀ g w, Join h g w → M.RefAt c c' w

/-- `c ⊑_∥ c'` on `{h}`: beside every environment, from every state of it whose frame fits
`h`. -/
structure RefAlong (c c' : Tree S.R X) (h : W) : Prop where
  exits : ∀ (E : Env 𝔸 W) (D : Finset 𝔸) (q : E.Q), E.Fits h q → ∀ (N : Finset 𝔸) (q'' : E.Q)
    (o : Res 𝔸 (X × W)), M.AExitsTo E D c h q N q'' o → M.AExitsTo E D c' h q N q'' o
  covers : ∀ (E : Env 𝔸 W) (D : Finset 𝔸) (q : E.Q), E.Fits h q → ∀ q' : E.Q,
    M.ACovers E D c h q q' → M.ACovers E D c' h q q'
  divAt : ∀ (E : Env 𝔸 W) (D : Finset 𝔸) (q : E.Q), E.Fits h q → ∀ q' : E.Q,
    M.ADivAt E D c h q q' → M.ADivAt E D c' h q q'
  infs : ∀ (E : Env 𝔸 W) (D : Finset 𝔸) (q : E.Q), E.Fits h q →
    M.AInfs E D c h q → M.AInfs E D c' h q

variable {M}

/-! ## At a state -/

theorem RefAt.refl (c : Tree S.R X) (w : W) : M.RefAt c c w := by
  by_cases h : M.Faults c w
  · exact Or.inl h
  · exact Or.inr ⟨h, fun _ ho => ho, id⟩

end Machine

end SSA
