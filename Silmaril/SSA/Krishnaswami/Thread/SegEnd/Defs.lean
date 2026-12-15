module

public import Silmaril.SSA.Krishnaswami.Thread.Cut.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Safe.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SegEnd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The ends of a segment (notes/concurrent/model.md 5.12)

A segment is a tree of the model.  An end of it from a part `h` is an exit that a run of it reaches,
with the part there, where the frame may be another state at each step.  The names are those of
safety: a step makes only names that are not known, and the names of the states that the run has
seen are known after.

* `SegEnd D c h D' z h'`: from `h`, knowing `D`, the segment `c` has the end `z` at `h'`, knowing `D'`.
* `SegEnd.bind`, `SegEnd.of_bind`: the ends of `c ; k`.
* `Rounds`, `SegEnd.of_dagger_bind`: the ends of a loop, by rounds.
* `SegEnd.unframe`: an end from `h · f` is an end from `h`, beside `f`, for a tree that does not fault
  from `h` alone, in a machine whose actions keep the frame.
* `ExitsAv.segEnd`: a run in one frame, with names that avoid those known and shown, is an end.
* `SegEnd.thr_of_cut`: an end of a first segment that is not an exit is a thread node.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- From the part `h`, knowing `D`, the segment `c` has the end `z` at the part `h'`, knowing `D'`.
Each step is taken in some frame. -/
inductive SegEnd : Finset 𝔸 → Tree S.R Z → W → Finset 𝔸 → Z → W → Prop
  | ret (D : Finset 𝔸) (z : Z) (h : W) : SegEnd D (Tree.ret z) h D z h
  | step {D D' : Finset 𝔸} {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree S.R Z}
      {h g w w' h' h'' : W} {B : Finset 𝔸} {b : S.Ret k} {z : Z} :
      Join h g w → M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D → Join h' g w' →
      SegEnd (D ∪ supp w ∪ supp (b, w')) (κ b) h' D' z h'' →
      SegEnd D (Tree.node (R := S.R) ⟨k, v⟩ κ) h D' z h''

variable {M}

/-! ## Loops -/

variable (M) in
/-- The ends of a loop, by rounds: finitely many rounds that return to the loop, and one that
leaves it. -/
inductive Rounds (f : X → Tree S.R (Y ⊕ X)) : Finset 𝔸 → X → W → Finset 𝔸 → Y → W → Prop
  | last {D D' : Finset 𝔸} {x : X} {y : Y} {h h' : W} :
      M.SegEnd D (f x) h D' (Sum.inl y) h' → Rounds f D x h D' y h'
  | next {D D₁ D' : Finset 𝔸} {x x₁ : X} {y : Y} {h h₁ h' : W} :
      M.SegEnd D (f x) h D₁ (Sum.inr x₁) h₁ → Rounds f D₁ x₁ h₁ D' y h' → Rounds f D x h D' y h'

end Machine

end SSA
