module

public import Silmaril.SSA.Krishnaswami.Thread.SegEnd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `π`-safety (notes/concurrent/model.md 5.12)

A thread tree is `π`-safe with a part if its first segment has `Ψ_π` there, each end of the first
segment that is an exit is in the postcondition, and at each end that is a thread node the generator
of the node has `π` and the clause of the node in safety holds, with `π`-safety for the continuations.

The predicate on segments and the predicate on generators are parameters: the laws of `π`-safety are
the same for `ro`, `det` and `nb`.

* `SegPred M`: a predicate on segments, `Ψ Z D c h`: the tree `c` of the model with exits in `Z`, at
  the part `h`, knowing `D`.
* `SegLaws Ψ`: what is asked of it.  It holds only of a tree that does not fault alone; it holds of
  `ret`; it has the frame; `;` and loops keep it.
* `PiSafeF`: one unfolding.  `PiSafe`: the greatest relation with it.
* `PiSafe.unfold`, `PiSafe.fold`, `PiSafe.coind`.
* `piSafe_ret`, `piSafe_thr`, `piSafe_thrF`: at an exit, at a thread node, and for a tree with no
  thread node.
* `PiSafe.conseq`: it is monotone in the postconditions.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-- A predicate on segments: on a tree of the model with exits in `Z`, at a part, knowing a set of
names. -/
abbrev SegPred (_M : Machine 𝔸 S W) : Type (u + 1) :=
  (Z : Type u) → [Nominal 𝔸 Z] → Finset 𝔸 → Tree S.R Z → W → Prop

variable (M : Machine 𝔸 S W)

/-- What is asked of a predicate on segments. -/
structure SegLaws (Ψ : SegPred M) : Prop where
  /-- it holds only of a tree that does not fault from the part alone -/
  safe : ∀ {Z : Type u} [Nominal 𝔸 Z] {D : Finset 𝔸} {c : Tree S.R Z} {h : W},
    Ψ Z D c h → ¬ M.Faults c h
  /-- it holds of `ret` -/
  ret : ∀ {Z : Type u} [Nominal 𝔸 Z] (D : Finset 𝔸) (z : Z) (h : W), Ψ Z D (Tree.ret z) h
  /-- the frame -/
  frame : ∀ {Z : Type u} [Nominal 𝔸 Z] {D : Finset 𝔸} {c : Tree S.R Z} {h g w : W},
    Ψ Z D c h → Join h g w → Ψ Z D c w
  /-- `;` keeps it: the second tree has it at each end of the first -/
  bind : ∀ {Z Z' : Type u} [Nominal 𝔸 Z] [Nominal 𝔸 Z'] {D : Finset 𝔸} {c : Tree S.R Z}
    {k : Z → Tree S.R Z'} {h : W}, Supports (↑D : Set 𝔸) c → FunSupports (↑D : Set 𝔸) k →
    Ψ Z D c h → (∀ D' z h', M.SegEnd D c h D' z h' → Ψ Z' D' (k z) h') →
    Ψ Z' D (Tree.bind c k) h
  /-- loops keep it: each round has it from the invariant, and its ends that return to the loop
  are in the invariant -/
  dagger : ∀ {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {f : X → Tree S.R (Y ⊕ X)}
    {I : Finset 𝔸 → X → W → Prop} {D₀ : Finset 𝔸}, FunSupports (↑D₀ : Set 𝔸) f →
    (∀ D x h, D₀ ⊆ D → I D x h → Supports (↑D : Set 𝔸) (f x) ∧ Ψ (Y ⊕ X) D (f x) h ∧
      ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → I D' x' h') →
    ∀ D x h, D₀ ⊆ D → I D x h → Ψ Y D (Tree.dagger f x) h

variable {Fml : Type u} [Nominal 𝔸 Fml]
  (sem : Fml → Set (Part 𝔸 W Fml)) (Ψ : SegPred M)
  (gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop) {X : Type u} [Nominal 𝔸 X]

/-- One unfolding of `π`-safety.  `Ψ` is the predicate on segments, and `gen a p` says that the
generator of the thread node `a`, at the part `p`, has `π`. -/
structure PiSafeF (R : SafeRelD 𝔸 S W Fml X) (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) : Prop where
  /-- the names known support the tree -/
  sup : Supports (↑D : Set 𝔸) c
  /-- the first segment has the predicate -/
  seg : Ψ (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1
  /-- an end that is an exit is in the postcondition -/
  exit : ∀ (D' : Finset 𝔸) (x : X) (h' : W),
    M.SegEnd D (Tree.cut c) p.1 D' (Sum.inl x) h' → (x, ((h', p.2) : Part 𝔸 W Fml)) ∈ Q D'
  /-- at an end that is a thread node, the generator has `π` and the clause of the node holds -/
  node : ∀ (D' : Finset 𝔸) (t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X) (h' : W),
    M.SegEnd D (Tree.cut c) p.1 D' (Sum.inr t) h' →
      (∀ a κ, t.1 = Tree.node a κ → gen a (h', p.2)) ∧ M.SafeDF sem R Q Sp D' t.1 (h', p.2)

/-- `π`-safety: the greatest relation with the clauses. -/
def PiSafe : SafeRelD 𝔸 S W Fml X := fun Q Sp D c p =>
  ∃ R : SafeRelD 𝔸 S W Fml X, R Q Sp D c p ∧
    ∀ Q Sp D c p, R Q Sp D c p → M.PiSafeF sem Ψ gen R Q Sp D c p

end Machine

end SSA
