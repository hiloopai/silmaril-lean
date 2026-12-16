module

public import Silmaril.SSA.Krishnaswami9BA.Thread.SafeDChoice.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefl.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Thread.TEqChoice

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqChoice.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# Refinement in equality at a type: the first segment
(notes/concurrent/equations.md 4.11, "Refinement", (b))

The choice of two thread trees `c` and `c'` is `flip` and then one of them
(`Thread/SafeDChoice.lean`).  Here: what `c ⊕ c' ≈_T c'` says.  It is one half of `≈_T` of `c`
and `c'`: the first segment of `c` is below that of `c'` along frames, with ends related by
`≈_T` (`Machine.RelHalf` at `EndRel`).  After the first thread node it is equality, not an
order.

* `RelHalf.of_step_left`, `RelHalf.of_step_right`: a step that keeps the state and makes no
  name, in every frame of the part, may be taken off the left side and put on the right side.
* `Sched.relHalf_bind`: `let b = flip(); k b` is below a tree if `k b` is, for each of the two
  results.  A run of the node is moves of the environment, the step of `flip`, and a run of
  `k b` (`Sched.show_of`); the half for `k b` is taken at the state that the moves come to.
* `Sched.relHalf_of_teq_choice`: **(b), left to right**: `c ⊕ c' ≈_T c'` gives that the first
  segment of `c` is below that of `c'`, with ends related by `≈_T`.
* `Sched.teq_choice_of_relHalf`: **(b), right to left**, for two safe trees.
  `Sched.teq_choice_iff`: both.
* `Sched.teq_of_teq_choice_thr`: **below a thread node it is equality**: if `c` and `c'` are one
  thread node with the continuations `κ` and `κ'`, then `c ⊕ c' ≈_T c'` gives `κ r ≈_T κ' r` at
  each result and each part that the clause of the node gives.
* `Sched.not_teq_ret_choice`: `ret x ≈_T ret x ⊕ ret y` is false for `x ≠ y`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W}

section Step

variable {X X' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] {ρ : Finset 𝔸 → X → X' → W → Prop}
  {s : Finset 𝔸} {h : W}

/-- A step that keeps the state and makes no name, in every frame of the part, is a run beside
an environment whose frame the part fits. -/
theorem ARuns.of_step {c c₁ : Tree S.R X} (hs : ∀ g w, Join h g w → M.Step c w ∅ c₁ w)
    (E : Env 𝔸 W) (D : Finset 𝔸) (q : E.Q) (hf : E.Fits h q) :
    M.ARuns E D c h q ∅ ∅ c₁ h q :=
  ARuns.proof_of_step hs E D q hf

/-- **A step off the left side.**  If `c` steps to `c₁` in every frame of `h`, with the state
kept and no name made, and `c` is below `c'`, then `c₁` is below `c'`. -/
theorem RelHalf.of_step_left {c c₁ : Tree S.R X} {c' : Tree S.R X'}
    (hs : ∀ g w, Join h g w → M.Step c w ∅ c₁ w) (hr : M.RelHalf ρ s c c' h) :
    M.RelHalf ρ s c₁ c' h :=
  RelHalf.proof_of_step_left hs hr

/-- **A step onto the right side.**  If `c'` steps to `c₁'` in every frame of `h`, with the
state kept and no name made, and `c` is below `c₁'`, then `c` is below `c'`. -/
theorem RelHalf.of_step_right {c : Tree S.R X} {c' c₁' : Tree S.R X'}
    (hs : ∀ g w, Join h g w → M.Step c' w ∅ c₁' w) (hr : M.RelHalf ρ s c c₁' h) :
    M.RelHalf ρ s c c' h :=
  RelHalf.proof_of_step_right hs hr

namespace Sched

variable (𝒮 : M.Sched)

/-- **The step of the node of `flip`.**  In every state the node steps to each of its two
branches; the state is kept and no name is made. -/
theorem step_node (κ : S.R 𝒮.ch → Tree S.R X) {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) (Tree.node 𝒮.ch κ)) {b : S.R 𝒮.ch} (hb : b = 𝒮.l ∨ b = 𝒮.r)
    (w : W) : M.Step (Tree.node 𝒮.ch κ) w ∅ (κ b) w :=
  proof_step_node 𝒮 κ hs hb w

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] in
/-- The node of an action is the action before its continuation. -/
theorem _root_.SSA.Tree.node_eq_op_bind (a : S.Act) (κ : S.R a → Tree S.R X) :
    Tree.node a κ = Tree.bind (Tree.op a) κ :=
  _root_.SSA.Tree.proof_node_eq_op_bind a κ

/-- **`let b = flip(); k b` is below a tree if `k b` is, for each of the two results.** -/
theorem relHalf_bind {k : S.R 𝒮.ch → Tree S.R X} {c' : Tree S.R X'}
    (H : ∀ x, x = 𝒮.l ∨ x = 𝒮.r → M.RelHalf ρ s (k x) c' h) :
    M.RelHalf ρ s (Tree.bind (Tree.op 𝒮.ch) k) c' h :=
  proof_relHalf_bind 𝒮 H

end Sched

end Step

namespace Sched

variable (𝒮 : M.Sched) {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
  {sem : Fml → Set (Part 𝔸 W Fml)} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- The first segment of `flip` before a continuation: the node `flip`, and then the first
segment of the continuation. -/
theorem cut_thrF_op_bind (k : S.R 𝒮.ch → Tree (thrSigF 𝔸 Fml S).R X) :
    Tree.cut (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) k) =
      Tree.node (R := S.R) 𝒮.ch fun b => Tree.cut (k b) :=
  proof_cut_thrF_op_bind 𝒮 k

/-- **(b), left to right.**  If the choice of `c` and `c'` is equal to `c'` at the type, the
first segment of `c` is below that of `c'` along frames, with ends related by `≈_T`. -/
theorem relHalf_of_teq_choice
    (h : M.TEqRev sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) c' p) :
    M.RelHalf (fun G e e' h' => EndRel sem (M.TEqRev sem) Q Sp G e e' (h', p.2)) D (Tree.cut c)
      (Tree.cut c') p.1 :=
  proof_relHalf_of_teq_choice 𝒮 h

/-- **(b), right to left.**  Let `c` and `c'` be safe, and let the first segment of `c` be
below that of `c'` along frames, with ends related by `≈_T`.  Then the choice of `c` and `c'`
is equal to `c'` at the type.  The postconditions are monotone in the names known. -/
theorem teq_choice_of_relHalf (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hQ : Monotone Q)
    (hSp : Monotone Sp) (hp : supp p ⊆ D) (hs : M.SafeDRev sem Q Sp D c p)
    (hs' : M.SafeDRev sem Q Sp D c' p)
    (hr : M.RelHalf (fun G e e' h' => EndRel sem (M.TEqRev sem) Q Sp G e e' (h', p.2)) D
      (Tree.cut c) (Tree.cut c') p.1) :
    M.TEqRev sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) c' p :=
  proof_teq_choice_of_relHalf 𝒮 hI hW hQ hSp hp hs hs' hr

/-- **(b).**  For two safe trees, the choice of `c` and `c'` is equal to `c'` at the type if and
only if the first segment of `c` is below that of `c'` along frames, with ends related by
`≈_T`. -/
theorem teq_choice_iff (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hQ : Monotone Q)
    (hSp : Monotone Sp) (hp : supp p ⊆ D) (hs : M.SafeDRev sem Q Sp D c p)
    (hs' : M.SafeDRev sem Q Sp D c' p) :
    M.TEqRev sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick c c')) c' p ↔
      M.RelHalf (fun G e e' h' => EndRel sem (M.TEqRev sem) Q Sp G e e' (h', p.2)) D
        (Tree.cut c) (Tree.cut c') p.1 :=
  ⟨𝒮.relHalf_of_teq_choice, 𝒮.teq_choice_of_relHalf hI hW hQ hSp hp hs hs'⟩

/-- **Below a thread node it is equality.**  Let `c` and `c'` be one thread node, with the
continuations `κ` and `κ'`.  If the choice of `c` and `c'` is equal to `c'` at the type, then
`κ r` and `κ' r` are equal at the type, at each result `r` and each part that the clause of the
node gives. -/
theorem teq_of_teq_choice_thr {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}
    (h : M.TEqRev sem Q Sp D (Tree.bind (Tree.thrF (Tree.op 𝒮.ch))
      (𝒮.pick (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
        (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ')))
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    {r : ThrKind.Ret 𝔸 k} {m : EndMode Fml} {G' : Finset 𝔸} {p' : Part 𝔸 W Fml}
    (hg : Gives sem D p k v r m G' p') :
    M.TEqRev sem (m.post Q) (m.stop sem Sp) G' (κ r) (κ' r) p' :=
  proof_teq_of_teq_choice_thr 𝒮 h hg

/-- **`ret x ≈_T ret x ⊕ ret y` is false for `x ≠ y`**: the choice has a run to `y`. -/
theorem not_teq_ret_choice {x y : X} (hxy : x ≠ y) :
    ¬ M.TEqRev sem Q Sp D (Tree.ret x)
      (Tree.bind (Tree.thrF (Tree.op 𝒮.ch)) (𝒮.pick (Tree.ret x) (Tree.ret y))) p :=
  proof_not_teq_ret_choice 𝒮 hxy

end Sched

end Machine

end SSA
