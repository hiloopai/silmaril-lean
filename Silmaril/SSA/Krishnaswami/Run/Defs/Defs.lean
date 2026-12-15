module

public import Silmaril.SSA.Krishnaswami.Nom.Restriction.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Action.Thms
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Defs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# States, steps, runs and outcomes (lab-assertions-theory.md 3.1; lab-assertions.md 5.3)

Definitions only.

* `SepAlg W`: the interface of states.  A separation algebra given by a relation
  `Join h g w`, "`w` is `h · g`": it has a unit, and is commutative, associative, functional and
  cancellative.  `NomSepAlg 𝔸 W` adds that `W` is a nominal set and the join is equivariant;
  the unit is then fixed by every permutation (`NomSepAlg.smul_emp`).  (W1) is the separate property `NomSepAlg.W1`.
* `Avoids B x`: the finite set `B` is disjoint from some finite support of `x`.  For an `x` with
  finite support this is `B ∩ supp x = ∅` (`avoids_iff`).  It is stated this way because a tree
  need not have finite support.
* `Machine 𝔸 S W`: a step for each action instance, from a state: a fault, or a set of
  outcomes `νB. (b, w')`.
* `Machine.Step`: one step of a run, with the names it makes private.
* `Exits`, `Faults`, `Blocked`, `Diverges`: the four ways a run ends.  `Diverges` is a greatest
  fixed point, so it covers the infinite runs and the runs that reach `⊥`.
* `out`: a fault, or the outcomes of the runs that exit, with `⊥` if a run diverges.
* `Triple`, `TripleTotal`, `Agree`: `c : S ⟶ 𝒬`, `c : S ⟶↓ 𝒬` and `c ≈ c' on S`.

A run of the note is a sequence of configurations.  Here there is no such object: each way
of ending is a predicate on the first configuration.
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

/-! ## States -/

/-- A separation algebra, given by the relation `Join h g w`: `w` is the join of `h` and `g`. -/
class SepAlg (W : Type*) where
  /-- `w` is `h · g` -/
  Join : W → W → W → Prop
  /-- the unit -/
  emp : W
  join_comm {h g w : W} : Join h g w → Join g h w
  join_assoc {a b c ab abc : W} : Join a b ab → Join ab c abc → ∃ bc, Join b c bc ∧ Join a bc abc
  join_emp (h : W) : Join h emp h
  /-- `·` is a partial function -/
  join_func {h g w w' : W} : Join h g w → Join h g w' → w = w'
  /-- `·` is cancellative -/
  join_cancel {h h' g w : W} : Join h g w → Join h' g w → h = h'

/-- A nominal separation algebra: the states are a nominal set, and the join and the unit are
equivariant. -/
class NomSepAlg (𝔸 : Type*) (W : Type*) extends Nominal 𝔸 W, SepAlg W where
  join_smul (π : FinPerm 𝔸) {h g w : W} : Join h g w → Join (π • h) (π • g) (π • w)

/-- (W1) `supp (h · g) = supp h ∪ supp g`. -/
def NomSepAlg.W1 (𝔸 : Type*) (W : Type*) [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] : Prop :=
  ∀ h g w : W, SepAlg.Join h g w → supp (𝔸 := 𝔸) w = supp h ∪ supp g

/-! ## Avoiding -/

/-- `B` avoids `x`: it is disjoint from some finite support of `x`. -/
def Avoids {𝔸 : Type*} {X : Type*} [MulAction (FinPerm 𝔸) X] (B : Finset 𝔸) (x : X) : Prop :=
  ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x ∧ Disjoint B s

/-! ## Steps -/

variable (𝔸 : Type*) [DecidableEq 𝔸] [Infinite 𝔸] (S : ActSig.{u}) (W : Type u)
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-- The step of each action instance from a state: `none` is a fault, and `some O` is the set
of outcomes `νB. (b, w')`. -/
structure Machine where
  step : (a : S.Act) → W → Option (Set (Res 𝔸 (S.Ret a.kind × W)))

namespace Machine

variable {𝔸 S W} (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]

/-- One step of a run.  The tree is a node `a ▹ κ`; the step of `a` does not fault; and
`(B, (b, w'))` represents one of its outcomes, with `B` among the names of `(b, w')` and
avoiding the tree and the state. -/
def Step (c : Tree S.R X) (w : W) (B : Finset 𝔸) (c' : Tree S.R X) (w' : W) : Prop :=
  ∃ (a : S.Act) (κ : S.R a → Tree S.R X) (O : Set (Res 𝔸 (S.Ret a.kind × W))) (b : S.Ret a.kind),
    c = Tree.node a κ ∧ M.step a w = some O ∧ Res.mk B (b, w') ∈ O ∧
      B ⊆ supp (b, w') ∧ Avoids B c ∧ Disjoint B (supp w) ∧ c' = κ b

/-- One step, with the names it shows: `N` is the set of the names of the result of the action
and of the state after.  They include `B`.  A machine whose actions invent no name shows only
names of the tree, of the state before and of `B`; in general it may show any name. -/
def StepN (c : Tree S.R X) (w : W) (B N : Finset 𝔸) (c' : Tree S.R X) (w' : W) : Prop :=
  ∃ (a : S.Act) (κ : S.R a → Tree S.R X) (O : Set (Res 𝔸 (S.Ret a.kind × W))) (b : S.Ret a.kind),
    c = Tree.node a κ ∧ M.step a w = some O ∧ Res.mk B (b, w') ∈ O ∧
      B ⊆ supp (b, w') ∧ Avoids B c ∧ Disjoint B (supp w) ∧ c' = κ b ∧ N = supp (b, w')

/-- A run of `c` from `w` exits at `x` in the state `w'`, having made the names `B` private.  Its
outcome is `νB. (x, w')`. -/
inductive Exits : Tree S.R X → W → Finset 𝔸 → X → W → Prop
  | ret (x : X) (w : W) : Exits (Tree.ret x) w ∅ x w
  | step {c c' : Tree S.R X} {w w' w'' : W} {B B' : Finset 𝔸} {x : X} :
      M.Step c w B c' w' → Exits c' w' B' x w'' → Exits c w (B ∪ B') x w''

/-- Some run of `c` from `w` reaches the configuration `(c', w')`. -/
inductive Reaches : Tree S.R X → W → Tree S.R X → W → Prop
  | refl (c : Tree S.R X) (w : W) : Reaches c w c w
  | step {c c' c'' : Tree S.R X} {w w' w'' : W} {B : Finset 𝔸} :
      M.Step c w B c' w' → Reaches c' w' c'' w'' → Reaches c w c'' w''

/-- Some run of `c` from `w` faults: it reaches a node whose step is a fault. -/
def Faults (c : Tree S.R X) (w : W) : Prop :=
  ∃ c' w' a κ, M.Reaches c w c' w' ∧ c' = Tree.node a κ ∧ M.step a w' = none

/-- Some run of `c` from `w` is blocked: it reaches a node whose step has no outcome. -/
def Blocked (c : Tree S.R X) (w : W) : Prop :=
  ∃ c' w' a κ, M.Reaches c w c' w' ∧ c' = Tree.node a κ ∧ M.step a w' = some ∅

/-- Some run of `c` from `w` diverges: it reaches `⊥`, or it is infinite.  The greatest set of
configurations each of which is `⊥` or has a step into the set. -/
def Diverges (c : Tree S.R X) (w : W) : Prop :=
  ∃ D : Tree S.R X → W → Prop, D c w ∧
    ∀ c w, D c w → c = ⊥ ∨ ∃ B c' w', M.Step c w B c' w' ∧ D c' w'

open Classical in
/-- `out(c, w)`: `none` is a fault.  Otherwise the set has the outcome of every run that
exits, and `none`, for `⊥`, if some run diverges. -/
noncomputable def out (c : Tree S.R X) (w : W) : Option (Set (Option (Res 𝔸 (X × W)))) :=
  if M.Faults c w then none
  else some {o | (∃ B x w', M.Exits c w B x w' ∧ o = some (Res.mk B (x, w'))) ∨
    (M.Diverges c w ∧ o = none)}

/-- `c : S ⟶ 𝒬`.  From a state `h · g` with `h ∈ S`, no run of `c` faults, and every outcome is
`νB. (x, h' · g)` with `B` avoiding `g` and `𝒬`, and `(x, h') ∈ 𝒬`. -/
def Triple (c : Tree S.R X) (P : Set W) (Q : Set (X × W)) : Prop :=
  ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → ¬ M.Faults c w ∧
    ∀ B x w', M.Exits c w B x w' → ∃ B₁ x₁ h' w₁, Res.mk B (x, w') = Res.mk B₁ (x₁, w₁) ∧
      Disjoint B₁ (supp g) ∧ Avoids B₁ Q ∧ SepAlg.Join h' g w₁ ∧ (x₁, h') ∈ Q

/-- `c : S ⟶↓ 𝒬`: moreover no run diverges or is blocked. -/
def TripleTotal (c : Tree S.R X) (P : Set W) (Q : Set (X × W)) : Prop :=
  M.Triple c P Q ∧ ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → ¬ M.Diverges c w ∧ ¬ M.Blocked c w

/-- `c ≈ c' on S`: the two trees have the same `out` from every state `h · g` with `h ∈ S`. -/
def Agree (c c' : Tree S.R X) (P : Set W) : Prop :=
  ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → M.out c w = M.out c' w

end Machine

end SSA
