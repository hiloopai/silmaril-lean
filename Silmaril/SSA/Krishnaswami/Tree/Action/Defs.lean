module

public import Silmaril.SSA.Krishnaswami.Tree.Basic.Thms
public import Silmaril.SSA.Krishnaswami.Nom.Support.Thms
public import Mathlib.Algebra.Group.Action.Sum

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Action.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The action of the permutations on trees (lab-assertions-theory.md 2.2, 2.3 (d))

To permute a tree one has to permute actions and their results.  An action is given here as
a *kind* with an argument: the kind says what the action is and fixes the type of its
results, and the names are in the argument.  In `lab-assertions.md` 5.2 the kinds are the
actions `f` of the signature, `new`, and `inhale`, `exhale` and `observe` at each sort; the
arguments are a value, nothing, and a family of sets of states.

* `ActSig`: kinds, with a type of arguments and a type of results for each.
* `Tree.instMulAction`: the action on trees, `(π • c) p = π • c (π⁻¹ • p)`.
* `smul_ret`, `smul_bind`, `smul_bot`, `smul_node`: the operations are equivariant.

Nothing here asks for finite support.
-/

@[expose] public section

universe u

namespace SSA

open Nom OmegaCompletePartialOrder

/-- A signature of actions: kinds, and for each kind the type of arguments and of results. -/
structure ActSig where
  /-- what the action is -/
  Kind : Type u
  /-- its arguments, which may contain names -/
  Arg : Kind → Type u
  /-- its results -/
  Ret : Kind → Type u

namespace ActSig

/-- An action instance: a kind and an argument. -/
@[ext]
structure Act (S : ActSig.{u}) : Type u where
  kind : S.Kind
  arg : S.Arg kind

/-- The results of an action instance. -/
abbrev R (S : ActSig.{u}) : S.Act → Type u := fun a => S.Ret a.kind

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]

instance : MulAction (FinPerm 𝔸) S.Act where
  smul π a := ⟨a.kind, π • a.arg⟩
  one_smul a := by
    change (⟨a.kind, (1 : FinPerm 𝔸) • a.arg⟩ : S.Act) = a
    rw [one_smul]
  mul_smul π σ a := by
    change (⟨a.kind, (π * σ) • a.arg⟩ : S.Act) = ⟨a.kind, π • σ • a.arg⟩
    rw [mul_smul]

@[simp] theorem smul_kind (π : FinPerm 𝔸) (a : S.Act) : (π • a).kind = a.kind := rfl

@[simp] theorem smul_arg (π : FinPerm 𝔸) (a : S.Act) : (π • a).arg = π • a.arg := rfl

/-- Action instances are a nominal set when the arguments are. -/
instance {𝔸 : Type*} {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] : Nominal 𝔸 S.Act where
  exists_supports a := by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := 𝔸) a.arg
    exact ⟨s, fun π hπ => Act.ext rfl (heq_of_eq (hs π hπ))⟩

/-- A cast of a result along an equation between two actions of one kind does nothing. -/
theorem cast_ret {k : S.Kind} {v v' : S.Arg k} (h : (⟨k, v⟩ : S.Act) = ⟨k, v'⟩) (r : S.Ret k) :
    (h ▸ (r : S.R ⟨k, v⟩) : S.R ⟨k, v'⟩) = r := by
  cases h; rfl

end ActSig

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X Y : Type u} [MulAction (FinPerm 𝔸) X]
  [MulAction (FinPerm 𝔸) Y]

namespace Raw

/-- The action on one step of a path: an action instance with one of its results. -/
def permStep (π : FinPerm 𝔸) (s : Σ a : S.Act, S.R a) : Σ a : S.Act, S.R a :=
  ⟨π • s.1, (π • (s.2 : S.Ret s.1.kind) : S.Ret s.1.kind)⟩

@[simp] theorem permStep_fst (π : FinPerm 𝔸) (s : Σ a : S.Act, S.R a) :
    (permStep π s).1 = π • s.1 := rfl

/-- The action on labellings. -/
def perm (π : FinPerm 𝔸) (t : Raw S.R X) : Raw S.R X :=
  fun p => (t (p.map (permStep π⁻¹))).map (π • ·)

end Raw

end SSA
