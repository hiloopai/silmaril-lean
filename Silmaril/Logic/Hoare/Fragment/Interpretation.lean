module

public import Silmaril.Logic.Hoare.Fragment.Rules
public import Silmaril.Logic.Hoare.Fragment.Routing
public import Silmaril.Logic.Hoare.Typed.Pointwise.Thms

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed

open Algebra
universe s

/-- Interpret code in a backend's choice of boundary states and
nonlocal exits. The latter can be a dependent sum of labels and
their block arguments, return values or other control transfers. -/
structure Interpretation (P : Program) [Algebra P] where
  State : P.Output → Type s
  Escape : Type s
  eval {i o} : P.Code i o → State (out i) → Behavior (State o ⊕ Escape)

variable {P : Program} [Algebra P] (M : Interpretation P)

/-- The two obligations for transferring the semantic algebra and
Hoare rules to raw fragment syntax. -/
class Compositional : Prop where
  skip {i} (x : M.State (out i)) : M.eval (Algebra.skip i) x = .done (.inl x)
  seq {i j o} (a : P.Code i (out j)) (b : P.Code j o) (x : M.State (out i)) :
    M.eval (Algebra.seq a b) x = (M.eval a x).andThen (M.eval b)

namespace Interpretation

abbrev Entry (i : P.Input) := M.State (out i)
abbrev Exit (o : P.Output) := M.State o ⊕ M.Escape

/-- Relational postconditions may mention the original entry. -/
abbrev Post (i : P.Input) (o : P.Output) := M.Entry i → Set (M.Exit o)

@[implicit_reducible] def model : Pointwise P where
  State := M.Entry
  Post := M.Post
  valid c Q x := (M.eval c x).liberal (fun z => z ∈ Q x)
  ends c x := (M.eval c x).progress

abbrev logic := M.model.logic

@[reducible] instance : HasHoareLogic P M := ⟨M.logic⟩

instance (i : P.Input) : Std.Antisymm (α := M.logic.Pre i) (· ≤ ·) :=
  ⟨fun _ _ => Set.Subset.antisymm⟩

instance : PostMono M.logic where
  mono h e x hx := Behavior.all_mono _ _ _ (fun _ hz => e x hz) (h x hx)

variable {i j : P.Input} {o : P.Output}

/-- Compose assertions across the boundary. For the sequel, the
intermediate state becomes the old state. For an escape, the old
state and the exit must satisfy the final postcondition immediately. -/
structure Compatible (q : M.Post i (out j)) (r : Set (M.Entry j))
    (s : M.Post j o) (t : M.Post i o) : Prop where
  enter {x y} : Sum.inl y ∈ q x → y ∈ r
  finish {x y z} : Sum.inl y ∈ q x → z ∈ s y → z ∈ t x
  escape {x e} : Sum.inr e ∈ q x → Sum.inr e ∈ t x

/-- The exact intermediate postcondition retains the first entry,
including when the sequel is evaluated at a different intermediate state. -/
def before (b : P.Code j o) (fault nonprogress : Prop) (Q : M.Post i o) :
    M.Post i (out j) :=
  fun x => {y | Behavior.before (M.eval b) fault nonprogress (fun z => z ∈ Q x) y}

theorem total_iff (p : Set (M.Entry i)) (c : P.Code i o) (Q : M.Post i o) :
    TotalCorrectness M.logic p c Q ↔ ∀ x ∈ p, (M.eval c x).total (fun z => z ∈ Q x) :=
  ⟨fun h x hx => (Behavior.total_iff _ _).2 ⟨h.1 x hx, h.2 x hx⟩,
    fun h => ⟨fun x hx => ((Behavior.total_iff _ _).1 (h x hx)).1,
      fun x hx => ((Behavior.total_iff _ _).1 (h x hx)).2⟩⟩

theorem total_has_exit {p : Set (M.Entry i)} {c : P.Code i o} {Q : M.Post i o}
    (h : TotalCorrectness M.logic p c Q) {x : M.Entry i} (hx : x ∈ p) :
    ∃ z, some (.returned z) ∈ (M.eval c x).val.run ∧ z ∈ Q x :=
  Behavior.total_has_exit _ ((M.total_iff p c Q).1 h x hx)

end Interpretation

end Silmaril.Logic.Hoare.Fragment
