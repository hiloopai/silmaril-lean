module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Invert.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Defs

/-! # Loop steps with a closed silent set

`oneStepS req K stay x` is a loop step in the finite-history monad `CObs`.
- If `req x = some c`, it makes the visible request `c` and continues purely
  by `K x e` on the completed event `e`: `inl b` exits with `b`, `inr t`
  continues at `t`. This is #7930's `oneStep`.
- If `req x = none`, the state is *silent*: the step makes no request and
  moves to the state `stay x`.

`SilentClosed req stay`: a silent state only moves to silent states. A
canonical spin `br spin ()` is the one-state case. Silent transients, which
leave the silent set, are excluded.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CObs CCall CEvent pending)

variable {α Φ : Type} [HasTy Φ (Ty α)] {B S : Type}

/-- One visible request, or a silent move. -/
noncomputable def oneStepS (req : S → Option (CCall α Φ)) (K : S → CEvent α Φ → B ⊕ S) (stay : S → S) (x : S) :
    CObs α Φ (B ⊕ S) :=
  match req x with
  | some c => pending c.generator c.argument >>= fun y => pure (K x ⟨c.generator, c.argument, y⟩)
  | none => pure (.inr (stay x))

/-- A block-level step: one visible request then a pure result, or a pure
result with no request. -/
noncomputable def exchS {X Y : Type} (req : X → Option (CCall α Φ)) (K : X → CEvent α Φ → Y) (st : X → Y) (x : X) :
    CObs α Φ Y :=
  match req x with
  | some c => pending c.generator c.argument >>= fun y => pure (K x ⟨c.generator, c.argument, y⟩)
  | none => pure (st x)

/-- Silent states move only to silent states. -/
def SilentClosed (req : S → Option (CCall α Φ)) (stay : S → S) : Prop :=
  ∀ x, req x = none → req (stay x) = none


variable {ε : Type} [HasEff Φ ε] {blocks exits : Nat} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}

/-- **Rows with a closed silent set.** Every visible row makes one request
per run (#7926's `PhaseOneStep`). Every silent row is one jump, with an
operation-free payload, to a silent row; a canonical spin `br spin ()` is
the smallest case. -/
structure SpinRows (pe : ε) {g : FiniteCFG Φ blocks exits 0} (w : Witness g BoundCtx.nil R D)
    (silent : Fin blocks → Bool) : Prop where
  visible : ∀ j, silent j = false → PhaseOneStep pe (w.block j).letD
  forward : ∀ j, silent j = true →
    ∃ t a, silent t = true ∧ g.block j = .br (Fin.castAdd exits t) a ∧ opFree a = true

/-- The syntactic form: visible rows are `let₁ (op f x) k` blocks with
operation-free `x` and `k` (`oneRequestBlock`). -/
def SpinRowsSyn (g : FiniteCFG Φ blocks exits 0) (silent : Fin blocks → Bool) : Prop :=
  (∀ j, silent j = false → oneRequestBlock (g.block j) = true) ∧
  ∀ j, silent j = true → ∃ t a, silent t = true ∧ g.block j = .br (Fin.castAdd exits t) a ∧ opFree a = true

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
