module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Invert.Defs
public import Silmaril.SSA.Isotope.LetIter.Regroup.Chain.Defs
public import Silmaril.SSA.Isotope.LetCase.Categorical.Defs

/-! # Typed chains of one-request LetCase phases

A batched loop on the state `S` runs, in every iteration, the phases

`p₀ : S ⊢ B + M₁`, `p₁ : M₁ ⊢ B + M₂`, …, `q : L ⊢ B + S`.

Each phase is closed, loop-free LetCase code over one bound variable, given
with its exact derivation. In LetCase terms:

- `PChain B A L`: the phases before the last one, with their derivations.
  It starts at `A`, and its last continuation type `L` is the input of the
  last phase `q`. The intermediate types `M` are explicit.
- `PChain.toChain pc q`: the embedded LetIter chain (#7888), so
  `(pc.toChain q).batch` is the batched body.
- `PChain.state X pc = ((X + M₁) + …) + M_k`: the phase-split state.
- `PChain.Enum`: every intermediate type is an enumeration type.
- `PhaseOneStep pe d`: **the per-phase witness**. In every choice model the
  run of `d` from every input `x` is one visible request `req x`. Its
  completed event `e` then determines a result `K x e`: exit `inl b`, or
  the next phase's input `inr m`.
- `PChain.Steps pe pc`: every phase of `pc` has such a witness.
- `oneExchange req K x`: that run shape, with input and result types allowed to
  differ. `oneStep` (#7802) is the special case where the continuation is
  the input type.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent choiceModel mrun pending)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

/-- One visible request, then a pure result keyed by the completed event. -/
noncomputable def oneExchange {X Y : Type} (req : X → CCall α Φ) (K : X → CEvent α Φ → Y) (x : X) : CObs α Φ Y :=
  pending (req x).generator (req x).argument >>= fun y => pure (K x ⟨(req x).generator, (req x).argument, y⟩)

/-- **The per-phase witness**: every run of the phase is one visible request
followed by a pure exit-or-next result. -/
def PhaseOneStep (pe : ε) {A T : Ty α} {t : LTm 1} (d : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) t T) :
    Prop :=
  ∃ (req : CVal α Φ A → CCall α Φ) (K : CVal α Φ A → CEvent α Φ → CVal α Φ T),
    ∀ ch x, mrun (choiceModel pe ch) d (env₀.snoc x) = oneExchange req K x

variable (α Φ) in
/-- The phases before the last one, from input `A` to the last phase's input `L`. -/
inductive PChain (B : Ty α) : Ty α → Ty α → Type where
  | nil {A : Ty α} : PChain B A A
  | cons {A M L : Ty α} {p : LetCase.LocallyNameless.Tm Empty Φ 1}
      (dp : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
        ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) p (.coprod B M))
      (c : PChain B M L) : PChain B A L

namespace PChain

variable {B : Ty α}

/-- The embedded LetIter chain, ending with the phase `q`. -/
def toChain {A L : Ty α} : PChain α Φ B A L → LTm 1 → LetIter.LocallyNameless.Regroup.Chain (Ty α) Empty Φ
  | .nil, q => .last (Morphism.CaseIter.embed q)
  | @PChain.cons _ _ _ _ _ M _ p _ c, q => .cons (Morphism.CaseIter.embed p) M (c.toChain q)

/-- The phase-split state with base `X`: `((X + M₁) + …) + M_k`. -/
def state {A L : Ty α} : Ty α → PChain α Φ B A L → Ty α
  | X, .nil => X
  | X, @PChain.cons _ _ _ _ _ M _ _ _ c => c.state (.coprod X M)

/-- Every intermediate type is an enumeration type. -/
def Enum {A L : Ty α} : PChain α Φ B A L → Prop
  | .nil => True
  | @PChain.cons _ _ _ _ _ M _ _ _ c => IsEnum M ∧ c.Enum

/-- Every phase has a one-request witness. -/
def Steps (pe : ε) {A L : Ty α} : PChain α Φ B A L → Prop
  | .nil => True
  | .cons dp c => PhaseOneStep pe dp ∧ c.Steps pe

end PChain

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
