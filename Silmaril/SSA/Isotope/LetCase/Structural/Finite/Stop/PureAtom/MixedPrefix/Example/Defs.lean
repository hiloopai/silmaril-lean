module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefix.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Defs

/-! # A nested shape request after a pin and an intervening request

`look : atom → atom + unit` is declared pure; `ping : atom → atom`,
`fetch : atom → (atom × atom) + atom` and `keep : atom → unit` are requests.
Over one input atom `x`, the shared prefix `pre` is

  `case look(x) of inl y ⇒ (z ← ping(y); □) | inr _ ⇒ ()`,

a pure pin followed by an intervening request whose reply `z` is the
argument of the shape request `r ← fetch(z)` in the hole. The reply is
dispatched by its outer shape (`Shape.disp`): at `inl (a, b)` the context is
`x, y, z, b, a`, at `inr c` it is `x, y, z, c`. The branches:
- `retest`: at `inl (a, b)`, re-test the pinned key: `case look(x) of
  inl _ ⇒ keep(b) | inr _ ⇒ ()`; at `inr c`, `keep(c)`.
- `pruned`: at `inl (a, b)`, `keep(b)`; at `inr c`, `keep(c)`.
- `changed`: at `inl (a, b)`, `keep(a)`; at `inr c`, `keep(c)`.
The request `keep` depends on a nested component of the reply.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefixExample

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

/-- `(atom × atom) + atom`. -/
abbrev replyTy : Ty Unit := .coprod (.product (.base ()) (.base ())) (.base ())

inductive PxOp where
  | look
  | ping
  | fetch
  | keep
  deriving DecidableEq

instance : HasTy PxOp (Ty Unit) where
  src
    | _ => .base ()
  trg
    | .look => .coprod (.base ()) .unit
    | .ping => .base ()
    | .fetch => replyTy
    | .keep => .unit

instance : HasEff PxOp Bool where
  eff
    | .look => false
    | _ => true

theorem look_trg : instrTrg (τ := Ty Unit) PxOp.look = .coprod (.base ()) .unit := rfl

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
/-- `x, y, z`. -/
abbrev ctx3 : BoundCtx (Ty Unit) 3 := (oneAtom.snoc (.base ())).snoc (.base ())
/-- `x, y, z, b, a`: the context of the shape `inl (a, b)`. -/
abbrev ctxAB : BoundCtx (Ty Unit) 5 := (ctx3.snoc (.base ())).snoc (.base ())
/-- `x, y, z, c`: the context of the shape `inr c`. -/
abbrev ctxC : BoundCtx (Ty Unit) 4 := ctx3.snoc (.base ())

abbrev shAB : Shape replyTy := .inl (.pair (.atom ()) (.atom ()))
abbrev shC : Shape replyTy := .inr (.atom ())

/-- `case look(x) of inl y ⇒ (z ← ping(y); □) | inr _ ⇒ ()`. -/
def pre : MixedPrefix PxOp oneAtom .unit ctx3 :=
  (MixedPrefix.root.left PxOp.look (.var 0 () rfl) look_trg .unit .unit).req PxOp.ping (.var 0 () rfl)

/-- A return leaf `()`. -/
def uLeaf {n : Nat} {Γ : BoundCtx (Ty Unit) n} : LeafFill PxOp Γ .unit := ⟨0, Fin.elim0, .unit, .unit⟩

/-- `keep(v); ()`. -/
abbrev keepT {n : Nat} {Γ : BoundCtx (Ty Unit) n} (v : Symbol Γ (.base ())) : ControlTree PxOp Γ :=
  .req .keep v .leaf

/-- The branches that keep `keep(c)` at `inr c` and use `atAB` at `inl (a, b)`. -/
def branches (atAB : ControlTree PxOp ctxAB) : (s : Shape replyTy) → ControlTree PxOp (s.extend ctx3).2
  | .inl (.pair (.atom ()) (.atom ())) => atAB
  | .inr (.atom ()) => (keepT (.var 0 () rfl) : ControlTree PxOp ctxC)

/-- `case look(x) of inl _ ⇒ keep(b) | inr _ ⇒ ()`. -/
def retestAB : ControlTree PxOp ctxAB :=
  .node PxOp.look (.var 4 () rfl) look_trg (keepT (.var 2 () rfl)) .leaf

def retest : (s : Shape replyTy) → ControlTree PxOp (s.extend ctx3).2 := branches retestAB
def pruned : (s : Shape replyTy) → ControlTree PxOp (s.extend ctx3).2 := branches (keepT (.var 1 () rfl))
def changed : (s : Shape replyTy) → ControlTree PxOp (s.extend ctx3).2 := branches (keepT (.var 0 () rfl))

def retestF : ∀ s, (retest s).Fill .unit
  | .inl (.pair (.atom ()) (.atom ())) =>
      ((uLeaf (Γ := (ctxAB.snoc (.base ())).snoc .unit)), (uLeaf (Γ := ctxAB.snoc .unit)))
  | .inr (.atom ()) => uLeaf (Γ := ctxC.snoc .unit)

def prunedF : ∀ s, (pruned s).Fill .unit
  | .inl (.pair (.atom ()) (.atom ())) => uLeaf (Γ := ctxAB.snoc .unit)
  | .inr (.atom ()) => uLeaf (Γ := ctxC.snoc .unit)

def changedF : ∀ s, (changed s).Fill .unit
  | .inl (.pair (.atom ()) (.atom ())) => uLeaf (Γ := ctxAB.snoc .unit)
  | .inr (.atom ()) => uLeaf (Γ := ctxC.snoc .unit)

/-- `r ← fetch(z)` followed by the dispatch to the given branches. -/
abbrev hole (T : (s : Shape replyTy) → ControlTree PxOp (s.extend ctx3).2)
    (F : ∀ s, (T s).Fill .unit) : Tm Empty PxOp 3 :=
  .let₁ (.op .fetch (.bv 0)) (Shape.disp replyTy ctx3 (fun s => (T s).term (F s)))

/-- The whole program. -/
abbrev prog (T : (s : Shape replyTy) → ControlTree PxOp (s.extend ctx3).2)
    (F : ∀ s, (T s).Fill .unit) : Tm Empty PxOp 1 :=
  pre.fill (hole T F)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MixedPrefixExample
