module

public import Silmaril.SSA.Krishnaswami9BA.Iter.Syntax.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/ThrSig.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# The signature with the thread operations (notes/concurrent/bridge.md 2.2)

The eight thread nodes are first order: each has an argument and a result at a type over the base
types `Tid` and `Lock`.  So they are actions of a signature.

* `Sig.ext S E src trg`: `S` with more actions.  It has the base types and the pure instructions of
  `S`, so the types and the contexts of the two are the same.
* `ThrOp`, `ThrOp.src`, `ThrOp.trg`: the eight operations and their types.  `fork : 1 → Tid + 1`,
  `stop : 1 → 0`, `join, detach : Tid → 1`, `newlock : 1 → Lock`,
  `acquire, release, destroy : Lock → 1`.
* `Sig.withThr S tid lck`: `S` with the eight operations.
* `Var.lift`, `Var.unlift`, `Tm.lift`: a variable and a term over `S` are over `S.ext …`.  No type
  changes, so there is no cast.
-/

@[expose] public section

namespace SSA

/-- A signature with more actions.  The base types and the pure instructions are those of `S`. -/
@[reducible]
def Sig.ext (S : Sig) (E : Type) (src trg : E → SSA.Ty S.Base) : Sig where
  Base := S.Base
  POp := S.POp
  EOp := S.EOp ⊕ E
  psrc := S.psrc
  ptrg := S.ptrg
  esrc := Sum.elim S.esrc src
  etrg := Sum.elim S.etrg trg

/-- The eight thread operations. -/
inductive ThrOp : Type
  | fork | stop | join | detach | newlock | acquire | release | destroy
  deriving DecidableEq

/-- The type of the argument of a thread operation. -/
@[reducible]
def ThrOp.src {B : Type} (tid lck : B) : ThrOp → Ty B
  | .fork => .unit
  | .stop => .unit
  | .join => .base tid
  | .detach => .base tid
  | .newlock => .unit
  | .acquire => .base lck
  | .release => .base lck
  | .destroy => .base lck

/-- The type of the result of a thread operation.  `fork` gives the id of the child to the parent
and `()` to the child. -/
@[reducible]
def ThrOp.trg {B : Type} (tid lck : B) : ThrOp → Ty B
  | .fork => .sum (.base tid) .unit
  | .stop => .zero
  | .join => .unit
  | .detach => .unit
  | .newlock => .base lck
  | .acquire => .unit
  | .release => .unit
  | .destroy => .unit

/-- `S` with the eight thread operations, for the base types `tid` and `lck`. -/
@[reducible]
def Sig.withThr (S : Sig) (tid lck : S.Base) : Sig :=
  S.ext ThrOp (ThrOp.src tid lck) (ThrOp.trg tid lck)

variable {S : Sig} {E : Type} {src trg : E → SSA.Ty S.Base}

/-- A variable over `S`, over the signature with more actions. -/
def Var.lift : {Γ : Ctx S} → {A : S.Ty} → Var Γ A → Var (S := S.ext E src trg) Γ A
  | _, _, .z => .z
  | _, _, .s x => .s x.lift

/-- A variable over the signature with more actions is one over `S`. -/
def Var.unlift : {Γ : Ctx S} → {A : S.Ty} → Var (S := S.ext E src trg) Γ A → Var (S := S) Γ A
  | _, _, .z => .z
  | _, _, .s x => .s x.unlift

@[simp] theorem Var.unlift_lift : {Γ : Ctx S} → {A : S.Ty} → (x : Var Γ A) →
    (x.lift (E := E) (src := src) (trg := trg)).unlift = x
  | _, _, .z => rfl
  | _, _, .s x => congrArg Var.s (Var.unlift_lift x)

@[simp] theorem Var.lift_unlift : {Γ : Ctx S} → {A : S.Ty} →
    (x : Var (S := S.ext E src trg) Γ A) → x.unlift.lift = x
  | _, _, .z => rfl
  | _, _, .s x => congrArg Var.s (Var.lift_unlift x)

/-- A term over `S`, over the signature with more actions. -/
def Tm.lift : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → Tm S ε Γ A → Tm (S.ext E src trg) ε Γ A
  | _, _, _, .var x => .var x.lift
  | _, _, _, .pop p a => .pop (S := S.ext E src trg) p a.lift
  | _, _, _, .eop f a => .eop (S := S.ext E src trg) (.inl f) a.lift
  | _, _, _, .let_ a b => .let_ a.lift b.lift
  | _, _, _, .unit => .unit
  | _, _, _, .pair a b => .pair a.lift b.lift
  | _, _, _, .letpair a c => .letpair a.lift c.lift
  | _, _, _, .inl a => .inl a.lift
  | _, _, _, .inr a => .inr a.lift
  | _, _, _, .case a b c => .case a.lift b.lift c.lift
  | _, _, _, .abort a => .abort a.lift
  | _, _, _, .iter a b => .iter a.lift b.lift

end SSA
