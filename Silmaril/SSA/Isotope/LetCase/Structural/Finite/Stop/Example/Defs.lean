module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs

/-! # A signature with a sum-valued request and two halting requests -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

/-- `ask` answers with a bit; `stop b` never answers. -/
inductive Op where
  | ask
  | stop (bit : Bool)
  deriving DecidableEq

instance : HasTy Op Types where
  src _ := .unit
  trg
    | .ask => .coprod .unit .unit
    | .stop _ => .empty

/-- Abort on the empty reply of `stop b` directly. -/
def halt (bit : Bool) : Term Op 0 := .abort (.op (.stop bit) .unit)

def haltDerivation (bit : Bool) :
    Derivation Op (Γ₀ (α := Empty)) .nil (halt bit) (.unit : Types) :=
  .abort (.op (f := Op.stop bit) .unit)

/-- Bind the empty reply of `stop b`, then abort on the bound variable. -/
def haltSequenced (bit : Bool) : Term Op 0 := .let₁ (.op (.stop bit) .unit) (.abort (.bv 0))

def haltSequencedDerivation (bit : Bool) :
    Derivation Op (Γ₀ (α := Empty)) .nil (haltSequenced bit) (.unit : Types) :=
  .let₁ (.op (f := Op.stop bit) .unit) (.abort .bv)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example

open LocallyNameless (Derivation Tm)

/-- One atom sort. `use` consumes an atom and `halt` never answers. -/
inductive AtomOp where
  | use
  | halt
  deriving DecidableEq

instance : HasTy AtomOp (Ty Unit) where
  src
    | .use => .base ()
    | .halt => .unit
  trg
    | .use => .unit
    | .halt => .empty

/-- Two atom slots. -/
abbrev twoAtoms : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc (.base ())).snoc (.base ())

/-- Use the older or the newer atom. -/
def useSlot (i : Fin 2) : Tm Empty AtomOp 2 := .op .use (.bv i)

def useDerivation (i : Fin 2) :
    Derivation AtomOp (Ctx.nil : Ctx Empty (Ty Unit)) twoAtoms (useSlot i) (.unit : Ty Unit) :=
  .op (f := AtomOp.use) (varDerivation (Φ := AtomOp) i (by fin_cases i <;> rfl))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example

open LocallyNameless (Derivation Tm)

/-- `fresh` answers with an atom; `consume` takes one. -/
inductive ReplyOp where
  | fresh
  | consume
  deriving DecidableEq

instance : HasTy ReplyOp (Ty Unit) where
  src
    | .fresh => .unit
    | .consume => .base ()
  trg
    | .fresh => .base ()
    | .consume => .unit

/-- One atom slot. -/
abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- Request an atom and consume the reply. -/
def consumeReply : Tm Empty ReplyOp 1 := .let₁ (.op .fresh .unit) (.op .consume (.bv 0))

/-- Request an atom and consume the input instead. -/
def consumeInput : Tm Empty ReplyOp 1 := .let₁ (.op .fresh .unit) (.op .consume (.bv 1))

def consumeReplyDerivation :
    Derivation ReplyOp (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom consumeReply (.unit : Ty Unit) :=
  .let₁ (.op (f := ReplyOp.fresh) .unit)
    (.op (f := ReplyOp.consume) (varDerivation (Φ := ReplyOp) 0 rfl))

def consumeInputDerivation :
    Derivation ReplyOp (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom consumeInput (.unit : Ty Unit) :=
  .let₁ (.op (f := ReplyOp.fresh) .unit)
    (.op (f := ReplyOp.consume) (varDerivation (Φ := ReplyOp) 1 rfl))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example

open LocallyNameless (Derivation Tm)

/-- One slot holding a pair of atoms: not layered. -/
abbrev pairAtoms : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.product (.base ()) (.base ()))

/-- Destructure the pair and consume its first or its second atom. -/
def consumeComponent (i : Fin 2) : Tm Empty ReplyOp 1 :=
  .let₂ (.bv 0) (.op .consume (.bv (Fin.castSucc i : Fin (1 + 2))))

def consumeComponentDerivation (i : Fin 2) :
    Derivation ReplyOp (Ctx.nil : Ctx Empty (Ty Unit)) pairAtoms (consumeComponent i)
      (.unit : Ty Unit) :=
  .let₂ .bv (.op (f := ReplyOp.consume) (varDerivation (Φ := ReplyOp) (Fin.castSucc i : Fin (1 + 2))
    (by fin_cases i <;> rfl)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Example
