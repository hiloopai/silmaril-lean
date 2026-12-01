module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Defs

/-! # Two requests, the second keyed on the first reply

`ask : unit → atom`, `relay : atom → atom` and `send : atom → unit` are
requests. `find : atom → atom + unit` is declared pure. The input is one atom
`x`. Both programs share the spine `r₀ ← ask(); r₁ ← relay(r₀)` and end with
`find(r₁)`. They schedule `find(x)` differently:
- `early`: `find(x)` runs before `ask`. The body slots are, from newest:
  `find(r₁)`, `r₁`, `r₀`, `find(x)`, `x`.
- `between`: `find(x)` runs between the two requests. The body slots are,
  from newest: `find(r₁)`, `r₁`, `find(x)`, `r₀`, `x`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive RelayOp where
  | ask
  | relay
  | find
  | send
  deriving DecidableEq

instance : HasTy RelayOp (Ty Unit) where
  src
    | .ask => .unit
    | _ => .base ()
  trg
    | .find => .coprod (.base ()) .unit
    | .send => .unit
    | _ => .base ()

instance : HasEff RelayOp Bool where
  eff
    | .find => false
    | _ => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

/-- `r₀ ← ask(); r₁ ← relay(r₀)`. -/
def spine : Spine RelayOp oneAtom :=
  .step .ask .unit (.step .relay (.var 0 () rfl) .done)

/-- `find(x)` before the first request. -/
def findX₀ : Query RelayOp oneAtom := ⟨.find, .var 0 () rfl⟩
/-- `find(x)` after the first request: `x` is slot `1`. -/
def findX₁ : Query RelayOp (oneAtom.snoc (.base ())) := ⟨.find, .var 1 () rfl⟩
/-- `find(r₁)` after both requests. -/
def findR₁ : Query RelayOp ((oneAtom.snoc (.base ())).snoc (.base ())) := ⟨.find, .var 0 () rfl⟩

def early : Sched RelayOp spine :=
  .step (fun _ : Fin 1 => findX₀) (.step (Fin.elim0 : Fin 0 → _) (.final (fun _ : Fin 1 => findR₁)))

def between : Sched RelayOp spine :=
  .step (Fin.elim0 : Fin 0 → _) (.step (fun _ : Fin 1 => findX₁) (.final (fun _ : Fin 1 => findR₁)))

abbrev earlyCtx : BoundCtx (Ty Unit) 5 :=
  ((((oneAtom.snoc ansTy).snoc (.base ())).snoc (.base ())).snoc ansTy)

abbrev betweenCtx : BoundCtx (Ty Unit) 5 :=
  ((((oneAtom.snoc (.base ())).snoc ansTy).snoc (.base ())).snoc ansTy)

def sendDerivation {n : Nat} {Δ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Δ.get j = .base ()) :
    Derivation RelayOp Γ₀ Δ (.op .send (.bv j)) .unit :=
  .op (f := RelayOp.send) (varDerivation j hj)

/-- When answer slot `j` finds an atom, send it. -/
def sendAt {n : Nat} (j : Fin n) : Tm Empty RelayOp n := .case (.bv j) (.op .send (.bv 0)) .unit

def sendAtDerivation {n : Nat} {Δ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Δ.get j = ansTy) :
    Derivation RelayOp Γ₀ Δ (sendAt j) .unit :=
  .case (varDerivation j hj) (sendDerivation 0 rfl) .unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Spine.Example
