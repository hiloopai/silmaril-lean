module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched.Defs

/-! # Scheduled spines after a lookup

`find, look : atom → atom + unit` are declared pure. `relay : atom → atom`
and `send : atom → unit` are requests. Over one input atom `x`, the shared
tree is `case find(x) of inl a ⇒ leaf | inr _ ⇒ leaf`. At the left leaf,
slot `0` is `a` and slot `1` is `x`.

Equal leaves, whose body returns an atom:
- `early`: `[look(a)]; r ← relay(a); [find(r)]; body`;
- `late`: `[]; r ← relay(a); [look(a), find(r)]; body`.

The payload-keyed query `look(a)` moves across the request. The
reply-keyed `find(r)` stays after it. Both bodies return
`case find(r) of inl c ⇒ c | inr _ ⇒ (case look(a) of inl e ⇒ e | inr _ ⇒ a)`,
read from each schedule's own slots.

Separated leaves: `[look(a)]; r ← relay(a); [find(r)]; send(j); []; ()`
with `j = r` (`sendReply`) or `j = a` (`sendPayload`).
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive SchedOp where
  | find
  | look
  | relay
  | send
  deriving DecidableEq

instance : HasTy SchedOp (Ty Unit) where
  src _ := .base ()
  trg
    | .find => .coprod (.base ()) .unit
    | .look => .coprod (.base ()) .unit
    | .relay => .base ()
    | .send => .unit

instance : HasEff SchedOp Bool where
  eff
    | .find => false
    | .look => false
    | .relay => true
    | .send => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev payloadCtx : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())
abbrev replyCtx : BoundCtx (Ty Unit) 3 := payloadCtx.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

theorem find_trg : instrTrg (τ := Ty Unit) SchedOp.find = ansTy := rfl

/-- `case find(x) of inl a ⇒ leaf | inr _ ⇒ leaf`. -/
def tree : ControlTree SchedOp oneAtom := .node .find (.var 0 () rfl) find_trg .leaf .leaf

/-- `r ← relay(a)`. -/
def relaySpine : Spine SchedOp payloadCtx := .step .relay (.var 0 () rfl) .done

/-- `[look(a)]`. -/
def lookA : Fin 1 → Query SchedOp payloadCtx := fun _ => ⟨.look, .var 0 () rfl⟩

/-- `[find(r)]`. -/
def findR : Fin 1 → Query SchedOp replyCtx := fun _ => ⟨.find, .var 0 () rfl⟩

/-- `[look(a), find(r)]`. -/
def lookFind : Fin 2 → Query SchedOp replyCtx :=
  Fin.cases ⟨.look, .var 1 () rfl⟩ (fun _ => ⟨.find, .var 0 () rfl⟩)

def earlySched : Sched SchedOp relaySpine := .step lookA (.final findR)

def lateSched : Sched SchedOp relaySpine := .step (k := 0) Fin.elim0 (.final lookFind)

/-- The body over five slots: the `find(r)` answer at `f`, the `look(a)`
answer at `l` and `a` at `p`. -/
def pick (f l p : Fin 5) : Tm Empty SchedOp 5 :=
  .case (.bv f) (.bv 0) (.case (.bv l.succ) (.bv 0) (.bv p.succ.succ))

/-- In `early`, slot `0` is `find(r)`, `1` is `r`, `2` is `look(a)`, `3` is
`a`. -/
def early : SchedLeaf SchedOp payloadCtx (.base ()) :=
  ⟨relaySpine, earlySched, pick 0 2 3,
    .case (varDerivation (0 : Fin 5) rfl) (varDerivation (0 : Fin 6) rfl)
      (.case (varDerivation (3 : Fin 6) rfl) (varDerivation (0 : Fin 7) rfl)
        (varDerivation (5 : Fin 7) rfl))⟩

/-- In `late`, slot `0` is `find(r)`, `1` is `look(a)`, `2` is `r`, `3` is
`a`. -/
def late : SchedLeaf SchedOp payloadCtx (.base ()) :=
  ⟨relaySpine, lateSched, pick 0 1 3,
    .case (varDerivation (0 : Fin 5) rfl) (varDerivation (0 : Fin 6) rfl)
      (.case (varDerivation (2 : Fin 6) rfl) (varDerivation (0 : Fin 7) rfl)
        (varDerivation (5 : Fin 7) rfl))⟩

/-- `r ← relay(a); send(j)`, with `j` over `r, a, x`. -/
def sendSpine (j : Fin 3) (hj : replyCtx.get j = .base ()) : Spine SchedOp payloadCtx :=
  .step .relay (.var 0 () rfl) (.step .send (.var j () hj) .done)

/-- `[look(a)]; r ← relay(a); [find(r)]; send(j); []`. -/
def sendSched (j : Fin 3) (hj : replyCtx.get j = .base ()) : Sched SchedOp (sendSpine j hj) :=
  .step lookA (.step findR (.final (k := 0) Fin.elim0))

def sendLeaf (j : Fin 3) (hj : replyCtx.get j = .base ()) : SchedLeaf SchedOp payloadCtx .unit :=
  ⟨sendSpine j hj, sendSched j hj, .unit, .unit⟩

def sendReply : SchedLeaf SchedOp payloadCtx .unit := sendLeaf 0 rfl
def sendPayload : SchedLeaf SchedOp payloadCtx .unit := sendLeaf 1 rfl

/-- A right leaf with no requests. -/
def plain {C : Ty Unit} {t : Tm Empty SchedOp 2} (d : Derivation SchedOp Γ₀ (oneAtom.snoc .unit) t C) :
    SchedLeaf SchedOp (oneAtom.snoc .unit) C :=
  ⟨.done, .final (k := 0) Fin.elim0, t, d⟩

def fillAtom (L : SchedLeaf SchedOp payloadCtx (.base ())) : tree.SchedFill (.base ()) :=
  (L, plain (varDerivation 1 rfl))

def fillUnit (L : SchedLeaf SchedOp payloadCtx .unit) : tree.SchedFill .unit :=
  (L, plain .unit)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched.Example
