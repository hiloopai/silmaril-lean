module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Defs

/-! # Three test segments around two requests

`find, look : atom → atom + unit` are declared pure; `relay : atom → atom`
and `send : atom → unit` are requests. Over one input atom `x`, a program of
depth two runs:

```
segment 1 (tests on x)  ;  r₁ ← relay(·)  ;
segment 2 (tests on r₁) ;  r₂ ← relay(·)  ;
segment 3 (find(r₂))    ;  send(c) or stop
```

- `base`: `find(x)`; relay `a`; `find(r₁)`; relay `b`; `find(r₂)`; send `c`.
- `progA`: as `base`, but segment 2 tests `find(r₁)` then `look(r₁)`, and
  ignores `look`.
- `progB`: segment 1 tests `look(x)` then `find(x)`, and segment 2 tests
  `look(r₁)` then `find(r₁)`. Both ignore `look`.
- `progAr`: as `progA`, but the second request relays `r₁` instead of `b`.

Every `inr` branch relays `x` and continues without tests.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive DOp where
  | find
  | look
  | relay
  | send
  deriving DecidableEq

instance : HasTy DOp (Ty Unit) where
  src _ := .base ()
  trg
    | .find => .coprod (.base ()) .unit
    | .look => .coprod (.base ()) .unit
    | .relay => .base ()
    | .send => .unit

instance : HasEff DOp Bool where
  eff
    | .find => false
    | .look => false
    | .relay => true
    | .send => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

theorem find_trg : instrTrg (τ := Ty Unit) DOp.find = ansTy := rfl
theorem look_trg : instrTrg (τ := Ty Unit) DOp.look = ansTy := rfl

/-- The kits of depth `0`, `1` and `2`. -/
noncomputable abbrev K₀ : LeafKit DOp (Ty.unit : Ty Unit) := segKit (α := Unit) (Φ := DOp) (C := Ty.unit) (false : Bool) 0
noncomputable abbrev K₁ : LeafKit DOp (Ty.unit : Ty Unit) := segKit (α := Unit) (Φ := DOp) (C := Ty.unit) (false : Bool) 1
noncomputable abbrev K₂ : LeafKit DOp (Ty.unit : Ty Unit) := segKit (α := Unit) (Φ := DOp) (C := Ty.unit) (false : Bool) 2

section Generic

variable {n : Nat} {Γ : BoundCtx (Ty Unit) n}

def findN : Query DOp (Γ.snoc (.base ())) := ⟨.find, .var 0 () rfl⟩
def lookN : Query DOp (Γ.snoc (.base ())) := ⟨.look, .var 0 () rfl⟩

/-- `send(j); ()`. -/
def sendLeaf {m : Nat} {Θ : BoundCtx (Ty Unit) m} (j : Fin m) (hj : Θ.get j = .base ()) :
    SpineLeaf DOp Θ .unit :=
  ⟨.step .send (.var j () hj) .done, .unit, .unit⟩

/-- `()`. -/
def doneLeaf {m : Nat} {Θ : BoundCtx (Ty Unit) m} : SpineLeaf DOp Θ .unit := ⟨.done, .unit, .unit⟩

/-- Segment 3: `find(r₂)`, then send `c` or stop. -/
def seg3 : TestTree DOp (Γ.snoc (.base ())) (Γ.snoc (.base ())) := .node findN find_trg .leaf .leaf

noncomputable def seg3Fill : (seg3 (Γ := Γ)).LFill K₀ :=
  ((sendLeaf 0 rfl : SpineLeaf DOp _ .unit), (doneLeaf : SpineLeaf DOp _ .unit))

/-- `r₂ ← relay(j)`; segment 3. -/
noncomputable def relaySeg3 (j : Fin n) (hj : Γ.get j = .base ()) : K₁.Leaf Γ :=
  (⟨.relay, .var j () hj, seg3, seg3Fill⟩ : ReqStep K₀ Γ)

/-- `r₂ ← relay(j)`; stop. -/
noncomputable def relayStop₁ (j : Fin n) (hj : Γ.get j = .base ()) : K₁.Leaf Γ :=
  (⟨.relay, .var j () hj, .leaf, (doneLeaf : SpineLeaf DOp _ .unit)⟩ : ReqStep K₀ Γ)

/-- `r₁ ← relay(j)`; then `r₂ ← relay(x)`; stop. -/
noncomputable def relayStop₂ (j : Fin n) (hj : Γ.get j = .base ()) (jx : Fin (n + 1))
    (hx : (Γ.snoc (.base ())).get jx = .base ()) : K₂.Leaf Γ :=
  (⟨.relay, .var j () hj, .leaf, relayStop₁ jx hx⟩ : ReqStep K₁ Γ)

/-- Segment 2 of `base`: `find(r₁)`. -/
def seg2Base : TestTree DOp (Γ.snoc (.base ())) (Γ.snoc (.base ())) :=
  .node findN find_trg .leaf .leaf

/-- Segment 2 of `progA`: `find(r₁)` then `look(r₁)`. -/
def seg2FL : TestTree DOp (Γ.snoc (.base ())) (Γ.snoc (.base ())) :=
  .node findN find_trg (.node lookN look_trg .leaf .leaf) .leaf

/-- Segment 2 of `progB`: `look(r₁)` then `find(r₁)`. -/
def seg2LF : TestTree DOp (Γ.snoc (.base ())) (Γ.snoc (.base ())) :=
  .node lookN look_trg (.node findN find_trg .leaf .leaf) (.node findN find_trg .leaf .leaf)

end Generic

/-- Segment 1 of `base` and `progA`: `find(x)`. -/
def seg1F : TestTree DOp oneAtom oneAtom := .node ⟨.find, .var 0 () rfl⟩ find_trg .leaf .leaf

/-- Segment 1 of `progB`: `look(x)` then `find(x)`. -/
def seg1LF : TestTree DOp oneAtom oneAtom :=
  .node ⟨.look, .var 0 () rfl⟩ look_trg (.node ⟨.find, .var 0 () rfl⟩ find_trg .leaf .leaf)
    (.node ⟨.find, .var 0 () rfl⟩ find_trg .leaf .leaf)

abbrev c1 : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())

noncomputable def base : seg1F.LFill K₂ :=
  ((⟨.relay, .var 0 () rfl, seg2Base,
      (relaySeg3 (Γ := c1.snoc (.base ()) |>.snoc (.base ())) 0 rfl,
        relayStop₁ (Γ := (c1.snoc (.base ())).snoc .unit) 3 rfl)⟩ : ReqStep K₁ c1),
    relayStop₂ (Γ := oneAtom.snoc .unit) 1 rfl 2 rfl)

noncomputable def progA : seg1F.LFill K₂ :=
  ((⟨.relay, .var 0 () rfl, seg2FL,
      ((relaySeg3 (Γ := ((c1.snoc (.base ())).snoc (.base ())).snoc (.base ())) 1 rfl,
          relaySeg3 (Γ := ((c1.snoc (.base ())).snoc (.base ())).snoc .unit) 1 rfl),
        relayStop₁ (Γ := (c1.snoc (.base ())).snoc .unit) 3 rfl)⟩ : ReqStep K₁ c1),
    relayStop₂ (Γ := oneAtom.snoc .unit) 1 rfl 2 rfl)

noncomputable def progAr : seg1F.LFill K₂ :=
  ((⟨.relay, .var 0 () rfl, seg2FL,
      ((relaySeg3 (Γ := ((c1.snoc (.base ())).snoc (.base ())).snoc (.base ())) 2 rfl,
          relaySeg3 (Γ := ((c1.snoc (.base ())).snoc (.base ())).snoc .unit) 1 rfl),
        relayStop₁ (Γ := (c1.snoc (.base ())).snoc .unit) 3 rfl)⟩ : ReqStep K₁ c1),
    relayStop₂ (Γ := oneAtom.snoc .unit) 1 rfl 2 rfl)

/-- The context `x, ·, a, r₁` of `progB`'s second segment. -/
abbrev ctxB (X : Ty Unit) : BoundCtx (Ty Unit) 4 := ((oneAtom.snoc X).snoc (.base ())).snoc (.base ())

/-- The `progB` leaf after `look(x)`, whatever it answers, and `find(x) = inl a`. -/
noncomputable def leafB {X : Ty Unit} : K₂.Leaf ((oneAtom.snoc X).snoc (.base ())) :=
  (⟨.relay, .var 0 () rfl, seg2LF,
      ((relaySeg3 (Γ := ((ctxB X).snoc (.base ())).snoc (.base ())) 0 rfl,
          relayStop₁ (Γ := ((ctxB X).snoc (.base ())).snoc .unit) 5 rfl),
        (relaySeg3 (Γ := ((ctxB X).snoc .unit).snoc (.base ())) 0 rfl,
          relayStop₁ (Γ := ((ctxB X).snoc .unit).snoc .unit) 5 rfl))⟩ :
    ReqStep K₁ ((oneAtom.snoc X).snoc (.base ())))

noncomputable def progB : seg1LF.LFill K₂ :=
  ((leafB, relayStop₂ (Γ := ((oneAtom.snoc (.base ())).snoc .unit)) 2 rfl 3 rfl),
    (leafB, relayStop₂ (Γ := ((oneAtom.snoc .unit).snoc .unit)) 2 rfl 3 rfl))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Example
