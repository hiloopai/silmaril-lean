module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Defs

/-! # Different request depths after a request with an empty reply

`find, look : atom → atom + unit` are declared pure. `halt : atom → empty`
and `relay : atom → atom` are requests; the reply of `halt` is empty. Over
one input atom `x`:

- `progP` (bound 2): tests `find(x)`, then `look(x)` on `inl a`. Both `look`
  branches run `halt(a); relay(x); ()`, unrolled from a terminal spine.
  `find`'s `inr` branch returns `()`.
- `progQ` (bound 1): tests `look(x)`, then `find(x)` on both branches. Each
  `inl a` runs `halt(a); ()`, and each `inr` returns `()`.
- `progR` (bound 1): as `progQ`, but after `look(x) = inl` and
  `find(x) = inl a` it returns `()` instead of requesting `halt(a)`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive RagOp where
  | find
  | look
  | halt
  | relay
  deriving DecidableEq

instance : HasTy RagOp (Ty Unit) where
  src _ := .base ()
  trg
    | .find => .coprod (.base ()) .unit
    | .look => .coprod (.base ()) .unit
    | .halt => .empty
    | .relay => .base ()

instance : HasEff RagOp Bool where
  eff
    | .find => false
    | .look => false
    | .halt => true
    | .relay => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

theorem find_trg : instrTrg (τ := Ty Unit) RagOp.find = ansTy := rfl
theorem look_trg : instrTrg (τ := Ty Unit) RagOp.look = ansTy := rfl

/-- The kits of bound `1` and `2`. -/
noncomputable abbrev K₁ : LeafKit RagOp (Ty.unit : Ty Unit) :=
  raggedKit (α := Unit) (Φ := RagOp) (C := Ty.unit) (false : Bool) 1
noncomputable abbrev K₂ : LeafKit RagOp (Ty.unit : Ty Unit) :=
  raggedKit (α := Unit) (Φ := RagOp) (C := Ty.unit) (false : Bool) 2

section Leaves

variable {n : Nat} {Θ : BoundCtx (Ty Unit) n}

/-- `()`. -/
def unitBody : LeafBody RagOp Θ .unit := ⟨.unit, .unit⟩

/-- Return `()` at bound `k + 1`. -/
noncomputable def retAt (k : Nat) : (raggedKit (Φ := RagOp) (C := (Ty.unit : Ty Unit)) (false : Bool)
    (k + 1)).Leaf Θ :=
  (Sum.inl unitBody : LeafBody RagOp Θ .unit ⊕ _)

/-- The terminal spine `halt(a); relay(x)`. -/
def haltRelaySpine (ja : Fin n) (ha : Θ.get ja = .base ()) (jx : Fin (n + 1))
    (hx : (Θ.snoc .empty).get jx = .base ()) : Spine RagOp Θ :=
  .step .halt (.var ja () ha) (.step .relay (.var jx () hx) .done)

/-- The terminal spine `halt(a)`. -/
def haltSpine (ja : Fin n) (ha : Θ.get ja = .base ()) : Spine RagOp Θ :=
  .step .halt (.var ja () ha) .done

/-- `halt(a); relay(x); ()`, unrolled into two request steps. -/
noncomputable def haltRelayLeaf (ja : Fin n) (ha : Θ.get ja = .base ()) (jx : Fin (n + 1))
    (hx : (Θ.snoc .empty).get jx = .base ()) : K₂.Leaf Θ :=
  unroll (false : Bool) (haltRelaySpine ja ha jx hx) .unit .unit

/-- `halt(a); ()`, unrolled into one request step. -/
noncomputable def haltLeaf (ja : Fin n) (ha : Θ.get ja = .base ()) : K₁.Leaf Θ :=
  unroll (false : Bool) (haltSpine ja ha) .unit .unit

end Leaves

def findX : Query RagOp oneAtom := ⟨.find, .var 0 () rfl⟩
def lookX : Query RagOp oneAtom := ⟨.look, .var 0 () rfl⟩

/-- `find(x)`, then `look(x)` on `inl`. -/
def segFL : TestTree RagOp oneAtom oneAtom := .node findX find_trg (.node lookX look_trg .leaf .leaf) .leaf

/-- `look(x)`, then `find(x)` on both branches. -/
def segLF : TestTree RagOp oneAtom oneAtom :=
  .node lookX look_trg (.node findX find_trg .leaf .leaf) (.node findX find_trg .leaf .leaf)

noncomputable def progP : segFL.LFill K₂ :=
  ((haltRelayLeaf (Θ := (oneAtom.snoc (.base ())).snoc (.base ())) 1 rfl 3 rfl,
      haltRelayLeaf (Θ := (oneAtom.snoc (.base ())).snoc .unit) 1 rfl 3 rfl),
    retAt 1)

noncomputable def progQ : segLF.LFill K₁ :=
  ((haltLeaf (Θ := (oneAtom.snoc (.base ())).snoc (.base ())) 0 rfl, retAt 0),
    (haltLeaf (Θ := (oneAtom.snoc .unit).snoc (.base ())) 0 rfl, retAt 0))

noncomputable def progR : segLF.LFill K₁ :=
  ((retAt 0, retAt 0),
    (haltLeaf (Θ := (oneAtom.snoc .unit).snoc (.base ())) 0 rfl, retAt 0))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Example
