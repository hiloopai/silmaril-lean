module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Comparison.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.PureBeta.Defs

/-! # Native replay with β for certified pure operands

`PureReplayEqv pe` is the typed contextual closure of the Paper equations,
the existing native replay seed (`ReplaySeed pe`: once-bound CFG η and
recursive operand replay) and the native pure β seed (`PureBeta.Step pe`:
`let x = a in r ⟶ r[a/x]` for a typed `Tm.Pure pe` operand `a`).

Unlike `ReplaySeed`, pure β is not restricted to SSA branch values: it
substitutes pure generator applications and tests. It is sound in the models
whose pure-annotated instructions are value maps, which are exactly the
admissible models of ordered validity at `pe`.
-/

@[expose] public section

universe u v w

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

variable {α : Type u} {Φ : Type v} [HasTy Φ (Ty α)] {ε : Type w} [HasEff Φ ε]

/-- Native replay together with pure β. -/
abbrev PureReplaySeed (pe : ε) (Γ : VCtx (Ty α)) (r s : Region Φ) (L : LCtx (Ty α)) : Prop :=
  Positional.Capture.ReplaySeed pe Γ r s L ∨ Region.Paper.PureBeta.Step pe Γ r s L

/-- The typed contextual closure of native replay and pure β. -/
abbrev PureReplayEqv (pe : ε) := Region.Paper.Extension.Eqv (PureReplaySeed (α := α) (Φ := Φ) pe)

instance (pe : ε) : Positional.Capture.ContainsReplay (PureReplaySeed (α := α) (Φ := Φ) pe) pe :=
  ⟨Or.inl⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
