module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Typed.Defs

/-! # One-register sources with checked injection writes

`regTypedD source exits r T D ann` extends #8242's `regTyped`: each
`let1 x o` is checked against the declared type `regDecl r T ann x`
(`bodyTypedD`).
- The register `r` is declared at its type `T`. So `r := inl v` checks `v`
  against the left summand of `T`, and is rejected unless `T` is a sum.
- Any other binder that is initialized by an injection needs an explicit
  annotation in `ann`. Without one it has no expected type, and the
  injection is rejected.

Values and primitives still synthesize their types, exactly as in
`regTyped`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

/-- Declared types: the register at `T`, other binders by explicit annotation. -/
def regDecl (r : V) (T : Ty α) (ann : V → Option (Ty α)) : V → Option (Ty α) :=
  fun x => if x = r then some T else ann x

/-- **A typed one-register block with checked injections.** -/
def regBlockTypedD (source : CFG V K Φ) (exits : List K) (r : V) (T : Ty α) (D : Fin exits.length → Ty α)
    (ann : V → Option (Ty α)) (b : CFG.Block V K Φ) : Bool :=
  bodyTypedD (regDecl r T ann) (packJump (CFG.Cyclic.Versioning.destinations source) (regLabelTy source exits T D))
    (regCtx b.param r T) b.body

/-- Every block of the source is typed, injections checked. -/
def regTypedD (source : CFG V K Φ) (exits : List K) (r : V) (T : Ty α) (D : Fin exits.length → Ty α)
    (ann : V → Option (Ty α)) : Bool :=
  source.blocks.all fun item => regBlockTypedD source exits r T D ann item.2

end Silmaril.Isotope.Bridge.NamedFlat
