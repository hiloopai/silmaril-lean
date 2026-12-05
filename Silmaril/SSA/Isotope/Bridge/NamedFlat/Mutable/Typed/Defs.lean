module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Typed.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Source.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reparam.Defs

/-! # The typed one-register source fragment

A `RegSource` block `p ⇒ β` is **typed** (`regBlockTyped`) when its body
passes the inferable typing check `bodyTyped` with:
- the definitely initialized registers at entry: the argument `p : unit` and
  the register `r : T` (`regCtx`);
- packet jumps (`packJump`) under the versioner's destination layouts
  (`Versioning.destinations`). A jump to a block carries `()` and the
  current `r`. An exit carries its payload;
- label types read off the versioned label numbering (`regLabelTy`). Every
  row has the one-register packet type `unit × (T × unit)`, and exit `j`
  has type `D j`. The numbering is a function of the source labels only.

So every operand is a variable, `unit`, a pair, or a primitive on such a
value. Writes are pure values. Each `case` scrutinee is a value of sum type,
and `r` is initialized at every block jump.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase (packTy)
open SSA.FiniteSum (append)

universe w

variable {V K : Type w} [DecidableEq V] [DecidableEq K] {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

/-- Registers at block entry: the argument `p : unit` and the register `r : T`. -/
def regCtx (p r : V) (T : Ty α) : TyCtx V α :=
  TyCtx.set (TyCtx.set (fun _ => none) r T) p .unit

/-- Label types read off the versioned numbering. -/
def regLabelTy (source : CFG V K Φ) (exits : List K) (T : Ty α) (D : Fin exits.length → Ty α) (ℓ : K) :
    Option (Ty α) :=
  (labelIndex (CFG.Cyclic.Versioning.compile source).blocks exits ℓ).map (append (fun _ => packTy T) D)

/-- **A typed one-register block.** -/
def regBlockTyped (source : CFG V K Φ) (exits : List K) (r : V) (T : Ty α) (D : Fin exits.length → Ty α)
    (b : CFG.Block V K Φ) : Bool :=
  bodyTyped (packJump (CFG.Cyclic.Versioning.destinations source) (regLabelTy source exits T D))
    (regCtx b.param r T) b.body

/-- Every block of the source is typed. -/
def regTyped (source : CFG V K Φ) (exits : List K) (r : V) (T : Ty α) (D : Fin exits.length → Ty α) : Bool :=
  source.blocks.all fun item => regBlockTyped source exits r T D item.2

end Silmaril.Isotope.Bridge.NamedFlat
