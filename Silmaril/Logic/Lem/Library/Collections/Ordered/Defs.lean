module

public import Silmaril.Logic.Lem.Standard.Defs

/-! # Explicit HOL4 interpretation of the arbitrary ordered-list function -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Ordered
open Core Elaboration

/-- ARB is instantiated at the whole function type, before the
comparator and the characteristic predicate are applied. -/
abbrev FunctionAt (A : HOL.Pointed) :=
  (A.carrier → A.carrier → Bool) → (A.carrier → Bool) → List A.carrier

abbrev Arbitrary := (A : HOL.Pointed) → FunctionAt A

def value {D : TypeModel} (h : Carriers D) (arb : Arbitrary) : Op.ordered.Value D :=
  fun (δ : TyEnv 1) cmp s => arb (δ 0) cmp (h.pred δ (.param 0) s)

def extra {D : TypeModel} (h : Carriers D) (arb : Arbitrary) : Supply D
  | .ordered => some (value h arb)
  | _ => none

/-- Reserve every value already present. In particular this is
independent of the mathematical profile's off-domain choices. -/
def supply (p : Standard.Prepared .hol) (arb : Arbitrary) :=
  p.collections.supplement (extra p.carriers arb)

def policy (p : Standard.Prepared .hol) (arb : Arbitrary) :=
  (rules (supply p arb) .hol).union p.rules rfl

/-- Standard still plans the file, checks the printer, and processes
all bodies. Use the existing installer only for the missing spec. -/
def adapter (p : Standard.Prepared .hol) (arb : Arbitrary) : Adapter (policy p arb) p.types :=
  fun r i =>
    let h : (rules (supply p arb) .hol).target = p.rules.target := rfl
    let base := (Component.right h).trans i
    let prior := p.adapter r base
    let localImports := Collections.hooks (supply p arb) ((Component.left h).trans i) (p.classes.trans base)
    let delta : Hooks (some r) p.types := {
      install w hr hd s d pub go :=
        match d.val with
        | .spec x .. =>
          if s.key x.val == Op.ordered.slot.key && (p.collections .ordered).isNone then
            localImports.install w hr hd s d pub go
          else none
        | _ => none }
    delta.orElse prior

end Silmaril.Logic.Lem.Library.Collections.Ordered
