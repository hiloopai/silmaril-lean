module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Patterns

/-! # Optional primitive inclusion for checked unary nesting -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

abbrev Iterated.Primitive (D : TypeModel) (s : Scheme) :=
  Σ g : {g : Nested.Family // g.Realizes D}, g.val.Symbol s

def Iterated.basis (D : TypeModel) : Basis D where
  frag := ⟨Primitive D⟩
  symbolEq := .ofDecidable fun s =>
    letI : ∀ g : {g : Nested.Family // g.Realizes D}, DecidableEq (g.val.Symbol s) :=
      fun _ x y => decidable_of_iff (x.code = y.code)
        ⟨Nested.Family.Symbol.code_inj, congrArg Nested.Family.Symbol.code⟩
    inferInstanceAs (DecidableEq (Primitive D s))
  reference s z := z.1.property.model s z.2

def Iterated.inclusion {D : TypeModel} {g : Nested.Family} (h : g.Realizes D) :
    @Pattern.Includes D _ _ (Iterated.basis D).reference h.model :=
  ⟨fun _ c => ⟨⟨g, h⟩, c⟩, rfl⟩

/-- Preserve the original fragment and symbol identities on every
batch without a nested allocation. -/
def scopedBasis (gs : List Iterated) (D : TypeModel) : Basis D :=
  match gs with
  | [] => basis D
  | _ :: _ => (basis D).sum (Iterated.basis D)

def ordinaryOps (gs : List Iterated) (D : TypeModel) :
    @Pattern.Includes D _ _ (scopedBasis gs D).reference (basis D).reference :=
  match gs with
  | [] => ⟨fun _ x => x, rfl⟩
  | _ :: _ => Basis.left _ _

def iteratedOps (gs : List Iterated) (D : TypeModel) (ne : gs ≠ []) :
    @Pattern.Includes D _ _ (scopedBasis gs D).reference (Iterated.basis D).reference :=
  match gs with
  | [] => (ne rfl).elim
  | _ :: _ => Basis.right _ _

end Silmaril.Logic.Lem.Datatype.Adapter
