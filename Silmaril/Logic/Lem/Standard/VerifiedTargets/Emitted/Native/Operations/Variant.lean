module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Steps
public import Silmaril.Logic.Lem.ToIsabelle.Maybe.Imports
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Order

/-! # From a native constructor to an ordered Isabelle slot obligation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core ToIsabelle
open Variant (specialize specialize_eval params)

universe u
variable {w : Elaboration.World} (K : @Model w.types w.frag) (r : Ref w.frag 0)
  {X : Type u} (c : @Val _ w.types (params (T := w.types) r Fin.elim0) r.scheme.body ≃ X)
  {v : X} (src : c (w.runtime _ r.sym (params (T := w.types) r Fin.elim0)) = v)

/-- A reader law in native coordinates at the composed assignment,
usable in the same batch as an ordinary emitted definition. -/
def Equation.variant : Equation (slotAgrees w K) where
  lhs := r
  uses := []
  holds := c (K _ r.sym (params (T := w.types) r Fin.elim0)) = v
  local_iff _ := by
    let _ := w.types
    rw [← src, ← specialize_eval r Fin.elim0 c K, ← specialize_eval r Fin.elim0 c w.runtime]
    exact (specialize r Fin.elim0 c).injective.eq_iff

/-- A slot evaluation in an independent layout discharges the coordinate
equation. Use `VerifiedTargets.slot_iff` to supply it by a deep equation. -/
theorem Equation.variant_holds {l : Lem.ToHOL.Layout 0} {b : Lem.ToHOL.Binding w.frag l}
    {N : HOLLight.Model.{u} l.sig} {j} (hr : b.refs[j]? = some r)
    (R : Lem.ToHOL.Representation b K Fin.elim0 N) (ρ : HOLLight.TypeValuation.{u})
    (toSlot : X ≃ (HOLLight.Value N ρ (ToIsabelle.ty l.types r.type)).val)
    (align : R.encode ρ (b.covers (List.mem_of_getElem? hr)) = (specialize r Fin.elim0 c).trans toSlot)
    (slot : HOLLight.ConstEval N ρ (.user j []) (ToIsabelle.ty l.types r.type) (toSlot v)) :
    (Equation.variant K r c src).holds := by
  have h := (R.slot ρ hr).unique slot
  rw [align, Equiv.trans_apply, specialize_eval] at h
  exact toSlot.injective h

open Datatype.Adapter
variable {old : List TypeCtor}

section Maybe

open Library.Structural.Maybe (group schema)
variable (E : Variant.Exported w (schema old)) (σ : Fin 1 → Ty 0)
  {A : HOLLight.Carrier.{u}} (i : @Val _ w.types Fin.elim0 (σ 0) ≃ A.val)

def Equation.nothing {z : w.frag.Const (scheme (group old) 0 (0 : Fin 2))}
    (found : w.lookup ["Maybe", "Nothing"] = some ⟨_, z⟩) : Equation (slotAgrees w K) :=
  let r := Ref.mk _ z σ
  Equation.variant K r _ (Maybe.installed_none (params (T := w.types) r Fin.elim0) i E found)

def Equation.just {z : w.frag.Const (scheme (group old) 0 (1 : Fin 2))}
    (found : w.lookup ["Maybe", "Just"] = some ⟨_, z⟩) : Equation (slotAgrees w K) :=
  let r := Ref.mk _ z σ
  Equation.variant K r _ (Maybe.installed_some (params (T := w.types) r Fin.elim0) i E found)

end Maybe

open ToIsabelle.Basic.Order (group schema tags)
def Equation.ordering (E : Variant.Exported w (schema old)) (o : Ordering)
    {z : w.frag.Const (scheme (group old) 0 (tags.symm o))}
    (found : w.lookup (Directives.Linker.OrderingTokens.constructorKey o) = some ⟨_, z⟩) :
    Equation (slotAgrees w K) :=
  let r := Ref.mk _ z Fin.elim0
  Equation.variant K r _ (ToIsabelle.Basic.Order.installed.{0} (params (T := w.types) r Fin.elim0) E o found)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
