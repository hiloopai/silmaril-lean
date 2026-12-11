module

public import Silmaril.Logic.Lem.ToIsabelle.Comparison

/-! # Specializing a native operation for an Isabelle/HOL frame -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant

open Core
open HOLLight (ConstEval Value)
open Lem.ToHOL (AtomEquiv Binding Layout)

universe u
variable {T : TypeModel} {F : Fragment} {n : Nat}
  (r : Ref F n) (δ : TyEnv n) {X : Type u}

/-- Include phantom arguments and their chosen points. -/
abbrev params : TyEnv r.scheme.arity := fun i => @Ty.denote _ T δ (r.args i)

def specialize (c : Val (params (T := T) r δ) r.scheme.body ≃ X) : Val δ r.type ≃ X :=
  (Equiv.cast (congrArg HOL.Pointed.carrier (r.scheme.body.denote_subst r.args δ))).trans c

theorem specialize_eval (c : Val (params (T := T) r δ) r.scheme.body ≃ X) (M : Model F) :
    specialize r δ c (r.eval M δ) = c (M r.scheme r.sym (params r δ)) := by
  have h := congrArg HOL.Pointed.carrier (r.scheme.body.denote_subst r.args δ)
  exact congrArg c (Equiv.apply_symm_apply (Equiv.cast h) _)

variable {r δ} {l : Layout n} {b : Binding F l} {N : HOLLight.Model.{u} l.sig} {j : Nat}
  (hr : b.refs[j]? = some r) (A : AtomEquiv T l δ N) (ρ : HOLLight.TypeValuation.{u})

/-- Given the target slot in native coordinates, the local check of
Representation.ofAtoms is equivalent to a scheme equation at the
composed assignment. No agreement on an enclosing expression is used. -/
theorem slot_iff (M : Model F) (c : Val (params (T := T) r δ) r.scheme.body ≃ X)
    (toSlot : X ≃ (Value N ρ (ty l.types r.type)).val)
    (compatible : A.encode ρ r.type (b.covers (List.mem_of_getElem? hr)) = (specialize r δ c).trans toSlot)
    {v : X} (slot : ConstEval N ρ (.user j []) (ty l.types r.type) (toSlot v)) :
    ConstEval N ρ (.user j []) (ty l.types r.type)
      (A.encode ρ r.type (b.covers (List.mem_of_getElem? hr)) (r.eval M δ)) ↔
      c (M _ r.sym (params r δ)) = v := by
  rw [compatible, Equiv.trans_apply, specialize_eval]
  exact ⟨fun h => toSlot.injective (h.unique slot), fun h => by rw [h]; exact slot⟩

end Silmaril.Logic.Lem.ToIsabelle.Variant
