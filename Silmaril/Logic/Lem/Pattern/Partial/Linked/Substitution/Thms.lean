module

public import Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Partial.Linked.Substitution

/-! # The guarded lookup in the checked substitution body -/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution
open Core Machine

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : @Model D F}
  (m : Machine.Inputs (O := O) M 0) (i : Imports (O := O) M)
  (δ : TyEnv 0) (s : Val δ Table) (x : Val δ V)

theorem rigid_eq (h : (detBody m).value M δ x = true) :
    (body m i).value M δ s x = x :=
  Proofs.rigid_eq m i δ s x h

/-- Domain and lookup need only agree at this key. When absent, lookup
is unrestricted. When present, a single substitution is performed. -/
theorem flex_eq (k : Nat) (h : (detBody m).value M δ x = false) (flexible : x = m.flex.1.value M δ k)
    (entry : Option (Val δ V)) (domain : i.member.value M δ k s = entry.isSome)
    (lookup : ∀ y, entry = some y → i.lookup.value M δ k s = i.just.1.value M δ y) :
    (body m i).value M δ s x = entry.getD x :=
  Proofs.flex_eq m i δ s x k h flexible entry domain lookup

end Silmaril.Logic.Lem.Pattern.Partial.Linked.Substitution
