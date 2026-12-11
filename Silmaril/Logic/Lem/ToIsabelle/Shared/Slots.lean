module

public import Silmaril.Logic.Lem.ToIsabelle.Shared.Defs
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Shared.Slots

/-! # Representation in the original fragment, including beneath binders -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Shared
open Core Lem.ToHOL
open Standard.VerifiedTargets.Emitted (Instances)

variable {F : Fragment} {D : TypeModel} {l : Layout 0}

theorem monomorphic {rs : List (Ref F 0)} (h : ∀ r ∈ rs, r.scheme.arity = 0) : Separated D rs :=
  Proofs.monomorphic h

universe u
variable (b : Binding F l) (M : @Model D F) {N : HOLLight.Model.{u} l.sig}
  (A : AtomEquiv D l Fin.elim0 N)

theorem decode_hit (sep : Separated D b.refs) {r} (hr : r ∈ b.refs) :
    r.eval (decode b M A) Fin.elim0 = Instances.ofSlots b A r :=
  eq_of_heq ((cast_heq _ _).trans
    ((heq_of_eq (Proofs.fill_hit M (Instances.ofSlots b A) sep hr)).trans (cast_heq _ _)))

theorem decode_miss {s c δ} (h : ∀ r ∈ b.refs, ⟨s, c, δ⟩ ≠ address D r) :
    decode b M A s c δ = M s c δ :=
  Proofs.fill_miss M (Instances.ofSlots b A) b.refs _ h

/-- No laws about compound terms or agreement with the background
on used globals are required. -/
noncomputable def representation (unq : b.refs.Nodup) (sep : Separated D b.refs) :
    Representation b (decode b M A) Fin.elim0 N :=
  Instances.representation b A _ _ (Instances.ofSlots_ok b A unq)
    (fun _ hr => (decode_hit b M A sep hr).symm)

end Silmaril.Logic.Lem.ToIsabelle.Shared
