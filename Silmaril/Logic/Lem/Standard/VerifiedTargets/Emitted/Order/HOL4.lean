module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Thms

/-! # Generated and imported ordering eliminators in the HOL4 kernel -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order
open Core HOL4.FromLem

variable {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}
  (g : Globals B fragment S 0)

def globals : Globals B fragment S 0
  | Δ, ⟨_, .op .both, _⟩ => Boolean.globals B Δ (Boolean.ref (.bin .conj))
  | Δ, r => g Δ r

variable {ss k xs} {d : Standard.Linked .hol ss} {L : Inputs d.development.world}
    {q : Shallow.NamedClaim d.development k} (c : (reader d L).Observation q xs)
    (K : HOL4.KernelModel O) (h : @HOL4.FromLem.Standard _ d.development.world.types B K.families)

/-- The logical connective needs no imported law. The two eliminators
each need three equations in the selected native model. -/
theorem hol4_iff
    (ct : ∀ r ∈ ctors, Globals.AgreesAt (globals g) (model L.view) (K.restrict S) Fin.elim0 r)
    (laws : ∀ Δ η row, row ∈ steps L.view (Instances.hol4 (globals g) (K.restrict S) h Δ η) false → row.holds) :
    (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) (globals g) c.checked.term (fun i => i.elim0)).lower ↔ q.Holds :=
  ClaimTable.hol4_ordered_iff (globals g) (reader d L) c K h
    (fun Δ η => steps L.view (Instances.hol4 (globals g) (K.restrict S) h Δ η) false)
    (fun _ _ => schedule c _) (List.forall_mem_cons.mpr
      ⟨Boolean.operation (D := d.development.world.types) B _ (Boolean.ref (.bin .conj)), ct⟩) laws

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order
