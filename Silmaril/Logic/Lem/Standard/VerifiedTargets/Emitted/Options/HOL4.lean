module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Thms

/-! # The imported HOL4 option operations and logical primitives -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options
open Core HOL4.FromLem

variable {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}
  (g : Globals B fragment S 0)

/-- Use the equality fragment for Boolean negation, both instances of
equality and the identity combinator. Leave the option operations named. -/
def globals : Globals B fragment S 0
  | Δ, ⟨_, .op .neg, _⟩ => Boolean.globals B Δ (Boolean.ref .neg)
  | Δ, ⟨_, .op .equiv, _⟩ => Boolean.globals B Δ (Boolean.ref (.bin .equiv))
  | _, ⟨_, .op .id, _⟩ => .lam .bool (.var .here)
  | _, ⟨_, .op .eq, _⟩ => Basic.eqT (ty B opt)
  | Δ, r => g Δ r

variable {D : TypeModel} (e : X D ≃ Option Bool) (N : HOL4.Model S)
  (std : @HOL4.FromLem.Standard _ D B N.families)

include std in
theorem equality : Globals.AgreesAt (globals g) (model e) N Fin.elim0 (ref .eq) := by
  intro Δ η
  exact (Basic.eqT_heq_iff N _ η (value_ty std Fin.elim0 opt) _).mpr (eq_iff e)

include std in
theorem builtins (ct : ∀ r ∈ [ref .absent, ref .present], Globals.AgreesAt g (model e) N Fin.elim0 r) :
    ∀ r ∈ base, Globals.AgreesAt (globals g) (model e) N Fin.elim0 r := by
  simp only [base, List.forall_mem_cons]
  exact ⟨Boolean.operation (D := D) B N (Boolean.ref .neg), fun _ _ => HEq.rfl,
    Boolean.operation (D := D) B N (Boolean.ref (.bin .equiv)), equality g e N std,
    ct _ (.head _), ct _ (.tail _ (.head _)), by simp⟩

variable {ss k xs} {d : Standard.Linked .hol ss} {L : Inputs d.development.world}
    {q : Shallow.NamedClaim d.development k} (c : (reader d L).Observation q xs)
    (K : HOL4.KernelModel O) (h : @HOL4.FromLem.Standard _ d.development.world.types B K.families)

/-- Two constructor alignments and the case, tag, map and bind
equations suffice. There is no equation on the enclosing assertion. -/
theorem hol4_iff
    (ct : ∀ r ∈ [ref .absent, ref .present], Globals.AgreesAt g (model L.view) (K.restrict S) Fin.elim0 r)
    (laws : ∀ Δ η row, row ∈ steps L.view (Instances.hol4 (globals g) (K.restrict S) h Δ η) false → row.holds) :
    (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) (globals g) c.checked.term (fun i => i.elim0)).lower ↔ q.Holds :=
  ClaimTable.hol4_ordered_iff (globals g) (reader d L) c K h
    (fun Δ η => steps L.view (Instances.hol4 (globals g) (K.restrict S) h Δ η) false)
    (fun _ _ => schedule c _) (builtins g L.view _ h ct) laws

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options
