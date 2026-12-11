module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Defs
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.HOL4

/-! # Composition at ground instances of emitted HOL4 definitions -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core HOL4.FromLem
open HOL4.FromLem.Basic.Lowering (Required)

variable {O : HOL4.TypeOps} {p : Mapping.Plan} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}
  {reg w fs} {b : Elaboration.Build .hol reg w fs} {a : Ty 0}
  {s : Subject b a} {retain : Selection} {xs : Fields} {expand : Bool}
  {rs : List (Ref (Basic.Lowering.fragment p b.world B S) 0)}
  {P : Development.InstallPolicy} {C : Development.Contract w.frag}
  (adm : Development.runtime b.world ∈ (Development.linked b P C).contract.admitted)
  {N : HOL4.Model S} (std : @HOL4.FromLem.Standard O b.world.types B N.families)

/-- A named occurrence at its actual, composed type assignment. -/
theorem named_global_iff {F : Fragment} {D : TypeModel} (L : Link B F S) (M : Model F) (K : HOL4.Model S)
    (standard : @HOL4.FromLem.Standard _ D B K.families) (r : Ref F 0) :
    HEq ((L.globals [] r).closed K) (r.eval M Fin.elim0) ↔ AgreesAt L M K Fin.elim0 r :=
  Proofs.global_iff L M K standard r

/-- One standard interpretation for *all* routes and type instances,
including the intrinsic pair constructor. This witness is a model of
the signature. Other imported theories can impose additional laws. -/
theorem mixed_model (plan : Mapping.Plan) (v : Elaboration.World)
    (sep : B.Separated) (data : v.rules.isSome) (eq : Lem.Library.Basic.Op.structural.Realized v.frame) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ v.types B N.families ∧
      ∀ {n} (σ : Fin n → HOL4.Ty O 0) (r : Ref (Basic.Lowering.fragment plan v B S) n),
        Required N σ r :=
  Proofs.mixed_model plan v sep data eq

include adm std in
theorem Checked.hol4_mixed (c : Checked s retain (mixedTable rs) (Basic.Lowering.forget p b.world B S) xs expand)
    (uses : OnUses (Required N Fin.elim0) c.term) :
    letI := b.world.types
    HEq ((Basic.Lowering.closed c.mixed).closed N) (s.term.value b.world.runtime Fin.elim0) := by
  have h := ((Basic.Lowering.closed c.mixed).closed_subst_ground N Fin.elim0).symm.trans
    (Basic.Lowering.value std Fin.elim0 c.mixed uses)
  rw [show params N.families (Fin.elim0 : Fin 0 → _) = Fin.elim0 from funext fun i => i.elim0] at h
  exact h.trans (heq_of_eq (c.mappedValue adm))

include std in
/-- Shared by direct and expanded readbacks of a named declaration. -/
theorem named_equation_iff
    {k sig} {v : Shallow.Value b k sig} {args : Fin sig.arity → Ty 0}
    (u : Mapping.Visible p b.world B S sig) (key : u.route.source = v.key)
    (rhs : HOL4.Term S [] (ty B (sig.body.subst args)))
    (h : letI := b.world.types
      HEq (rhs.closed N) ((Ref.mk sig v.symbol args).eval b.world.runtime Fin.elim0)) :
    (((Mapping.link p b.world B S).globals [] ⟨sig, u, args⟩).eq rhs).closed N = true ↔
      Required N Fin.elim0 ⟨sig, .named u, args⟩ :=
  Proofs.named_equation_iff std u key rhs h

include adm std in
/-- The defining equation for this exact instance replaces the
agreement check on a later use. Only uses in the earlier RHS remain. -/
theorem Checked.mixed_local_iff {k sig} {v : Shallow.Value b k sig} {job} {args : Fin sig.arity → Ty 0}
    (u : Mapping.Visible p b.world B S sig) (key : u.route.source = v.key)
    (rhs : Checked (.specialize v job args) retain (mixedTable rs) (Basic.Lowering.forget p b.world B S)
      (["hol", "def", u.route.target.thy, u.route.target.name] ++ xs) expand)
    (uses : OnUses (Required N Fin.elim0) rhs.term) :
    (rhs.mixedEquation u).closed N = true ↔ Required N Fin.elim0 ⟨sig, .named u, args⟩ :=
  named_equation_iff std u key _ (rhs.hol4_mixed adm std uses)

include adm in
theorem Checked.hol4_mixed_claim {k} {q : Shallow.NamedClaim b k}
    (c : Checked (.claim q) retain (mixedTable rs) (Basic.Lowering.forget p b.world B S) xs expand)
    (K : HOL4.KernelModel O) (standard : @HOL4.FromLem.Standard O b.world.types B K.families)
    (uses : OnUses (Required (K.restrict S) Fin.elim0) c.term) :
    (HOL4.kernelRoom O).Sat (.mk K) (Basic.Lowering.closed c.mixed).lower ↔ q.Holds :=
  (HOL4.sat_lower K _).trans (iff_of_eq (congrArg (· = true) (eq_of_heq (c.hol4_mixed adm standard uses))))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
