module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Thms

/-! # Transfer the numerical reads to deep models at the used instances -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted
open Core Native Standard.VerifiedTargets.Emitted

variable {ss : Elaboration.Sources} {c : Claim} {xs ys : Fields}

section
open HOL4.FromLem
variable {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}

/-- Agreement on the actual occurrences suffices, also for functions
returning propositions. The free parameters remain lambda-bound. -/
theorem ground_eq {F : Fragment} {D : TypeModel} {a : Ty 0} (u : Closed F a)
    (M : @Model D F) (g : Globals B F S 0) (N : HOL4.Model S)
    (std : @HOL4.FromLem.Standard O D B N.families)
    (ok : OnUses (Globals.AgreesAt g M N Fin.elim0) u) :
    HEq ((translateWith (Δ := []) g u (fun i => i.elim0)).closed N) (u.value M Fin.elim0) := by
  let v := translateWith (Δ := []) g u (fun i => i.elim0)
  have h := (v.closed_subst_ground N Fin.elim0).symm.trans (eval_with std Fin.elim0 u ok _ (fun i => i.elim0) _ (fun i => i.elim0))
  rw [show params N.families (Fin.elim0 : Fin 0 → _) = Fin.elim0 from funext fun i => i.elim0] at h; exact h

variable {d : Standard.Linked .hol ss} (z : Rat) (g : Globals B Native.F S 0) (K : HOL4.KernelModel O)
  (std : @HOL4.FromLem.Standard O Native.D B K.families)

include std in
theorem Paired.hol4_iff (p : Paired d c xs)
    (ok : OnUses (Globals.AgreesAt g (model false z) (K.restrict S) Fin.elim0) (closed false c)) :
    (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) g (closed false c) (fun i => i.elim0)).lower ↔ p.named.Holds := by
  have e := eq_of_heq (ground_eq _ _ _ _ std ok)
  exact (HOL4.sat_lower K _).trans (iff_of_eq (congrArg (· = true)
    (e.trans ((closed_eq c z false).trans p.source.holds.symm))))

include std in
theorem Native.hol4_raw
    (ok : OnUses (Globals.AgreesAt g (model false z) (K.restrict S) Fin.elim0) (raw c)) :
    HEq ((translateWith (Δ := []) g (raw c) (fun i => i.elim0)).closed (K.restrict S)) (c.test z) :=
  (ground_eq _ _ _ _ std ok).trans (heq_of_eq (raw_eq c z))

end

universe u

theorem Paired.isabelle_iff {d : Standard.Linked .isabelle ss} (p : Paired d c xs)
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (ToIsabelle.frame (closed true c)).sig).Mod)
    (R : Lem.ToHOL.Representation (ToIsabelle.frame (closed true c)).binding (model true 0) Fin.elim0 N.obj.as.object) :
    Isabelle.Pure.Valid N.obj.as (ToIsabelle.fits (closed true c)).sentence ↔ p.named.Holds :=
  (ToIsabelle.represented_valid (closed true c).close _ Fin.elim0 N R).trans
    ⟨fun _ => p.source.holds, fun _ env => by
      rw [show env = (fun i => i.elim0) from funext fun i => i.elim0]; exact closed_eq c 0 true⟩

end Silmaril.Logic.Lem.Library.Numbers.Emitted
