module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Defs
public import Silmaril.Logic.HOL4.FromLem.Family.Source
import Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering

public section

/-! # Preservation at the uses in a mixed HOL4 translation -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering

open Lem

variable {O : TypeOps} {p : Mapping.Plan} {w : Elaboration.World} {L : Library O} {S : Signature O}
  {n d : Nat} {Γ : Core.Ctx n d} {Δ : List (Ty O n)} {a : Core.Ty n}
  {N : Model S} (std : @Standard O w.types L N.families) (σ : Fin n → Ty O 0)

include std in
/-- Only references in the inspected term need a contract. Variables
are supplied separately and may be functions on arbitrary carriers. -/
theorem eval {t : Core.Term w.frag Γ a} (u : Annotated p L S t) (ok : OnUses (Required N σ) u.val)
    (v : Slots L Γ Δ) (ρ : @Core.Env _ _ w.types (params N.families σ) Γ)
    (η : Env N.families (Δ.map (Fam.subst σ)))
    (vars : ∀ i, HEq ((Term.var ((v i).subst σ)).denote N η) (ρ i)) :
    letI := w.types
    HEq (((translateWith globals u.val v).subst σ).denote N η) (t.eval w.runtime (params N.families σ) ρ) := by
  let _ := w.types
  apply (eval_with std σ u.val (OnUses.mono (Proofs.Logic.HOL4.FromLem.Basic.Lowering.leaf std σ) _ ok) v ρ η vars).trans
  exact heq_of_eq ((Core.Term.eval_map _ w.runtime _ u.val ρ).symm.trans
    (congrArg (fun x => x.eval w.runtime _ ρ) u.property))

include std in
theorem value {t : Core.Term w.frag Fin.elim0 a} (u : Annotated p L S t) (ok : OnUses (Required N σ) u.val) :
    letI := w.types
    HEq (((closed u).subst σ).closed N) (t.value w.runtime (params N.families σ)) :=
  eval std σ u ok _ _ _ fun i => i.elim0

include std in
theorem closed_bool {t : Elaboration.ClosedBool w.frag} (u : Annotated p L S t)
    (ok : OnUses (Required N Fin.elim0) u.val) :
    (closed u).closed N = @Core.Term.value _ w.types _ _ w.runtime t Fin.elim0 := by
  have h := ((closed u).closed_subst_ground N Fin.elim0).symm.trans (value std Fin.elim0 u ok)
  have e : params N.families Fin.elim0 = Fin.elim0 := funext fun i => i.elim0
  rw [e] at h; exact eq_of_heq h

include std in
theorem claim_run {c : Elaboration.Claim w} (u : Annotated p L S c.term)
    (ok : OnUses (Required N Fin.elim0) u.val) : (closed u).closed N = c.run :=
  closed_bool std u ok

/-- Compare the actual named and inline kernel term with the source
claim's generated component in the institutional family. -/
theorem claim_iff {c : Elaboration.Claim w} (u : Annotated p L S c.term) (K : KernelModel O)
    (standard : @Standard O w.types L K.families) (ok : OnUses (Required (K.restrict S) Fin.elim0) u.val)
    (V : Family.Supply) :
    (kernelRoom O).Sat (.mk K) (closed u).lower ↔ Family.family.holds ⟨_, w.runtime⟩ (Family.claim V c) := by
  exact (sat_lower K (closed u)).trans ((iff_of_eq (congrArg (· = true)
    (claim_run (N := K.restrict S) standard u ok))).trans (Family.claim_run_iff V c).symm)

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering
