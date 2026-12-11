module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client.Saved
public import Silmaril.Logic.HOL4.FromLem.Family.Source
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Instance

/-! # Qualified specializations of original scheme instances and assertions -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client

open Lem
open Lem.Datatype.Indexed.Ground.Client (InstanceCertificate Elaborates run)

variable {O : TypeOps} {B : Library O} {S : Signature O} {K : KernelModel O}
  {w : Elaboration.World} {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  (std : @FromLem.Standard O d.development.world.types B K.families)

include std in
/-- A monomorphic destination denotes a specific closed instance
of the original scheme. The certificate retains the ordered argument
list, even for parameters absent from the result. -/
theorem instance_iff {F : Core.Fragment} {L : Link B F S} {f : Core.Hom F d.development.world.frag}
    {n} {ids : Lem.Datatype.Indexed.Ground.Client.Names w.types d.development.world.types n}
    {go k args a} (c : InstanceCertificate (w := w) (v := d.development.world) ids go k args a)
    {r : Core.Ref F 0} (lookup : d.development.world.lookup k = some ⟨r.scheme, f _ r.sym⟩) :
    HEq ((L.globals [] r).closed (K.restrict S))
      ((a.types ids.maps).back.symm (run w.runtime (c.src.ref.term (Γ := Fin.elim0) c.fits) (fun i => i.elim0))) ↔
      Required d L f K r := by
  rw [← (a.types ids.maps).back.eq_symm_apply.mpr (c.symbols (Γ := Fin.elim0) (fun i => i.elim0))]
  exact lookup_iff std lookup c.dst.found

variable {p : Mapping.Plan} {x : Elaboration.Claim w} {y : Elaboration.Claim d.development.world}
  (u : Mapping.Annotated p B S y.term)
  (pair : Elaborates w d.development.world .empty .bool x.term.erase y.term.erase)
  (ok : Mapping.Compatible d.development.world.runtime (K.restrict S) Fin.elim0 u)

include std pair ok in
/-- The actual sorted target term has the Boolean value of the
original linked claim. Agreement concerns only the instances in the
annotation and can be discharged via a checked schedule. -/
theorem claim_value :
    ((closed (Mapping.link p _ B S) u.val).subst Fin.elim0).closed (K.restrict S) = x.run := by
  refine (Mapping.claim_run p B S y u _ std ok).trans ?_
  let q : Lem.Datatype.Indexed.Ground.Client.Program w.runtime d.development.world.runtime .empty .bool :=
    Elaborates.program (s := x.term) (t := y.term) pair
  exact (q.same_bool (fun i => i.elim0)).trans
    (congrArg (run w.runtime x.term) (funext fun i => i.elim0))

include std pair ok in
theorem claim_iff (V : Family.Supply) :
    (kernelRoom O).Sat (.mk K) ((closed (Mapping.link p _ B S) u.val).subst Fin.elim0).lower ↔
      Family.family.holds (Development.runtime w) (Family.claim V x) := by
  erw [sat_lower, claim_value std u pair ok]
  exact (Family.claim_run_iff V x).symm

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client
