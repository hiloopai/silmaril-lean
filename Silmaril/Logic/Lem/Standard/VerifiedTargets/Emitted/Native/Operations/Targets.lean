module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Steps

/-! # From checked expansions to the two deep target interpretations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core Directives.Inline

variable {F G : Fragment} {a : Ty 0} {reg fs} {w : Elaboration.World} {keep : Selection} {xs : Fields}
  {P : Development.InstallPolicy} {C : Development.Contract w.frag} {u : Term F Fin.elim0 a}

section HOL4
open HOL4.FromLem

variable {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}
  {b : Elaboration.Build .hol reg w fs} {s : Subject b a} {I : ImportsTable G}
  {l : Templates F b.world.frag 0} {r : Templates F G 0}
  {K : @Model b.world.types G} {N : HOL4.Model S}
  (adm : Development.runtime b.world ∈ (Development.linked b P C).contract.admitted)
  (std : @HOL4.FromLem.Standard _ b.world.types B N.families)

include adm std in
/-- The deep interpretation may replace kernel primitives by terms.
The reader must use the same qualified constants as the translation. -/
theorem Expanded.hol4 (c : Expanded s keep I xs l r u) (g : Globals B G S 0)
    (same : ∀ x ∈ Lem.ToHOL.refs u, realizes l b.world.runtime r K x)
    (ok : OnUses (Globals.AgreesAt g K N Fin.elim0) c.term) :
    letI := b.world.types
    HEq ((translateWith (Δ := []) g c.term (fun i => i.elim0)).closed N)
      (s.term.value b.world.runtime Fin.elim0) := by
  let v := translateWith (Δ := []) g c.term (fun i => i.elim0)
  have h := (v.closed_subst_ground N Fin.elim0).symm.trans (eval_with std Fin.elim0 c.term ok _ (fun i => i.elim0) _ (fun i => i.elim0))
  rw [show params N.families (Fin.elim0 : Fin 0 → _) = Fin.elim0 from funext fun i => i.elim0] at h
  exact h.trans (heq_of_eq (c.value adm same))

variable {p : Mapping.Plan} {rs : List (Ref (Basic.Lowering.fragment p b.world B S) 0)}
  {rhs : Templates F (Basic.Lowering.fragment p b.world B S) 0}
  (c : Expanded s keep (mixedTable rs) xs l rhs u)

def Expanded.mixed : Basic.Lowering.Annotated p B S (c.term.map (Basic.Lowering.forget p b.world B S)) :=
  ⟨c.term, rfl⟩

include adm std in
/-- Use precisely the routes of the mixed printer. The optimizer laws
concern the source coordinates. Earlier mixed and native-law rows can
supply the second list of obligations by `Equation.discharge`. -/
theorem Expanded.hol4_mixed
    (same : letI := b.world.types
      ∀ x ∈ Lem.ToHOL.refs u, realizes l b.world.runtime rhs
        (b.world.runtime.reduct (Basic.Lowering.forget p b.world B S)) x)
    (ok : ∀ x ∈ Lem.ToHOL.refs c.term, Basic.Lowering.Required N Fin.elim0 x) :
    letI := b.world.types
    groundValue std (Basic.Lowering.closed c.mixed) = s.term.value b.world.runtime Fin.elim0 :=
  letI := b.world.types
  (groundValue_mixed std c.mixed ok).trans
    ((Term.eval_map _ b.world.runtime _ c.term _).trans (c.value adm same))

end HOL4

section Isabelle
universe v

variable {b : Elaboration.Build .isabelle reg w fs} {I : ImportsTable G}
  {l : Templates F b.world.frag 0} {r : Templates F G 0} {K : @Model b.world.types G}
  (adm : Development.runtime b.world ∈ (Development.linked b P C).contract.admitted)

include adm in
theorem Expanded.isabelle_claim {k} {q : Shallow.NamedClaim b k} {u : Term F Fin.elim0 .bool}
    (c : Expanded (.claim q) keep I xs l r u)
    (same : ∀ x ∈ Lem.ToHOL.refs u, realizes l b.world.runtime r K x)
    (N : ((Isabelle.rooms.{v} Isabelle.HOL.axioms).obj (ToIsabelle.frame c.term).sig).Mod)
    (R : Lem.ToHOL.Representation (ToIsabelle.frame c.term).binding K Fin.elim0 N.obj.as.object) :
    Isabelle.Pure.Valid N.obj.as (ToIsabelle.fits c.term).sentence ↔ q.Holds :=
  (ToIsabelle.represented_valid c.term.close K Fin.elim0 N R).trans
    ⟨fun h => (c.value adm same).symm.trans (h _), fun h env => by
      rw [show env = (fun i => i.elim0) from funext fun i => i.elim0]; exact (c.value adm same).trans h⟩

end Isabelle
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
