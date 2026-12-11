module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Check
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Check
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Read

/-! # Meaning of accepted native readbacks

The native term is decoded before comparison. Import equations and
carrier conversions are obligations on the model of that term.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core
open Elaboration (World Build Key)

variable {w : World} {reg fs} {a : Ty 0} {retain : Selection} {xs : Fields} {expand : Bool}
  {P : Development.InstallPolicy} {C : Development.Contract w.frag}
  {T : TypeModel}

/-- The typed reader consumes the complete input and resolves every
reference, including those underneath abstractions. -/
theorem read_exact {F : Fragment} {I : ImportsTable F} {header : Fields} {v : Term F Fin.elim0 a}
    (ok : read I header a xs = some v) :
    xs.take 4 = header ∧ xs = header ++ typeFields a ++ bodyFields I v.erase ∧
      ∀ r ∈ Lem.ToHOL.refs v, I.find (I.name r) r.type = some r :=
  Proofs.read_exact ok

/-- Every field, in order, is recovered from the selected output
header and the decoded, typechecked term. -/
theorem Subject.fields {F : Fragment} {t : Surface.Target} {b : Build t reg w fs}
    (s : Subject b a) {I : ImportsTable F} {v : Term F Fin.elim0 a} (e : s.decode I xs = some v) :
    s.header = some (xs.take 4) ∧ xs = xs.take 4 ++ typeFields a ++ bodyFields I v.erase := by
  obtain ⟨head, h, ok⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨same, full, _⟩ := read_exact ok
  rw [same]; exact ⟨h, full⟩

/-- Every occurrence resolves to exactly one instance at its qualified
name and monotype, including those beneath binders. -/
theorem Subject.resolved {F : Fragment} {t : Surface.Target} {b : Build t reg w fs}
    (s : Subject b a) {I : ImportsTable F} {v : Term F Fin.elim0 a} (e : s.decode I xs = some v) :
    ∀ r ∈ Lem.ToHOL.refs v, I.find (I.name r) r.type = some r := by
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp e
  exact (read_exact ok).2.2

theorem Subject.uses {F : Fragment} {t : Surface.Target} {b : Build t reg w fs}
    (s : Subject b a) {I : ImportsTable F} {v : Term F Fin.elim0 a} (e : s.decode I xs = some v) :
    Lem.ToHOL.refs v ⊆ I.instances := fun r hr =>
  List.mem_of_mem_filter (((I.find_iff _ _).mp (s.resolved e r hr)).symm ▸ List.mem_singleton_self r)

theorem Checked.fields {F : Fragment} {t : Surface.Target} {b : Build t reg w fs}
    {s : Subject b a} {I : ImportsTable F} {f} (c : Checked s retain I f xs expand) :
    s.header = some (xs.take 4) ∧ xs = xs.take 4 ++ typeFields a ++ bodyFields I c.term.erase :=
  s.fields c.decoded

/-- The global under its empty type telescope observes the declaration
in any chosen source model. -/
theorem Subject.definition_value {t : Surface.Target} {b : Build t reg w fs} {k : Key}
    (v : Shallow.Value b k ⟨0, a⟩) (job) (M : Model b.world.frag) :
    (Subject.definition v job).term.value M Fin.elim0 = M _ v.symbol Fin.elim0 := by
  have h := (Ref.mk (F := b.world.frag) ⟨0, a⟩ v.symbol Ty.param).eval_term a.subst_id M Fin.elim0
    (Γ := Fin.elim0) (fun i => i.elim0)
  exact eq_of_heq h

/-- Expansion is justified by the actual linked equations in every
admitted model. It changes neither the fields nor the backend term. -/
theorem Checked.mappedValue {F : Fragment} {t : Surface.Target} {b : Build t reg w fs}
    {s : Subject b a} {I : ImportsTable F} {f} (c : Checked s retain I f xs expand)
    {M : Model b.world.frag}
    (adm : Interpretation.mk T M ∈ (Development.linked b P C).contract.admitted) :
    (c.term.map f).value M Fin.elim0 = s.term.value M Fin.elim0 := by
  have h := congrArg (fun t => t.value M Fin.elim0) c.compared
  unfold Subject.compareRead at h; split at h
  · exact (unfold_eval _ adm _ _ _ _).symm.trans (h.trans (unfold_eval _ adm _ _ _ _))
  · exact h.trans (unfold_eval _ adm _ _ _ _)

section HOL4

open HOL4.FromLem

variable {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}
  {plan : Mapping.Plan} {b : Build .hol reg w fs}

/-- Read the kernel identities from exactly the routes used by the
deep printer. There is no second renaming table. -/
def hol4Table {v : World} (rs : List (Ref (Mapping.fragment plan v B S) 0)) :
    ImportsTable (Mapping.fragment plan v B S) :=
  ⟨fun r => [r.sym.route.target.thy, r.sym.route.target.name], rs⟩

variable {s : Subject b a} {rs : List (Ref (Mapping.fragment plan b.world B S) 0)}
  (c : Checked s retain (hol4Table rs) (Mapping.forget plan b.world B S) xs)

def Checked.annotated : Mapping.Annotated plan B S (unfoldTerm b.files.extension retain s.term) :=
  ⟨c.term, c.source⟩

/-- Infer the denotation of the *read* expression in any compatible
model. The annotation supplies qualified scheme lookup for every use. -/
theorem Checked.hol4 {M : Model b.world.frag}
    (adm : Interpretation.mk T M ∈ (Development.linked b P C).contract.admitted)
    {N : HOL4.Model S} (std : HOL4.FromLem.Standard B N.families)
    (uses : Mapping.Compatible M N Fin.elim0 c.annotated) :
    HEq (((HOL4.FromLem.closed (Mapping.link plan b.world B S) c.term).subst Fin.elim0).closed N)
      (s.term.value M Fin.elim0) := by
  have eq : params N.families (Fin.elim0 : Fin 0 → _) = Fin.elim0 := funext fun i => i.elim0
  have h := hol4_value _ _ adm std Fin.elim0 s.term c.annotated uses
  rw [eq] at h; exact h

theorem Checked.compatible_iff (M : Model b.world.frag) (N : HOL4.Model S) :
    Mapping.Compatible M N Fin.elim0 c.annotated ↔
      ∀ r ∈ Lem.ToHOL.refs c.term, AgreesAt (Mapping.link plan b.world B S)
        (M.reduct (Mapping.forget plan b.world B S)) N Fin.elim0 r :=
  Mapping.onUses_iff _ _

/-- Discharge a later use by checking its defining equation in the
*same* native model. No comparison of the whole later term is assumed. -/
theorem Checked.hol4_local_iff {M : Model b.world.frag}
    (adm : Interpretation.mk T M ∈ (Development.linked b P C).contract.admitted)
    {N : HOL4.Model S} (std : HOL4.FromLem.Standard B N.families)
    {k : Key} {v : Shallow.Value b k ⟨0, a⟩} {job}
    (u : Mapping.Visible plan b.world B S ⟨0, a⟩) (key : u.route.source = v.key)
    (rhs : Checked (.definition v job) retain (hol4Table rs) (Mapping.forget plan b.world B S)
      (["hol", "def", u.route.target.thy, u.route.target.name] ++ xs))
    (uses : Mapping.Compatible M N Fin.elim0 rhs.annotated) :
    let L := Mapping.link plan b.world B S
    let r : Ref (Mapping.fragment plan b.world B S) 0 := ⟨_, u, Fin.elim0⟩
    HEq (N.value _ _ u.declared Fin.elim0) (((HOL4.FromLem.closed L rhs.term).subst Fin.elim0).closed N) ↔
      AgreesAt L (M.reduct (Mapping.forget plan b.world B S)) N Fin.elim0 r := by
  have h := (rhs.hol4 adm std uses).trans (heq_of_eq (Subject.definition_value v job M))
  exact Iff.trans ⟨fun eq => eq.trans h, fun ok => ok.trans h.symm⟩ (Proofs.local_iff M N v u key)

end HOL4

section Isabelle

universe u
variable {b : Build .isabelle reg w fs} {s : Subject b a} {I : ImportsTable b.world.frag}
  (c : Checked s retain I (.id _) xs expand)
  {M : Model b.world.frag}
  (adm : Interpretation.mk T M ∈ (Development.linked b P C).contract.admitted)

/-- Carry the same selected native interpretation across different layouts.
The obligations concern exactly the instances in this binding. -/
def transferSlots {F : Fragment} {T : TypeModel} {l : Lem.ToHOL.Layout 0}
    {bind : Lem.ToHOL.Binding F l} {M K : Model F} {N : HOLLight.Model.{u} l.sig}
    (R : Lem.ToHOL.Representation bind K Fin.elim0 N)
    (same : ∀ r ∈ bind.refs, r.eval K Fin.elim0 = r.eval M Fin.elim0) :
    Lem.ToHOL.Representation bind M Fin.elim0 N :=
  { R with slot := fun ρ _ r hr => (same r (List.mem_of_getElem? hr)) ▸ R.slot ρ hr }

/-- A single interpretation per qualified name and ground type, linked
to the occurrence slots in the read term. The slot premise may be
discharged by `slot_iff` from a deep native equation. -/
def Checked.ofImports {N : HOLLight.Model.{u} (Lem.ToHOL.layout c.term).sig}
    (A : Lem.ToHOL.AtomEquiv T (Lem.ToHOL.layout c.term) Fin.elim0 N)
    (native : Key → (B : Ty 0) → Option (@Val _ T Fin.elim0 B))
    (op : ∀ r ∈ Lem.ToHOL.refs c.term, native (I.name r) r.type = some (r.eval M Fin.elim0))
    (slots : ∀ ρ {j : Nat} {r : Ref b.world.frag 0} (hr : (Lem.ToHOL.refs c.term)[j]? = some r) {v},
      native (I.name r) r.type = some v →
      HOLLight.ConstEval N ρ (.user j []) (Lem.ToHOL.ty (Lem.ToHOL.layout c.term).types r.type)
        (A.encode ρ r.type ((Lem.ToHOL.binding c.term).covers (List.mem_of_getElem? hr)) v)) :
    Lem.ToHOL.Representation (Lem.ToHOL.binding c.term) M Fin.elim0 N :=
  .ofAtoms _ _ A (fun ρ _ r hr => slots ρ hr (op r (List.mem_of_getElem? hr)))

include adm in
theorem Checked.value : c.term.value M Fin.elim0 = s.term.value M Fin.elim0 := by
  simpa only [Term.map_id] using c.mappedValue adm

include adm in
/-- The occurrence slots in the target are allocated from the decoded
RHS. Only ground carrier and primitive checks enter the representation. -/
theorem Checked.isabelle {N : HOLLight.Model.{u} (Lem.ToHOL.layout c.term).sig}
    (R : Lem.ToHOL.Representation (Lem.ToHOL.binding c.term) M Fin.elim0 N)
    (ρ : HOLLight.TypeValuation.{u}) (ν : HOLLight.FreeEnv N ρ) :
    (Lem.ToHOL.checked c.term).denote N ρ ν .empty =
      R.encode ρ ((Lem.ToHOL.represents_term c.term).covers (Lem.ToHOL.fits c.term).covers)
        (s.term.value M Fin.elim0) := by
  have env : R.pull ρ (Lem.ToHOL.fits c.term) ν .empty = (fun i => i.elim0) := funext fun i => i.elim0
  rw [Lem.ToHOL.checked, R.denote, env, ← c.value adm]; rfl

include adm in
theorem Checked.isabelle_claim {k : Key} {q : Shallow.NamedClaim b k}
    (cert : Checked (.claim q) retain I (.id _) xs expand)
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (ToIsabelle.frame cert.term).sig).Mod)
    (R : Lem.ToHOL.Representation (ToIsabelle.frame cert.term).binding M Fin.elim0 N.obj.as.object) :
    Isabelle.Pure.Valid N.obj.as (ToIsabelle.fits cert.term).sentence ↔ q.claim.term.value M Fin.elim0 = true :=
  (ToIsabelle.represented_valid cert.term.close M Fin.elim0 N R).trans
    ⟨fun h => (cert.value adm).symm.trans (h _),
     fun h env => by rw [show env = (fun i => i.elim0) from funext fun i => i.elim0]; exact (cert.value adm).trans h⟩

end Isabelle

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
