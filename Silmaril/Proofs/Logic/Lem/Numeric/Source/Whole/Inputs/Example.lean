module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Inputs.Example
import all Silmaril.Logic.Lem.Shallow.Standard

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole.InputExample.Proofs
open scoped Shallow
open Core (Interpretation)
variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

-- Keep both the prefix and the client extension accessible for the
-- countermodel. The resumed parse has exactly these two inputs.
private abbrev link :=
  let resumed := useFile.resume (seed ht) (by rcases ht with rfl | rfl <;> lem_rfl)
  { resumed with source := { resumed.source with development := batch ht } }
private abbrev copySite := ((CrossTarget.Scheduled.sites (batch ht).files).attach[2]?).get
  (by rcases ht with rfl | rfl <;> lem_rfl)
private abbrev a := (copySite ht).val
private def header? := match (a ht).decl.val with
  | .value (.plain ts b) => some (ts, b) | _ => none
private def header := (header? ht).get (by rcases ht with rfl | rfl <;> lem_rfl)
private def rhs := (Elaboration.bindingRhs (header ht).2).get (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem tables {F} {M : Interpretation F} {u v : Family F} (h : u = v) :
    HEq (M.reduct u.hom) (M.reduct v.hom) := by cases h; rfl

private theorem same (P : Development.InstallPolicy) (ref : ∀ k, ReferenceFamilyAt P k) C
    (N : (Development.linked (batch ht) P C).Model) :
    N.val.reduct (left ht) = N.val.reduct (right ht) := by
  have job := CrossTarget.Scheduled.Site.job_mem (copySite ht).property
  have shape : (a ht).decl = ⟨(a ht).decl.span, .value (.plain (header ht).1 (header ht).2)⟩ := by
    rcases ht with rfl | rfl <;> lem_rfl
  change Elaboration.Job.install (a ht).scope (a ht).decl (a ht).pub ∈ (batch ht).files.jobs at job
  rw [shape] at job
  have key : (a ht).scope.key (rhs ht).1.val = (dst ht).key := by rcases ht with rfl | rfl <;> lem_rfl
  obtain ⟨_, u, v, _, kv, ne, eq⟩ := forwarded_at (link ht) (x := (rhs ht).1) (rhs := (rhs ht).2)
    (path := ["Use","copy"]) job (by rcases ht with rfl | rfl <;> decide +kernel)
    (by rcases ht with rfl | rfl <;> lem_rfl) (by rcases ht with rfl | rfl <;> lem_rfl)
    (by rcases ht with rfl | rfl <;> lem_rfl) (key.symm ▸ (dst ht).resolves)
  have keys : (client ht).world.families.map Prod.fst = [(src ht).key, (dst ht).key] := by
    rcases ht with rfl | rfl <;> lem_rfl
  have alive : u.key ∈ (client ht).world.families.map Prod.fst := by
    obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp u.found
    change (client ht).world.families = _ at eq
    rw [eq]; exact List.mem_map_of_mem (List.mem_append_right _ (.head _))
  have ku : u.key = (src ht).key := by
    rw [keys, ← kv.trans key] at alive
    simpa [ne] using alive
  have incoming := (e ht).family (src ht).found
  have outgoing := (dst ht).found
  rw [← ku] at incoming
  rw [← kv.trans key] at outgoing
  exact eq_of_heq ((tables (Option.some.inj (incoming.symm.trans u.found))).trans
    ((heq_of_eq (eq P (ref _) (ref _) C N).symm).trans (tables (Option.some.inj (v.found.symm.trans outgoing)))))

private theorem matched : Standard.Denotation.Whole.Justified (aligned ht)
    (meaning t (seed ht).prepared.types) (batch ht) Development.pinned := by
  exact Standard.Denotation.Whole.aligned ((Reconstruction.Whole.build_ready_iff _).mpr (coverage ht))
    (fun _ h => Matches.input h)

open Development (pinned freshReference runtime fixed follow)
open Development.Target (EquationCompiler)

private def observe {F} (M : Interpretation F) (i : F.Const kind) : Bool :=
  letI := M.types
  M.terms kind i Fin.elim0 ((arg.erase one).denote Fin.elim0).point

private theorem flipped {F} (M : Interpretation F) (i : F.Const kind) :
    observe (flip M i) i = !observe M i := by
  unfold flip observe
  dsimp only
  erw [dite_eq_left (show kind = kind ∧ HEq i i from ⟨rfl, HEq.rfl⟩)]

private def atOne (M : Interpretation sig.scheme.fragment) :=
  observe M (.mk one pos : sig.scheme.Instance kind)

private theorem changed :
    atOne ((bad ht).reduct (src ht).hom) ≠ atOne ((original ht).reduct (src ht).hom) := by
  intro h
  exact (Bool.not_eq_self _).mp ((flipped (original ht) (slot ht)).symm.trans h)

private theorem pin : runtime (client ht).world ∈
    (follow pinned (batch ht).files.extension (fixed _)).admitted :=
  (Development.runtime_admitted _ _).mpr ⟨rfl, fun _ h => h.elim⟩

private theorem stays (N : (Development.linked (client ht) freshReference (prior ht)).Model) :
    atOne (N.val.reduct (left ht)) ≠ atOne (N.val.reduct (right ht)) := by
  have ref := same ht pinned pinned_at _ ⟨_, pin ht⟩
  have old := ((Development.inclusion freshReference (e ht) (prior ht)).reduct N).property.1
  change N.val.reduct (Development.inclusion freshReference (e ht) (prior ht)).hom = bad ht at old
  rw [Development.inclusion_hom] at old
  have free : (seed ht).development.world.familyAt (dst ht).key = none := by
    rcases ht with rfl | rfl <;> lem_rfl
  have stable := family_reduct (e ht) free (dst ht).found (fresh_at _) (prior ht) N.val N.property
  intro agree
  apply changed ht
  rw [← old]; unfold original; erw [← Development.runtime_reduct (e ht)]
  exact agree.trans (congrArg atOne (stable.trans ref.symm))

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}
  (E : EquationCompiler c)

theorem works (expansive : c.ModelExpansive) : Result ht E := by
  let f := (batch ht).files.extension
  obtain ⟨I, ⟨hi, _, X, solves, eq, ys⟩, _⟩ := (matched ht).joint E expansive (fixed _)
    (Development.pinned_bijective f (fixed _) (Development.no_laws _)) ⟨_, rfl, fun _ h => h.elim⟩
  have ok := (E.admitted_iff pinned f (fixed _) X).mpr ⟨solves, eq.symm ▸ hi⟩
  exact ⟨X, ok, solves, (sig.scheme.comparison_iff E _ _ X).mpr (same ht pinned pinned_at _ ⟨_, ok⟩), ys⟩

theorem fails (expansive : c.ModelExpansive) : Failure ht E := by
  have types : ∀ M ∈ (prior ht).admitted, (seed ht).development.world.types = M.types := by
    rintro M ⟨rfl, _⟩; rfl
  obtain ⟨M, _⟩ := (Development.fresh_bijective (e ht) (prior ht) types).2 ⟨_, rfl, fun _ h => h.elim⟩
  obtain ⟨X, eq⟩ := expansive _ M.val
  change c.mod _ X = M.val at eq
  have ok : c.mod _ X ∈ (follow freshReference (e ht) (prior ht)).admitted := eq.symm ▸ M.property
  refine ⟨X, ok, ((E.admitted_iff _ _ _ X).mp ok).1, fun cmp => stays ht ⟨_, ok⟩ ?_⟩
  have h := (sig.scheme.comparison_at_iff E _ _ X one pos).mp cmp
  exact congrFun (congrFun h Fin.elim0) _

end Silmaril.Logic.Lem.Numeric.Source.Whole.InputExample.Proofs
