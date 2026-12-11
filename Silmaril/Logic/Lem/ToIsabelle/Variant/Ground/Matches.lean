module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Guarded
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Certificate
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Exact specialization of the linked reader and its two assertions -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Saved
open Core Datatype.Indexed.Ground.Client
open scoped Shallow
set_option maxRecDepth 30000
attribute [local irreducible] before after ids patterns bud fallen

theorem reader_accepted : read?.isSome := by lem_rfl
def reader := read?.get reader_accepted

theorem read_generated : GeneratedBy ids patterns.translate? (.arr root .bool) reader.src.body.erase reader.dst.body.erase :=
  checkSavedWith?_generated ids patterns.translate? _ _ reader (Option.some_get reader_accepted).symm

attribute [local irreducible] reader

/-- The published readers agree on every corresponding tree, including
both ways of missing the nested pattern. -/
theorem read_eq (x : Value tw.types (ids.dst Programs.v)) :
    tw.runtime _ reader.dst.sym Fin.elim0 x = sw.runtime _ reader.src.sym Fin.elim0 ((ids.maps Programs.v).back x) := by
  have h := congrFun reader.symbols ((ids.maps Programs.v).back x)
  exact (congrArg (tw.runtime _ reader.dst.sym Fin.elim0) ((ids.maps Programs.v).back.symm_apply_apply x)).symm.trans h

def useReader := [reader.binding ids (.arr root .bool), bud.binding ids (.arr .bool root), fallen.binding ids root]

def sourceClaim : Bool → Elaboration.Claim sw
  | true => (Shallow.namedClaim before.development ["Client", "hit"] (by lem_rfl)).claim
  | false => (Shallow.namedClaim before.development ["Client", "miss"] (by lem_rfl)).claim

def targetClaim : Bool → Elaboration.Claim tw
  | true => (Shallow.namedClaim after.development ["Client", "hit"] (by lem_rfl)).claim
  | false => (Shallow.namedClaim after.development ["Client", "miss"] (by lem_rfl)).claim

def claim? (b : Bool) :=
  checkTerms? ids useReader .bool (sourceClaim b).term.erase (targetClaim b).term.erase

theorem claim_generated (b : Bool) :
    Generated ids useReader .bool (sourceClaim b).term.erase (targetClaim b).term.erase :=
  ((claim? b).get (by cases b <;> lem_rfl)).down

noncomputable def parsed (b : Bool) : Program sw.runtime tw.runtime .empty .bool :=
  Elaborates.program (s := (sourceClaim b).term) (t := (targetClaim b).term) (claim_generated b).elaborates

theorem claim_iff (b : Bool) :
    (translate (Development.assertion (targetClaim b))).holds (expand (Development.runtime tw)) ↔
      (translate (Development.assertion (sourceClaim b))).holds (expand (Development.runtime sw)) :=
  client_iff (parsed b)

private theorem outcome (b : Bool) : (targetClaim b).run = b := by
  cases b
  · exact Eq.trans (by lem_rfl) Example.miss_false
  · exact Eq.trans (by lem_rfl) Example.hit_holds

/-- The actual hit holds, and the actual miss is false, in each expanded model. -/
theorem assertions (b : Bool) :
    ((translate (Development.assertion (sourceClaim b))).holds (expand (Development.runtime sw)) ↔ b = true) ∧
    ((translate (Development.assertion (targetClaim b))).holds (expand (Development.runtime tw)) ↔ b = true) := by
  have h := (claim_run_iff (targetClaim b)).trans (iff_of_eq (congrArg (· = true) (outcome b)))
  exact ⟨(claim_iff b).symm.trans h, h⟩

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example.Saved
