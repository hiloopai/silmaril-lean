module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Source
public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Whole
public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Source
import all Silmaril.Logic.Lem.Datatype.Positive.Branching.Whole
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # From a Boolean branch to branches over every Boolean list -/

namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Example
open Shallow
set_option maxRecDepth 60000

private def z {n : Nat} (e : n = 1) : Fin n := ⟨0, e ▸ Nat.zero_lt_one⟩

private def one {n} (e : n = 1) (a : Fin n → Type) (v : a (z e)) (j : Fin n) : a j := by
  subst n; exact Core.consArg v (fun j => j.elim0) j

@[simp] private theorem one_at {n} (e : n = 1) (a : Fin n → Type) (v : a (z e)) :
    one e a v (z e) = v := by subst n; rfl

section
variable {D : Core.TypeModel} {S : Schema indexed} (R : S.labels.Realizes D)
  (A B C : Core.TyEnv S.header.params) (i : S.header.Index) (l f : S.group.Tag i)
  (v : (S.group.layout i l).arity = 0) (u : (S.group.layout i f).arity = 1)
  (e : Core.Val A (S.labels.args Adapter.anchor i f (z u)) =
    (Bool → Core.Val B (S.header.self Adapter.anchor i)))
  (h : Core.Val B (S.labels.args Adapter.anchor i f (z u)) =
    (List Bool → Core.Val C (S.header.self Adapter.anchor i)))

include R v u e h
private noncomputable def visit (b : Bool) : Bool :=
  let stop δ := R.make Adapter.anchor δ i l (fun j => (Fin.cast v j).elim0)
  let tip := R.make Adapter.anchor B i f (one u _ (cast h.symm (fun _ => stop C)))
  let root := R.make Adapter.anchor A i f (one u _ (cast e.symm (fun x => if x then tip else stop B)))
  let child := cast e (R.select Adapter.anchor A i f root (z u)) b
  let last := cast h (R.select Adapter.anchor B i f child (z u)) []
  let t δ c x := if R.test Adapter.anchor δ i c x then true else false
  if t A f root then (if t B f child then (if t C l last then true else false) else false) else false

private theorem visit_eq (ne : l ≠ f) (b : Bool) : visit R A B C i l f v u e h b = b := by
  cases b <;> simp [visit, ne]
end

@[expose] public section
def src := lem_files% ["spire.lem" => "type tree 'a = End | Grow of ('a -> tree (list 'a))
let tip : tree (list bool) = Grow (fun _xs -> End)
let root : tree bool = Grow (fun b -> if b then tip else End)
let read (b : bool) = match root with | Grow f -> (match f b with | Grow g -> (match g [] with | End -> true | _ -> false end) | _ -> false end) | _ -> false end
assert yes : read true
assert no : read false"]

def decls := (src.val.flatMap Source.typeGroups).head?.getD []
def batch := (success (elaborate ["Spire"] .initial decls) (by lem_rfl)).val
def plan := prepare batch .unit
def target (hol : Bool) := if hol then Surface.Target.hol else .isabelle

noncomputable section
def linked (hol : Bool) :=
  src.link _ _ (plan.withPatterns (target hol)).hooks (by cases hol <;> lem_rfl)

def claim (hol b : Bool) :=
  namedClaim (linked hol).development ["Spire", if b then "yes" else "no"]
    (by cases hol <;> cases b <;> lem_rfl)

attribute [local irreducible] plan
private abbrev i : plan.schema.header.Index := ⟨0, by decide +kernel⟩
private abbrev stop : plan.schema.group.Tag i := ⟨0, by decide +kernel⟩
private abbrev grow : plan.schema.group.Tag i := ⟨1, by decide +kernel⟩
private def A : Core.TyEnv plan.schema.header.params := fun _ => ⟨Bool, false⟩
private def B : Core.TyEnv plan.schema.header.params := fun _ => ⟨List Bool, []⟩
private def C : Core.TyEnv plan.schema.header.params := fun _ => ⟨List (List Bool), []⟩

def read (hol : Bool) :=
  (value? (linked hol).development ["Spire", "read"] ⟨0, .arr .bool .bool⟩).get
    (by cases hol <;> lem_rfl)

theorem read_eq (hol b : Bool) : (read hol).apply Fin.elim0 b = b := by
  refine Eq.trans ?_ (@visit_eq plan.types plan.schema plan.realizes A B C i stop grow ?_ ?_ ?_ ?_ ?_ b)
  all_goals cases hol <;> first | lem_rfl | decide +kernel

theorem observed (hol b : Bool) : (claim hol b).claim.run = b := by
  refine Eq.trans ?_ (read_eq hol b)
  cases hol <;> cases b <;> lem_rfl

private theorem covered (hol : Bool) :
    ((plan.reader (target hol)).files? (linked hol).development.files rfl rfl).isSome := by
  cases hol <;> lem_rfl

attribute [local irreducible] linked
open Reconstruction.Whole

set_option maxHeartbeats 900000 in
/-- Both target rooms reflect each original assertion of either
selection. There is one matched source history per selection. -/
theorem whole (hol : Bool) :
    let dev := (linked hol).development
    let S := Development.adapted dev
    ∃ (x : BatchTree (plan.source (target hol)) (target hol) (linked hol).inputs (Reconstruction.eraseBuild dev))
      (ok : x.Matches (plan.alignment (target hol))),
      ∀ b, ∃ u ∈ goals dev x ok, u.claim = (claim hol b).claim.obligation ∧
        (u.Holds (Development.runtime u.claim.origin) (Prepared.direct dev u) ↔ b = true) ∧
        (∀ V, ((Development.hol4 V).I.obj S).Entails ∅ (HOL4.FromLem.Family.sentence V u.claim.sentence) ↔ b = true) ∧
        ((Development.isabelle.I.obj S).Entails ∅ (ToIsabelle.translate u.claim.sentence) ↔ b = true) := by
  let dev := (linked hol).development
  obtain ⟨x, ok⟩ := (plan.reader (target hol)).covers dev rfl rfl (covered hol)
  refine ⟨x, ok, fun b => ?_⟩
  have mem := dev.obligation_mem (List.mem_of_find?_eq_some (claim hol b).found)
  rw [← goals_eq dev x ok] at mem
  obtain ⟨u, hu, eq⟩ := List.mem_map.mp mem
  have truth : u.Holds (Development.runtime u.claim.origin) (Prepared.direct dev u) ↔ b = true := by
    rw [← u.origin_iff _ _ (Prepared.realized dev u), ← Development.obligation_origin, eq,
      Development.concrete_iff, observed]
  obtain ⟨hl, isa⟩ := u.targets dev _ (Prepared.realized dev u)
  exact ⟨u, hu, eq, truth, fun V => (hl V).trans truth, isa.trans truth⟩

end
end
end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Example
