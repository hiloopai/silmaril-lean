module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Whole
public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Datatype.Positive.Branching.Whole
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Branching over all Boolean lists in a linked polymorphic tree -/

namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Example
open Shallow
set_option maxRecDepth 60000

private def z {n : Nat} (e : n = 1) : Fin n := ⟨0, e ▸ Nat.zero_lt_one⟩

private def one {n} (e : n = 1) (a : Fin n → Type) (v : a (z e)) (j : Fin n) : a j := by
  subst n; exact Core.consArg v (fun j => j.elim0) j

@[simp] private theorem one_at {n} (e : n = 1) (a : Fin n → Type) (v : a (z e)) :
    one e a v (z e) = v := by subst n; rfl

section
variable {D : Core.TypeModel} {S : Schema} (R : S.labels.Realizes D)
  (δ : Core.TyEnv S.header.params) (i : S.header.Index) (l f : S.group.Tag i)
  (v : (S.group.layout i l).arity = 0) (u : (S.group.layout i f).arity = 1)
  (e : Core.Val δ (S.labels.args Adapter.anchor i f (z u)) =
    (List Bool → Core.Val δ (S.header.self Adapter.anchor i)))

include R v u e
private def visit (xs : List Bool) : Bool :=
  let leaf := R.make Adapter.anchor δ i l (fun j => (Fin.cast v j).elim0)
  let fork g := R.make Adapter.anchor δ i f (one u _ (cast e.symm g))
  let root := fork (fun (ys : List Bool) => if (if ys.isEmpty then true else false) then leaf else fork (fun _ => leaf))
  let child := cast e (R.select Adapter.anchor δ i f root (z u)) xs
  let outer := if R.test Adapter.anchor δ i f root then true else false
  let inner := if R.test Adapter.anchor δ i l child then true else false
  if outer then (if inner then true else false) else false

private theorem visit_eq (ne : f ≠ l) (xs : List Bool) : visit R δ i l f v u e xs = xs.isEmpty := by
  cases xs <;> simp [visit, ne]
end

@[expose] public section
def src := lem_files% ["canopy.lem" => "type tree 'a = Leaf | Fork of ('a -> tree 'a)
let tip : tree (list bool) = Fork (fun _xs -> Leaf)
let crown : tree (list bool) = Fork (fun xs -> match xs with | [] -> Leaf | _ -> tip end)
let read (xs : list bool) = match crown with | Fork f -> (match f xs with | Leaf -> true | _ -> false end) | _ -> false end
assert yes : read []
assert no : read [true]"]

def decls := (src.val.flatMap Source.typeGroups).head?.getD []
def batch := (success (elaborate ["Canopy"] .initial decls) (by lem_rfl)).val
def plan := batch.prepare .unit
def target (hol : Bool) := if hol then Surface.Target.hol else .isabelle

def linked (hol : Bool) :=
  src.link _ _ (plan.withPatterns (target hol)).hooks (by cases hol <;> lem_rfl)

def claim (hol b : Bool) :=
  namedClaim (linked hol).development ["Canopy", if b then "yes" else "no"]
    (by cases hol <;> cases b <;> lem_rfl)

attribute [local irreducible] plan
private abbrev i : plan.schema.header.Index := ⟨0, by decide +kernel⟩
private abbrev leaf : plan.schema.group.Tag i := ⟨0, by decide +kernel⟩
private abbrev fork : plan.schema.group.Tag i := ⟨1, by decide +kernel⟩
private def δ : Core.TyEnv plan.schema.header.params := fun _ => ⟨List Bool, []⟩

def read (hol : Bool) :=
  (value? (linked hol).development ["Canopy", "read"] ⟨0, .arr (.list .bool) .bool⟩).get
    (by cases hol <;> lem_rfl)

theorem read_eq (hol : Bool) (xs : List Bool) : (read hol).apply Fin.elim0 xs = xs.isEmpty := by
  refine Eq.trans ?_ (@visit_eq plan.types plan.schema plan.realizes δ i leaf fork ?_ ?_ ?_ ?_ xs)
  all_goals cases hol <;> first | lem_rfl | decide +kernel

theorem observed (hol b : Bool) : (claim hol b).claim.run = b := by
  refine Eq.trans ?_ ((read_eq hol (if b then [] else [true])).trans ?_)
  all_goals cases hol <;> cases b <;> lem_rfl

theorem holds (hol b : Bool) : (claim hol b).Holds ↔ b = true := by rw [NamedClaim.Holds, observed]

private theorem covered (hol : Bool) :
    ((plan.reader (target hol)).files? (linked hol).development.files rfl rfl).isSome := by
  cases hol <;> lem_rfl

attribute [local irreducible] linked
open Reconstruction.Whole

/-- One source derivation matches the stored definitions and both goals. -/
theorem whole (hol : Bool) :
    let dev := (linked hol).development
    ∃ (x : BatchTree (plan.source (target hol)) (target hol) (linked hol).inputs (Reconstruction.eraseBuild dev))
      (ok : x.Matches (plan.alignment (target hol))),
      ∀ b, ∃ u ∈ goals dev x ok, u.claim = (claim hol b).claim.obligation ∧
        (u.Holds (Development.runtime u.claim.origin) (Prepared.direct dev u) ↔ b = true) := by
  let dev := (linked hol).development
  obtain ⟨x, ok⟩ := (plan.reader (target hol)).covers dev rfl rfl (covered hol)
  refine ⟨x, ok, fun b => ?_⟩
  have mem := dev.obligation_mem (List.mem_of_find?_eq_some (claim hol b).found)
  rw [← goals_eq dev x ok] at mem
  obtain ⟨u, hu, eq⟩ := List.mem_map.mp mem
  refine ⟨u, hu, eq, ?_⟩
  rw [← u.origin_iff _ _ (Prepared.realized dev u), ← Development.obligation_origin, eq,
    Development.concrete_iff, observed]

open Development HOL4.FromLem

theorem inHOL4 (V : Family.Supply) (b : Bool) :
    ((hol4 V).I.obj (adapted (linked true).development)).Entails ∅
      (Family.sentence V (Development.assertion (claim true b).claim)) ↔ b = true :=
  (native_target_iff (claim true b) ((toHOL4 V).ρ.app _) (hol4_expansive V _)).symm.trans (holds true b)

theorem inIsabelle (b : Bool) :
    (isabelle.I.obj (adapted (linked false).development)).Entails ∅
      (ToIsabelle.translate (Development.assertion (claim false b).claim)) ↔ b = true :=
  (native_target_iff (claim false b) (toIsabelle.ρ.app _) (isabelle_expansive _)).symm.trans (holds false b)

end
end Silmaril.Logic.Lem.Datatype.Positive.Branching.Example
