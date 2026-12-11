module

public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Datatype.Indexed.Fold.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Reconstruction.Whole.Standard

/-! # Reading a Boolean branch at both inputs in a linked Lem tree -/

namespace Silmaril.Logic.Lem.Datatype.Indexed.Power
open Shallow
set_option maxRecDepth 60000

private def z {n : Nat} (e : n = 1) : Fin n := ⟨0, e ▸ Nat.zero_lt_one⟩

private def one {n} (e : n = 1) (a : Fin n → Type) (v : a (z e)) (j : Fin n) : a j := by
  subst n; exact Core.consArg v (fun j => j.elim0) j

@[simp] private theorem one_at {n} (e : n = 1) (a : Fin n → Type) (v : a (z e)) :
    one e a v (z e) = v := by subst n; rfl

section
variable {D : Core.TypeModel} {S : Indexed.Schema}
    (R : S.labels.Realizes D) (i : S.header.Index) (q : Indexed.Instance (S.heads i))
    (l f : S.group.Tag i) (v : (S.group.layout i l).arity = 0) (u : (S.group.layout i f).arity = 1)
    (e : Core.Val q.2 (S.labels.args i q.1 f (z u)) = (Bool → Carrier D (S.heads i) q))

include R v u e
private def visit (b : Bool) : Bool :=
  let leaf := R.make i q l (fun j => (Fin.cast v j).elim0)
  let fork g := R.make i q f (one u _ (cast e.symm g))
  let top := fork (fun x => if x then leaf else fork (fun _ => leaf))
  let child := cast e (R.select i q f top (z u)) b
  let outer := if R.test i q f top then true else false
  let inner := if R.test i q l child then true else false
  if outer then (if inner then true else false) else false

private theorem visit_eq (ne : f ≠ l) (b : Bool) : visit R i q l f v u e b = b := by
  cases b <;> simp [visit, ne]
end

@[expose] public section
def src := lem_files% ["branch.lem" => "type tree = Leaf | Fork of (bool -> tree)
let tip = Fork (fun b -> Leaf)
let top = Fork (fun b -> if b then Leaf else tip)
assert yes : match top with | Fork g -> (match g true with | Leaf -> true | _ -> false end) | _ -> false end
assert no : match top with | Fork g -> (match g false with | Leaf -> true | _ -> false end) | _ -> false end"]

def target (hol : Bool) := if hol then Surface.Target.hol else .isabelle
def linked (hol : Bool) := src.standard (target hol) (by cases hol <;> lem_rfl)
def claim (hol b : Bool) :=
  namedClaim (linked hol).development ["Branch", if b then "yes" else "no"]
    (by cases hol <;> cases b <;> lem_rfl)

private def domain := lem_files% ["branch.lem" => "type tree = Leaf | Fork of (tree -> bool)"]
private def unseeded := lem_files% ["branch.lem" => "type tree = Fork of (bool -> tree)"]

private theorem rejected (hol : Bool) :
    (Standard.linkFiles (target hol) domain.val).toOption.isSome = false ∧
    (Standard.linkFiles (target hol) unseeded.val).toOption.isSome = false := by
  cases hol <;> constructor <;> lem_rfl

private theorem covered (hol : Bool) : (Reconstruction.Whole.readLinked? (linked hol)).isSome := by
  cases hol <;> lem_rfl

private abbrev plan (h : Bool) := (linked h).prepared.groups
private def family (h : Bool) := (plan h).indexed[0]'(by cases h <;> decide +kernel)
private theorem realizes (h : Bool) : (family h).schema.labels.Realizes (plan h).types :=
  (plan h).realizesIndexed (family h) (List.getElem_mem _)

attribute [irreducible] family
private abbrev i (h : Bool) : (family h).schema.header.Index := ⟨0, by cases h <;> decide +kernel⟩
private abbrev leaf (h : Bool) : (family h).schema.group.Tag (i h) := ⟨0, by cases h <;> decide +kernel⟩
private abbrev fork (h : Bool) : (family h).schema.group.Tag (i h) := ⟨1, by cases h <;> decide +kernel⟩
private abbrev q (h : Bool) : Indexed.Instance ((family h).schema.heads (i h)) :=
  (Adapter.anchor, fun _ => ⟨Bool, false⟩)

theorem observed (h b : Bool) : (claim h b).claim.run = b := by
  refine Eq.trans ?_ (@visit_eq (plan h).types (family h).schema (realizes h) (i h) (q h) (leaf h) (fork h) ?_ ?_ ?_ ?_ b)
  all_goals cases h <;> cases b <;> first | lem_rfl | decide +kernel

theorem holds (h b : Bool) : (claim h b).Holds ↔ b = true := by rw [NamedClaim.Holds, observed]

attribute [local irreducible] linked
open Development HOL4.FromLem

theorem inHOL4 (V : Family.Supply) (b : Bool) :
    ((hol4 V).I.obj (linked true).signature).Entails ∅ (Family.sentence V (Development.assertion (claim true b).claim)) ↔
      b = true :=
  (native_target_iff (claim true b) ((toHOL4 V).ρ.app _) (hol4_expansive V _)).symm.trans (holds true b)

theorem inIsabelle (b : Bool) :
    (isabelle.I.obj (linked false).signature).Entails ∅ (ToIsabelle.translate (Development.assertion (claim false b).claim)) ↔
      b = true :=
  (native_target_iff (claim false b) (toIsabelle.ρ.app _) (isabelle_expansive _)).symm.trans (holds false b)

end
end Silmaril.Logic.Lem.Datatype.Indexed.Power
