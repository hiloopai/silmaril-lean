module

public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A proved source assertion at two different instances of one datatype -/

namespace Silmaril.Logic.Lem.Datatype.Indexed.Example

open Shallow
set_option maxRecDepth 30000

private def z {k : Nat} (e : k = 1) : Fin k := ⟨0, e ▸ Nat.zero_lt_one⟩

private def single {k} (e : k = 1) (a : Fin k → Type) (v : a (z e))
    (j : Fin k) : a j := by
  subst k; exact Core.consArg v (fun j => j.elim0) j

@[simp] private theorem single_at {k} (e : k = 1) (a : Fin k → Type) (v : a (z e)) :
    single e a v (z e) = v := by subst k; rfl

section
variable {D : Core.TypeModel} {S : Indexed.Schema}
    (R : S.labels.Realizes D) (m : S.header.Index)
    (a b : S.group.Tag m) (q r : Indexed.Instance (S.heads m))
    (u : (S.group.layout m a).arity = 1) (v : (S.group.layout m b).arity = 1)
    (e₀ : Core.Val q.2 (S.labels.args m q.1 a (z u)) = Bool)
    (e₁ : Core.Val r.2 (S.labels.args m r.1 b (z v)) = Core.Val q.2 (Indexed.Labels.self (S.heads m) q.1))

-- The two payload types need only agree with Bool and the inner carrier.
-- The constructor laws then work for any Boolean input.
include R u v e₀ e₁
private def chain (x : Bool) : Bool :=
  let l := R.make m q a (single u _ (cast e₀.symm x))
  let t := R.make m r b (single v _ (cast e₁.symm l))
  let child := cast e₁ (R.select m r b t (z v))
  let guard := if R.test m r b t then (if R.test m q a child then true else false) else false
  if guard then cast e₀ (R.select m q a child (z u)) else false

private theorem chain_eq (x : Bool) : chain R m a b q r u v e₀ e₁ x = x := by
  simp [chain]
end

@[expose] public section

def src := lem_files% ["steps.lem" =>
  "type steps 'a = Stop of 'a | Shift of steps bool
  val tree : steps (list bool)
  let tree = Shift (Stop true)
  assert child : match tree with | Shift (Stop b) -> b | _ -> false end"]

abbrev target (hol : Bool) : Surface.Target := if hol then .hol else .isabelle

theorem accepted (hol : Bool) : (Standard.linkFiles (target hol) src.val).toOption.isSome := by
  cases hol <;> lem_rfl

def d (hol : Bool) := src.standard (target hol) (accepted hol)
def child (hol : Bool) :=
  namedClaim (d hol).development ["Steps", "child"] (by cases hol <;> decide +kernel)
private abbrev p (hol : Bool) := (d hol).prepared.groups
private theorem one (hol : Bool) : (p hol).indexed.length = 1 := by cases hol <;> lem_rfl
private def g (hol : Bool) := (p hol).indexed[0]'(by rw [one]; decide)
private theorem law (hol : Bool) : (g hol).schema.labels.Realizes (p hol).types :=
  (p hol).realizesIndexed (g hol) (List.getElem_mem _)

attribute [irreducible] g
private abbrev i (hol : Bool) : (g hol).schema.header.Index := ⟨0, by cases hol <;> decide +kernel⟩
private abbrev stop (hol : Bool) : (g hol).schema.group.Tag (i hol) :=
  ⟨0, by cases hol <;> decide +kernel⟩
private abbrev shift (hol : Bool) : (g hol).schema.group.Tag (i hol) :=
  ⟨1, by cases hol <;> decide +kernel⟩
private abbrev inner (hol : Bool) : Indexed.Instance ((g hol).schema.heads (i hol)) :=
  (Adapter.anchor, fun _ => ⟨Bool, false⟩)
private abbrev outer (hol : Bool) : Indexed.Instance ((g hol).schema.heads (i hol)) :=
  (Adapter.anchor, fun _ => ⟨List Bool, []⟩)

/-- Use conversion only to expose the two operations of the generated model.
Constructor inversion handles the transport across carrier tables. -/
theorem holds (hol : Bool) : (child hol).Holds := by
  refine Eq.trans ?_ (@chain_eq (p hol).types (g hol).schema (law hol)
    (i hol) (stop hol) (shift hol) (inner hol) (outer hol) ?_ ?_ ?_ ?_ true)
  all_goals cases hol <;> lem_rfl

/-- Both profiles link the exact source and entail the named assertion
in the institution with the designated runtime. -/
theorem linked (hol : Bool) :
    Standard.linkSources (target hol) _ = .ok (d hol) ∧
    (Development.plain.room (d hol).signature).Entails ∅ (Development.assertion (child hol).claim) :=
  ⟨src.standard_ok (accepted hol), (Development.native_iff (child hol)).2.mp (holds hol)⟩

end
end Silmaril.Logic.Lem.Datatype.Indexed.Example
