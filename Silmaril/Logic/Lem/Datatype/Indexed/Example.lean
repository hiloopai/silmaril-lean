module

public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Parsed assertions over changing parameters and a nested nominal wrapper -/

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

namespace Nested

-- The indexed branch and its regular payload come from distinct declarations.
-- Use constructor inversion in each model to compute the nested observation.
section
variable {D : Core.TypeModel} {S : Indexed.Schema} {T : Adapter.Schema}
  (R : S.labels.Realizes D) (W : T.group.Realizes D)
  (i : S.header.Index) (c : S.group.Tag i) (q : Indexed.Instance (S.heads i))
  (j : T.header.Index) (p a : T.group.Tag j) (ν : Sizes T.header.lengths) (δ : Core.TyEnv T.header.params)
  (u : (S.group.layout i c).arity = 1) (v : (T.group.layout j p).arity = 1)
  (empty : (T.group.layout j a).arity = 0)
  (e : Core.Val q.2 (S.labels.args i q.1 c (z u)) = Core.Val δ (T.header.self ν j))
  (f : Core.Val δ (T.group.args ν j p (z v)) = Core.Val q.2 (Indexed.Labels.self (S.heads i) q.1))

include R W u v empty e f
private def branch : Bool :=
  let wrap x := R.make i q c (single u _ (cast e.symm x))
  let leaf := wrap (W.make ν δ j a (fun k => (Fin.cast empty k).elim0))
  let top := wrap (W.make ν δ j p (single v _ (cast f.symm leaf)))
  let opt := cast e (R.select i q c top (z u))
  let guard := if R.test i q c top then (if W.test ν δ j p opt then true else false) else false
  if guard then true else false

private theorem branch_true : branch R W i c q j p a ν δ u v empty e f = true := by
  simp [branch]
end

@[expose] public section

def src := lem_files% ["trees.lem" =>
  "type opt 'a = Absent | Present of 'a
   type tree = Branch of opt tree
   let leaf = Branch Absent
   let parent = Branch (Present leaf)
   assert child : match parent with | Branch (Present _) -> true | _ -> false end"]

theorem accepted (hol : Bool) : (Standard.linkFiles (target hol) src.val).toOption.isSome := by
  cases hol <;> lem_rfl

def d (hol : Bool) := src.standard (target hol) (accepted hol)
def child (hol : Bool) :=
  namedClaim (d hol).development ["Trees", "child"] (by cases hol <;> lem_rfl)

private abbrev plan (h : Bool) := (d h).prepared.groups
private def outer (h : Bool) := (plan h).indexed[0]'(by cases h <;> decide +kernel)
private def inner (h : Bool) := (plan h).families[0]'(by cases h <;> decide +kernel)
private theorem r (h : Bool) : (outer h).schema.labels.Realizes (plan h).types :=
  (plan h).realizesIndexed (outer h) (List.getElem_mem _)
private theorem w (h : Bool) : (inner h).schema.group.Realizes (plan h).types :=
  (plan h).realizes (inner h) (List.getElem_mem _)

attribute [irreducible] outer inner
private abbrev i (h : Bool) : (outer h).schema.header.Index := ⟨0, by cases h <;> decide +kernel⟩
private abbrev j (h : Bool) : (inner h).schema.header.Index := ⟨0, by cases h <;> decide +kernel⟩
private abbrev c (h : Bool) : (outer h).schema.group.Tag (i h) := ⟨0, by cases h <;> decide +kernel⟩
private abbrev p (h : Bool) : (inner h).schema.group.Tag (j h) := ⟨1, by cases h <;> decide +kernel⟩
private abbrev a (h : Bool) : (inner h).schema.group.Tag (j h) := ⟨0, by cases h <;> decide +kernel⟩
private abbrev q (h : Bool) : Indexed.Instance ((outer h).schema.heads (i h)) :=
  (Adapter.anchor, fun _ => ⟨Bool, false⟩)
private abbrev δ (h : Bool) : Core.TyEnv (inner h).schema.header.params :=
  fun _ => (plan h).types.interpret ((outer h).schema.heads (i h)) Adapter.anchor (q h).2

theorem holds (h : Bool) : (child h).Holds := by
  refine Eq.trans ?_ (@branch_true (plan h).types (outer h).schema (inner h).schema (r h) (w h)
    (i h) (c h) (q h) (j h) (p h) (a h) Adapter.anchor (δ h) ?_ ?_ ?_ ?_ ?_)
  all_goals cases h <;> lem_rfl

theorem linked (h : Bool) : Standard.linkSources (target h) _ = .ok (d h) :=
  src.standard_ok (accepted h)

attribute [local irreducible] d
open Development HOL4.FromLem

theorem inHOL4 (V : Family.Supply) :
    ((hol4 V).I.obj (d true).signature).Entails ∅ (Family.sentence V (assertion (child true).claim)) :=
  (native_target_iff (child true) ((toHOL4 V).ρ.app _) (hol4_expansive V _)).mp (holds true)

theorem inIsabelle :
    (isabelle.I.obj (d false).signature).Entails ∅ (ToIsabelle.translate (assertion (child false).claim)) :=
  (native_target_iff (child false) (toIsabelle.ρ.app _) (isabelle_expansive _)).mp (holds false)

end
end Nested
end Silmaril.Logic.Lem.Datatype.Indexed.Example
