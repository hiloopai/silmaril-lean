module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Cases.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Exhaustiveness and computation at the actual regular allocation -/

public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Cases.Proofs

open Lem
open scoped Lem.Shallow
open Lem.Datatype.Adapter (anchor)
open Lem.ToIsabelle.Variant.Indexed.Example.Vine (one z at_one)
attribute [local irreducible] specialized after Table.erase Table.entry
set_option maxRecDepth 30000

/- Extract the concrete first family. Every tag takes a single
(possibly product- or list-valued) field. -/

private abbrev P := specialized.prepared.groups
private def family := P.families[0]'(by decide +kernel)
private theorem h : family.schema.group.Realizes P.types := P.realizes _ (List.getElem_mem _)
attribute [local irreducible] family
private abbrev G := family.schema.group
private abbrev H := family.schema.header
private abbrev i : H.Index := ⟨0, by decide +kernel⟩
private abbrev j : H.Index := ⟨1, by decide +kernel⟩
private abbrev riseTag : G.Tag i := ⟨1, by decide +kernel⟩
private abbrev loadTag : G.Tag j := ⟨0, by decide +kernel⟩
private abbrev D := P.types
private abbrev δ : Core.TyEnv H.params := fun _ => ⟨Bool, false⟩
private abbrev V (k : H.Index) := @Core.Val _ D δ (H.self anchor k)
private abbrev leafTag : G.Tag i := ⟨0, by decide +kernel⟩
private abbrev backTag : G.Tag j := ⟨1, by decide +kernel⟩
private abbrev Args k (c : G.Tag k) := @Core.Curried.Args _ D _ δ (G.args anchor k c)
private abbrev Slot {k} (c : G.Tag k) (m : G.Slot k c) := @Core.Val _ D δ (G.args anchor k c m)

private theorem hv : V i = Input := by lem_rfl
private theorem hj : V j = Child := by lem_rfl
private theorem oneField {k} (c : G.Tag k) : (G.layout k c).arity = 1 := by
  have e : ∀ k c, (G.layout k c).arity = 1 := by decide +kernel
  exact e _ _
private abbrev arg {k} (c : G.Tag k) := Slot c (z (oneField c))
private theorem leaf_field : arg leafTag = Bool := by lem_rfl
private theorem rise_field : arg riseTag = (Bool × Child) := by lem_rfl
private theorem load_field : arg loadTag = (Bool × Bool) := by lem_rfl
private theorem back_field : arg backTag = List Input := by lem_rfl
private noncomputable def pack {k} (c : G.Tag k) {T : Type} (e : arg c = T) (x : T) : Args k c :=
  one (oneField c) (Slot c) (cast e.symm x)

private theorem make_leaf (x : Bool) :
    cast hv (h.make anchor δ i leafTag (pack leafTag leaf_field x)) = Leaf x := by lem_rfl

private theorem make_rise (x : Bool × Child) :
    cast hv (h.make anchor δ i riseTag (pack riseTag rise_field x)) = Rise x := by lem_rfl

private theorem make_load (x : Bool × Bool) :
    cast hj (h.make anchor δ j loadTag (pack loadTag load_field x)) = Load x := by lem_rfl

private theorem make_back (xs : List Input) :
    cast hj (h.make anchor δ j backTag (pack backTag back_field xs)) = Back xs := by lem_rfl

private theorem pack_all {k} (c : G.Tag k) {T : Type} (e : arg c = T) : Function.Surjective (pack c e) := by
  intro xs
  refine ⟨cast e (xs (z (oneField c))), funext fun n => ?_⟩
  have eq : n = z (oneField c) := by apply Fin.ext; have := n.isLt; have := oneField c; simp only [z]; omega
  subst n
  rw [pack, at_one, cast_cast, cast_eq]

private theorem eitherTag {X Y Z I V : Type} {R : I → Type} (e : V = X)
    (mk : ∀ a, R a → V) (surj : ∀ t, ∃ a xs, t = mk a xs)
    (c d : I) (tags : ∀ k, k = c ∨ k = d)
    {left : Y → X} {right : Z → X} {p : Y → R c} {q : Z → R d}
    (u : Function.Surjective p) (v : Function.Surjective q)
    (a : ∀ x, cast e (mk c (p x)) = left x) (b : ∀ x, cast e (mk d (q x)) = right x)
    (t : X) : (∃ x, t = left x) ∨ (∃ x, t = right x) := by
  obtain ⟨k, xs, h⟩ := surj (cast e.symm t)
  have he : t = cast e (mk k xs) := by rw [← h, cast_cast, cast_eq]
  rcases tags k with rfl | rfl
  · obtain ⟨x, rfl⟩ := u xs
    exact .inl ⟨x, he.trans (a x)⟩
  · obtain ⟨x, rfl⟩ := v xs
    exact .inr ⟨x, he.trans (b x)⟩

private theorem vine_cases (t : Input) : (∃ x, t = Leaf x) ∨ (∃ x, t = Rise x) :=
  eitherTag hv (h.make anchor δ i) (h.exhaustive anchor δ i) leafTag riseTag (by decide +kernel)
    (pack_all _ leaf_field) (pack_all _ rise_field) make_leaf make_rise t

private theorem knot_cases (t : Child) : (∃ x, t = Load x) ∨ (∃ xs, t = Back xs) :=
  eitherTag hj (h.make anchor δ j) (h.exhaustive anchor δ j) loadTag backTag (by decide +kernel)
    (pack_all _ load_field) (pack_all _ back_field) make_load make_back t

private abbrev Reader := @Core.Val _ w.types Fin.elim0 Table.read.type
private noncomputable def eval (p : Client.Probe Table.read) : Reader → @Core.Val _ w.types Fin.elim0 p.result :=
  letI := w.types; p.test.value model Fin.elim0
private theorem reader_type : Reader = (Input → Bool) := by lem_rfl
private theorem list_type : @Core.Val _ w.types Fin.elim0 (.list Table.vType) = List Input := by lem_rfl

private theorem leaf_result (f : Reader) (x : Bool) :
    eval onLeaf f x = cast reader_type f (Leaf x) := by lem_rfl
private theorem load_result (f : Reader) (b c x : Bool) :
    eval onLoad f b c x = cast reader_type f (Rise (b, Load (c, x))) := by lem_rfl
private theorem back_result (f : Reader) (b : Bool) (xs : List Input) :
    eval onBack f b (cast list_type.symm xs) = cast reader_type f (Rise (b, Back xs)) := by lem_rfl

private noncomputable def reader : Input → Bool :=
  cast reader_type (@Core.Ref.eval _ w.types _ model Fin.elim0 Table.read)
open Lem.ToIsabelle.Variant.Indexed.Example.Vine (readback backValue)
open Lem.Core Lem.Datatype.Indexed

section
variable {D : TypeModel} {H : Lem.Datatype.Header} {G : Lem.Datatype.Group H}
  (h : Lem.Datatype.Adapter.Interpretation G D)
  (i j : H.Index) (a : G.Tag i) (b : G.Tag j)
  (q : Lem.Datatype.Indexed.Instance (h.head i)) (r : Lem.Datatype.Indexed.Instance (h.head j))
  (u : (G.layout i a).arity = 1) (v : (G.layout j b).arity = 1)
  (e : Val q.2 (h.fields i q.1 a (z u)) = (Bool × Carrier D (h.head j) r))
  (f : Val r.2 (h.fields j r.1 b (z v)) = (Bool × Bool))

private theorem read_hit (x y t : Bool) :
    readback h i j a b q r u v e f (backValue h i j a q r u e b x (one v _ (cast f.symm (y, t)))) = t := by
  have hit k ns δ t xs := ((h.match_iff k ns δ t _ xs).mp rfl)
  simp [readback, backValue, hit]

private theorem read_other (l : G.Tag i) (ne : l ≠ a) (xs : Curried.Args q.2 (h.fields i q.1 l)) :
    readback h i j a b q r u v e f (h.make i q.1 q.2 l xs) = false := by
  have tag := of_decide_eq_true ((h.match_iff i q.1 q.2 l _ xs).mp rfl).1
  simp [readback, Lem.Datatype.Adapter.Interpretation.test, tag, ne]
end

private def inst (n : H.Index) : Lem.Datatype.Indexed.Instance (H.head n) := (anchor, δ)

private theorem read_leaf (x : Bool) : reader (Leaf x) = false := by
  refine Eq.trans ?_ (@read_other P.types _ _ (.regular h) i j riseTag loadTag (inst i) (inst j)
    ?_ ?_ ?_ ?_ leafTag (by decide +kernel) (one (by lem_rfl) _ (cast (by lem_rfl) x)))
  all_goals lem_rfl

private theorem read_load (x y t : Bool) : reader (Rise (x, Load (y, t))) = t := by
  refine Eq.trans ?_ (@read_hit P.types _ _ (.regular h) i j riseTag loadTag (inst i) (inst j)
    ?_ ?_ ?_ ?_ x y t)
  all_goals lem_rfl

private theorem read_back (x : Bool) (ts : List Input) : reader (Rise (x, Back ts)) = false := by
  refine Eq.trans ?_ (@ToIsabelle.Variant.Indexed.Example.Vine.read_back P.types _ _ (.regular h)
    i j riseTag loadTag (inst i) (inst j) ?_ ?_ ?_ ?_ backTag (by decide +kernel) x
    (one (by lem_rfl) _ (cast (by lem_rfl) ts)))
  all_goals lem_rfl

theorem determines : Client.Probe.Determines model probes := by
  let _ := w.types
  let r := Table.read.eval model Fin.elim0
  constructor
  · simp only [probes, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨funext fun x => (leaf_result r x).trans (read_leaf x), ?_, ?_⟩
    · exact funext fun x => funext fun y => funext fun t => (load_result r x y t).trans (read_load x y t)
    · refine funext fun x => funext fun xs => ?_
      have h := (back_result r x (cast list_type xs)).trans (read_back x (cast list_type xs))
      rw [cast_cast, cast_eq] at h
      exact h
  · intro f g eq
    have leaf := eq onLeaf (.head _)
    have load := eq onLoad (.tail _ (.head _))
    have back := eq onBack (.tail _ (.tail _ (.head _)))
    apply (Equiv.cast reader_type).injective
    funext x
    rcases vine_cases x with ⟨y, rfl⟩ | ⟨⟨y, u⟩, rfl⟩
    · exact (leaf_result f y).symm.trans ((congrFun leaf y).trans (leaf_result g y))
    rcases knot_cases u with ⟨⟨z, t⟩, rfl⟩ | ⟨xs, rfl⟩
    · exact (load_result f y z t).symm.trans
        ((congrFun (congrFun (congrFun load y) z) t).trans (load_result g y z t))
    · exact (back_result f y xs).symm.trans
        ((congrFun (congrFun back y) (cast list_type.symm xs)).trans (back_result g y xs))

theorem incomplete : ¬ Client.Probe.Determines model [onLeaf, onBack] := by
  let _ := w.types
  let r := Table.read.eval model Fin.elim0
  let other : Reader := fun _ => false
  intro ok
  have e : r = other := ok.separates _ _ fun p hp => (ok.solves p hp).trans (by
    rcases List.mem_cons.mp hp with rfl | h
    · rfl
    · cases List.mem_singleton.mp h; rfl)
  have pos : eval onLoad r false false true = true := (load_result ..).trans (read_load ..)
  rw [e] at pos
  exact Bool.false_ne_true pos

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Cases.Proofs
