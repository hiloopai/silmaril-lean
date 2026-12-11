module

public import Silmaril.Logic.Lem.Reconstruction.Language.DatatypesMeaning
import Silmaril.Logic.Lem.TupleShape.Thms

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Datatypes.Proofs
open Core Elaboration
open Datatype.Source (profile)

variable {g : Store} {s : Scope} {ds : List Surface.TypeDef} {n : Nat}

theorem visible {k e} (h : (k, e) ∈ (environment s ds).visible) :
    (k, e) ∈ Datatype.Source.Env.initial.visible ∨ s.visible.typeBindingAt k = some e ∨
      ∃ c, s.visible.typeAt k = some c ∧ (ledger s ds).visible.lookup (c.modulePath ++ [c.name]) = some e := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨p, _, t⟩ := List.mem_filterMap.mp h
    obtain ⟨v, seen, eq⟩ := Option.map_eq_some_iff.mp t
    cases eq
    unfold Datatype.Adapter.typeEntry at seen
    split at seen
    · exact .inr (.inl (by grind))
    · obtain ⟨c, hc, hk⟩ := Option.bind_eq_some_iff.mp seen
      exact .inr (.inr ⟨c, hc, hk⟩)
  · exact .inl h

variable (a : Group g s ds) (X : Instance ds n)

theorem signatures {k q} : (k, q) ∈ a.signatures ↔
    ∃ (d : {d // d ∈ ds}) (i : Fin (ctors d).length), k = s.key ((ctors d).get i).1.val ∧ q = (a.ctor d i).signature := by
  simp only [Group.signatures, List.mem_flatMap, List.mem_ofFn, List.mem_attach, true_and, Prod.mk.injEq, eq_comm]

include a in
theorem self_eq :
    X.specialize ((profile X.d.val.params).nominal s.path X.d.val.name.val).body = X.parent s.path := by
  have valid : (head s.path X.d).name ≠ "#tuple" := (a.valid X.d.val X.d.property).1
  unfold Instance.specialize Datatype.Source.Profile.nominal Instance.parent
  erw [TupleShape.Symbolic.lower_named valid]
  simp [Ty.specialize,
    TupleShape.Symbolic.lower, Numeric.Ty.erase, NumExpr.eval, Ty.subst, mappedArgs_eq]

private theorem arrows_eq {k} (args : Fin k → (profile X.d.val.params).Ty) (r : (profile X.d.val.params).Ty) :
    X.specialize ((List.ofFn args).foldr Numeric.Ty.arr r) =
      Ty.arrows (fun j => X.specialize (args j)) (X.specialize r) := by
  induction k with
  | zero => simp [Ty.arrows]
  | succ _ ih =>
    rw [List.ofFn_succ, List.foldr_cons]
    exact congrArg (Ty.arr _) (ih _)

theorem constructor_type (i : X.Tag) :
    (((a.ctor X.d i).binding.body.erase X.sizes).subst X.types) = Ty.arrows (X.args a i) (X.parent s.path) := by
  unfold Member.binding Datatype.Adapter.Member.freeze Datatype.Adapter.Member.arrow
  exact (arrows_eq X _ _).trans (congrArg _ (self_eq a X))

theorem selector_type (i : X.Field) :
    (((a.field X.d i).binding.body.erase X.sizes).subst X.types) = .arr (X.parent s.path) (X.field a i) := by
  unfold Member.binding Datatype.Adapter.Member.freeze Datatype.Adapter.Member.arrow
  exact congrArg (fun t => Ty.arr t _) (self_eq a X)

private theorem fold {k} (ts : Ctx n k) (r : Ty n) : Ty.arrows ts r = (List.ofFn ts).foldr Ty.arr r := by
  induction k with
  | zero => simp [Ty.arrows]
  | succ _ ih => rw [List.ofFn_succ, List.foldr_cons]; exact congrArg (Ty.arr _) (ih _)

theorem pattern {ns : Namespace} {p : Surface.Path} {values : List (Key × Scheme)} (i : X.Tag)
    (vis : ns.constructorAt (components p) = some (X.key s.path i))
    (seen : values.lookup (X.key s.path i) = some ⟨_, (a.ctor X.d i).binding.body.erase X.sizes⟩ ∨
      values.lookup (X.key s.path i) = none ∧ ∃ m, ns.ContainsModule (components p).dropLast m ∧
        m.symbols.indexedConstructors.lookup (X.key s.path i) = some (a.ctor X.d i).binding) :
    Patterns.Constructor ns values p (X.key s.path i) (List.ofFn (X.args a i)) (X.parent s.path) := by
  refine ⟨vis, ⟨_, _, _, rfl⟩, ⟨_, (a.ctor X.d i).binding.body.erase X.sizes⟩, ?_, X.types,
    (constructor_type a X i).trans (fold _ _)⟩
  rcases seen with h | ⟨h, m, hm, hb⟩
  · exact .inl h
  · exact .inr ⟨h, m, _, _, hm, hb, ⟨X.sizes, X.types, rfl, rfl⟩, rfl⟩

variable {D : TypeModel} (I : Inputs D) (V : Valuation D a.publish)

theorem no_loop (δ : TyEnv n) (has : (ctors X.d).length > 0)
    (blocked : ∀ i : X.Tag, ∃ j, X.args a i j = X.parent s.path) : ¬ a.Means I V := by
  intro h
  have empty (z : Value D δ) : z.1 = X.parent s.path → False := by
    induction z using (h.induction δ).induction with
    | h z ih =>
      rcases z with ⟨b, x⟩
      rintro rfl
      obtain ⟨c, rfl⟩ := (h.variants δ X has).2 x
      obtain ⟨j, eq⟩ := blocked c.1
      exact ih _ (.argument X c j (.self _)) eq
  exact empty ⟨_, ((X.parent s.path).denote δ).point⟩ rfl

end Silmaril.Logic.Lem.Reconstruction.Language.Datatypes.Proofs
