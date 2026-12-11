module

public import Silmaril.Logic.Lem.Numeric.Adapter.Grouping
import Silmaril.Logic.Lem.Pattern.Linker.Keys.Results.Thms
import Silmaril.Logic.Lem.Resolution.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Proofs
open Elaboration
open Pattern.Linker.Keys (ConstructorScheme)
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Core.Ctx ps.length ls.length}
  {δ : Shape.Locals Γ} {xs : List Surface.Expr} {s : Core.Scheme} {p : Surface.Path}
  {σ : Fin s.arity → Core.Ty ps.length}

private theorem parameters {n : Nat} {c : Core.TypeCtor} {f : Shape.Binding}
    {ν : Assignment c.numArity} {τ : Fin c.arity → Core.Ty n} (args : Fin c.arity → Core.Ty n)
    (h : ConstructorScheme w ns p (.named c ν τ) f) :
    ConstructorScheme w ns p (.named c ν args) f := by
  cases h with
  | ordinary hk he ho => exact .ordinary hk he ho
  | indexed hk he hm hb hg hp ha =>
    obtain ⟨_, _, eq, rfl⟩ := ha
    cases eq
    exact .indexed hk he hm hb hg hp ⟨_, _, rfl, rfl⟩

private theorem original (u : InstanceKeys w ns ps ls δ xs s σ (some p))
    {key : Shape.Scheme s} (h : ConstructorScheme w ns p (Datatype.Adapter.resultType u.result) ⟨s, key⟩) :
    u.key = key := by
  rcases u.origin with clear | ⟨q, _, eq, _, atKey⟩
  · exact (u.key.eq_of_clear clear).trans (key.eq_of_clear clear).symm
  · cases Option.some.inj eq
    exact eq_of_heq (Shape.Binding.mk.inj (atKey.unique h)).2

theorem canonical (u : InstanceKeys w ns ps ls δ xs s σ (some p))
    {k : Key} (r : ns.Resolves (components p) k) (amb : ¬ TupleShape.clear s.body) :
    Datatype.Adapter.IndexedName w ns p k ∧
      ConstructorScheme w ns p (Datatype.Adapter.resultType u.result) ⟨s, u.key⟩ := by
  obtain ⟨q, j, eq, name, h⟩ := u.origin.resolve_left amb
  cases Option.some.inj eq
  exact ⟨name.resolves.unique r ▸ name, h⟩

private theorem nominal {n} {a : Core.Ty n} (key : TupleShape.Key a)
    {c : Core.TypeCtor} {ν : Assignment c.numArity} {τ : Fin c.arity → Core.Ty n}
    (name : c.name ≠ "#tuple") {rest} (out : key.val = List.foldr Core.Ty.arr (.named c ν τ) rest) :
    Datatype.Adapter.resultType a = .named c ν (fun i => TupleShape.lower (τ i)) := by
  rw [← key.property.2, out]
  clear out
  induction rest with
  | nil => rw [List.foldr_nil, TupleShape.lower_named name]; rfl
  | cons _ _ ih => exact ih

private theorem domains (u : InstanceKeys w ns ps ls δ xs s σ (some p)) {key : Shape.Scheme s}
    {c : Core.TypeCtor} {ν : Assignment c.numArity} {τ : Fin c.arity → Core.Ty ps.length}
    (name : c.name ≠ "#tuple") {rest : List (Core.Ty ps.length)}
    (out : u.inst.result.val = rest.foldr Core.Ty.arr (.named c ν τ))
    (known : ConstructorScheme w ns p (.named c ν τ) ⟨s, key⟩) :
    Pattern.Linker.Keys.Domains w ns p (.named c ν τ) (u.domains ++ rest) := by
  have same : u.key = key := original u (by
    rw [nominal u.inst.result name out]
    exact parameters _ known)
  refine ⟨_, known, fun i => (u.inst.args i).val, fun i => (u.inst.args i).property.1, ?_⟩
  rw [← same, List.foldr_append, ← out]
  exact u.inst.fits.1

theorem indexed_arrow (u : InstanceKeys w ns ps ls δ xs s σ (some p))
    {k : Key} (r : ns.Resolves (components p) k) (free : ls.finIdxOf? p.root.val = none)
    (amb : ¬ TupleShape.clear s.body) {c : Core.TypeCtor} (name : c.name ≠ "#tuple")
    {ν : Assignment c.numArity} {τ : Fin c.arity → Core.Ty ps.length} {rest : List (Core.Ty ps.length)}
    (out : u.inst.result.val = rest.foldr Core.Ty.arr (.named c ν τ)) :
    Shape.Grouping w ns ps ls Γ δ (.ident p) ((u.domains ++ rest).foldr Core.Ty.arr (.named c ν τ)) := by
  obtain ⟨idx, found⟩ := canonical u r amb
  rw [nominal u.inst.result name out] at found
  apply Shape.Grouping.indexedKey free idx
  simp only [Datatype.Adapter.resultType_foldr, Datatype.Adapter.resultType,
    Datatype.Adapter.argumentTypes_foldr, Datatype.Adapter.argumentTypes, List.append_nil]
  exact domains u name out (parameters τ found)

theorem indexed_domains {x : Shape.IndexedMember} {items : List (Ty x.parent.arity x.parent.numArity)}
    (name : x.parent.name ≠ "#tuple")
    (decl : x.key.val = items.foldr Ty.arr (.named x.parent Core.NumExpr.var Ty.param))
    (ν : Assignment x.parent.numArity) (τ : Fin x.parent.arity → Core.Ty ps.length)
    (known : ConstructorScheme w ns p (.named x.parent ν τ) (x.specialize ν))
    {σ : Fin x.parent.arity → Core.Ty ps.length}
    (u : InstanceKeys w ns ps ls δ xs (x.specialize ν).scheme σ (some p))
    {rest : List (Core.Ty ps.length)} (out : u.inst.result.val = rest.foldr Core.Ty.arr (.named x.parent ν τ)) :
    (∀ i, TupleShape.Valid (τ i)) ∧ u.domains ++ rest = items.map (fun a => (a.erase ν).subst τ) := by
  exact (Pattern.Linker.Keys.Domains.indexed_iff decl ν τ known _).mp
    (domains u (key := (x.specialize ν).key) name out known)

end Silmaril.Logic.Lem.Numeric.Adapter.Proofs
