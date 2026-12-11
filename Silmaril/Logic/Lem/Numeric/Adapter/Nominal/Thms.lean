module

public import Silmaril.Logic.Lem.Numeric.Adapter.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Thms
import Silmaril.Proofs.Logic.Lem.Numeric.Grouped

/-! # Numeric specialization of linked Lem type definitions and constructors -/

public section
namespace Silmaril.Logic.Lem.Numeric.Adapter
open Elaboration (Scope World Namespace Extension components)

section
open Elaboration
open Pattern.Linker.Keys (ConstructorScheme)
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Core.Ctx ps.length ls.length}
  {δ : Shape.Locals Γ} {xs : List Surface.Expr} {s : Core.Scheme} {p : Surface.Path}
  {σ : Fin s.arity → Core.Ty ps.length}

/-- For an ambiguous scheme the source key comes from the same
canonical constructor as the expression, even through an alias. -/
theorem InstanceKeys.canonical (u : InstanceKeys w ns ps ls δ xs s σ (some p))
    {k : Key} (r : ns.Resolves (components p) k) (amb : ¬ TupleShape.clear s.body) :
    Datatype.Adapter.IndexedName w ns p k ∧
      ConstructorScheme w ns p (Datatype.Adapter.resultType u.result) ⟨s, u.key⟩ :=
  Proofs.canonical u r amb

/-- Even with no result guide, an ambiguous constructor scheme
specializes to an arrow satisfying the common first-class expression
rule. The supplied operand keys and the residual key suffice. -/
theorem InstanceKeys.indexed_arrow (u : InstanceKeys w ns ps ls δ xs s σ (some p))
    {k : Key} (r : ns.Resolves (components p) k) (free : ls.finIdxOf? p.root.val = none)
    (amb : ¬ TupleShape.clear s.body) {c : Core.TypeCtor} (name : c.name ≠ "#tuple")
    {ν : Assignment c.numArity} {τ : Fin c.arity → Core.Ty ps.length} {rest : List (Core.Ty ps.length)}
    (out : u.inst.result.val = rest.foldr Core.Ty.arr (.named c ν τ)) :
    Shape.Grouping w ns ps ls Γ δ (.ident p) ((u.domains ++ rest).foldr Core.Ty.arr (.named c ν τ)) :=
  Proofs.indexed_arrow u r free amb name out

/-- Constructor expressions and patterns agree on every grouped
payload. The equation includes the domains still to be supplied at
a partial application and uses the original order of both slot kinds. -/
theorem InstanceKeys.indexed_domains {x : Shape.IndexedMember} {items : List (Ty x.parent.arity x.parent.numArity)}
    (name : x.parent.name ≠ "#tuple")
    (decl : x.key.val = items.foldr Ty.arr (.named x.parent Core.NumExpr.var Ty.param))
    (ν : Assignment x.parent.numArity) (τ : Fin x.parent.arity → Core.Ty ps.length)
    (known : ConstructorScheme w ns p (.named x.parent ν τ) (x.specialize ν))
    {σ : Fin x.parent.arity → Core.Ty ps.length}
    (u : InstanceKeys w ns ps ls δ xs (x.specialize ν).scheme σ (some p))
    {rest : List (Core.Ty ps.length)} (out : u.inst.result.val = rest.foldr Core.Ty.arr (.named x.parent ν τ)) :
    (∀ i, TupleShape.Valid (τ i)) ∧ u.domains ++ rest = items.map (fun a => (a.erase ν).subst τ) :=
  Proofs.indexed_domains name decl ν τ known u out

end

/-- Adding the numeric component preserves the datatype declaration rule
for each group already governed by the shared policy. -/
theorem governed_with_numeric {P : Datatype.Adapter.Prepared} {r : Elaboration.Rules}
    {ds : List Surface.TypeDef} (owns : Datatype.Adapter.Governed P r ds)
    (T : Core.TypeModel) :
    Datatype.Adapter.Governed P (r.union (rules r.target T) rfl) ds := by
  refine owns.union (q := rules r.target T) ?_ rfl
  intro w s span p v evidence
  cases evidence.resolve_right (fun ⟨_, bad⟩ => bad) with | spec h => cases h

/-- The actual published entry is well formed at mixed symbolic arguments.
Its result specializes to the original body under every assignment,
including when the entry is a transparent alias. -/
theorem instantiates {P : Datatype.Adapter.Prepared} {s : Scope} {ds : List Surface.TypeDef}
    (a : Datatype.Adapter.Allocation P s ds) {d : Surface.TypeDef} (mem : d ∈ ds)
    {e : Datatype.Source.Entry} (binding : a.batch.scope.visible.lookup (s.key d.name.val) = some e)
    {ps : Source.Params} {ts : List Surface.Ty} {args : List (Datatype.Source.Arg ps.profile)}
    (children : Source.TypeArgs (s.install (Datatype.Adapter.publication a.batch) (.types ds)).visible ps ts args)
    (ok : Datatype.Source.Arg.Fits args e.params) :
    Source.TypeIn (s.install (Datatype.Adapter.publication a.batch) (.types ds)).visible ps
      (.app ⟨d.name, []⟩ ts) (Datatype.Source.Arg.expand e args ok) := by
  obtain ⟨_, _, same, lookup, _⟩ := a.binding d mem
  cases Option.some.inj (same.symm.trans binding)
  exact .binding lookup children ok (Datatype.Source.Arg.expand_erase e args ok)

/-- A typed import of a sized constructor denotes the curried tagged
injection on the original carriers, with the exact sizes and ordinary
type arguments of the client. Aliases may spell the canonical key differently. -/
theorem Imported.eval_constructor {w v : World} {ns : Namespace} {path : Surface.Path}
    {sizes : List Nat} {args : List (Core.Ty 0)} {a : Core.Ty 0} (u : Imported v ns path sizes args a)
    (e : Extension w v) {H : Datatype.Header} {G : Datatype.Group H} {law : G.Realizes w.types}
    {i : H.Index} {tag : G.Tag i} {name : String}
    (ctor : Datatype.Adapter.ExposesFamily w.frame law i tag name)
    (key : ns.Resolves (components path) (H.modulePath ++ [name])) :
    letI := w.types
    ∃ (hs : H.lengths = sizes.length) (ht : H.params = args.length),
      let ν := fun j => sizes.get (Fin.cast hs j)
      let τ := fun j => args.get (Fin.cast ht j)
      let δ := fun j => (τ j).denote Fin.elim0
      a = (G.ctorTy ν i tag).subst τ ∧
        HEq (u.term.value (v.runtimeAt e.types_eq) Fin.elim0)
          (Core.Curried.curry δ _ _ (law.make ν δ i tag)) := by
  obtain ⟨_, found, injects⟩ := Datatype.Adapter.ExposesFamily.after e ctor
  obtain ⟨hs, ht, ok, ty, value⟩ := u.atKey e.types_eq key found
  exact ⟨hs, ht, (by rw [← G.erase_ctorScheme]; exact ty), value.trans (injects _ ok _)⟩

end Silmaril.Logic.Lem.Numeric.Adapter
