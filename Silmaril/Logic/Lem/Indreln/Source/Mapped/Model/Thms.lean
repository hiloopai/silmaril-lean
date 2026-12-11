module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Model.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Mapped.Model

/-! # Least predicates and their preservation in later source scopes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Group

open Core
open Elaboration (World Scope Entry Primitives)
variable {E : Environment} {w : World} {s : Scope} {rs : List Surface.Relation}
  {rules : List Surface.Rule} (g : Group E w s rs rules)
  (Q : Adapter.Full w.types) (i : Fin rs.length)

theorem accepts_iff (xs : Args w.types g.sig Fin.elim0 i) :
    g.accepts Q i xs = true ↔ xs ∈ g.denotes i :=
  Proofs.accepts_iff g Q i xs

theorem predicates_eq : g.predicates Q _ (.rel i) Fin.elim0 = characteristic g.denotes i :=
  Proofs.predicates_eq g Q i

open Generation
open Adapter (HasW bundle bundleTy)
variable (C : g.Codecs) (hc : (rs.get i).check.isSome)

theorem make_eq (k : Slot g.block) (hw : HasW rs (clause g.block k).head.rel)
    (ρ : @Env 0 _ w.types Fin.elim0 (clause g.block k).locals.types)
    (sub : ∀ j, Witness w.types Fin.elim0 g.block (child (clause g.block k) j).rel) :
    letI := w.types
    let result := witnessType (s := s) (clause g.block k).head.rel
    Curried.uncurry Fin.elim0 (g.childTypes k) result
      (Curried.uncurry Fin.elim0 (clause g.block k).locals.types _ (g.make C k hw) ρ)
      (fun j => C.wit _ ((g.deps.2 k j).1 hw) (sub j)) = C.wit _ hw (.node k ρ sub) :=
  Proofs.make_eq g C k hw ρ sub

theorem checker_iff (v : Witness w.types Fin.elim0 g.block i) (xs : Args w.types g.sig Fin.elim0 i) :
    letI := w.types
    (C.results.maybeAt Fin.elim0 _).symm (g.checker Q i C hc (C.wit i (g.deps.1 i hc) v)) =
        some (bundle C.results Fin.elim0 (g.sig i).types xs) ↔
      ∃ a, Generation.Mapped.forget g.demands a = v ∧
        Generation.Mapped.verify w.runtime g.demands (Q.eqArgs g.sig w.types Fin.elim0) a = some xs :=
  Proofs.checker_iff g Q i C hc v xs

theorem checker_exact (xs : Args w.types g.sig Fin.elim0 i) :
    letI := w.types
    (∃ v, (C.results.maybeAt Fin.elim0 _).symm (g.checker Q i C hc v) =
        some (bundle C.results Fin.elim0 (g.sig i).types xs)) ↔ xs ∈ g.denotes i :=
  Proofs.checker_exact g Q i C hc xs

variable (ha : g.Advertised)

theorem lookup_exact (ha : g.Advertised) (c : Entry g.fragment) :
    g.lookup (s.key (g.spelling c)) = some c :=
  Proofs.lookup_exact g ha c

theorem new_key (ha : g.Advertised) (k c) (h : g.lookup k = some c) : w.lookup k = none :=
  Proofs.fresh g ha k c h

theorem key_eq {k c} (h : g.lookup k = some c) : s.key (g.spelling c) = k :=
  Proofs.symbol_key g h

theorem spelling_injective (ha : g.Advertised) : Function.Injective g.spelling := by
  intro x y eq
  have h := g.lookup_exact ha x
  rw [eq, g.lookup_exact ha y] at h; exact Option.some.inj h.symm

def symbolEq : g.fragment.SymbolEq :=
  .ofDecidable fun ty x y =>
    if h : g.spelling ⟨ty, x⟩ = g.spelling ⟨ty, y⟩ then
      isTrue (eq_of_heq (Sigma.mk.inj (g.spelling_injective ha h)).2)
    else isFalse fun e => h (by rw [e])

theorem symbolEq_iff (ty : Scheme) (x y : g.fragment.Const ty) :
    (g.symbolEq ha ty x y).isSome ↔ x = y :=
  Fragment.SymbolEq.ofDecidable_iff _ ty x y

def table : List (Elaboration.Key × Entry g.fragment) := g.symbols.map (fun c => (s.key (g.spelling c), c))

theorem table_lookup (k : Elaboration.Key) : g.table.lookup k = g.lookup k :=
  Proofs.cached _ _ k

/-- The semantics at the designated carriers follows from
`predicates_eq`, `make_eq` and `checker_iff`. -/
def package : Primitives w where
  frag := g.fragment
  symbolEq := g.symbolEq ha
  names := let tbl := g.table; fun k => tbl.lookup k
  fresh k c h := g.new_key ha k c ((g.table_lookup k).symm.trans h)
  unique k l _ h e := (g.key_eq ((g.table_lookup k).symm.trans h)).symm.trans
    (g.key_eq ((g.table_lookup l).symm.trans e))
  reference := g.model Q C
  implementation := g.model Q C
  correct := rfl
  abstractModel := fun [_] ty _ δ => (ty.body.denote δ).point

theorem installed (c : Entry g.fragment) :
    (w.install (g.package Q C ha)).lookup (s.key (g.spelling c)) = some (c.map Hom.right) := by
  simp only [World.install, World.batch, package, table_lookup, lookup_exact g ha]

theorem preserved {v : World} (ext : Elaboration.Extension (w.install (g.package Q C ha)) v) :
    @Model.reduct w.types _ _ (Hom.right.comp ext.hom) (v.runtimeAt ext.types_eq) = g.model Q C :=
  (g.package Q C ha).agreement ext

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Group
