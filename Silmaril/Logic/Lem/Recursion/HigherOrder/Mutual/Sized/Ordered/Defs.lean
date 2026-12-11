module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Meaning
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Body
public import Silmaril.Logic.Lem.Pattern.Linker.Defs

/-! # A signed curried matrix with one lexical layout for all widths -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered
open Core
open Elaboration (World Namespace Scope)
open Numeric.Class (Qualified Note Need)
open Pattern.Linker (Telescope Imports Profile)

variable {k : Nat} {qualified : Bool} (h : Header k qualified) (w : World) (notes : List Note) (s : Scope)

/-- The mixed judgment without the dispatch test for a length predicate. -/
def Specifies (q : Numeric.Class.Qualified) (ns : Namespace) (get : Numeric.Class.Qualified.Lookup)
    (ty : Surface.Scheme) : Prop :=
  Numeric.Source.SpecifiesIn ns (Classes.Source.withoutClasses ty) q.plain ∧
  Numeric.Class.Qualified.Constraints get q.plain (Classes.Source.predicates ty) q.needs ∧
  (q.needs.map Need.key).Nodup

theorem Specifies.admits_iff {q : Numeric.Class.Qualified} {ns get ty} (src : Specifies q ns get ty)
    (ν : Numeric.Assignment q.plain.params.sizes.length) :
    Numeric.Satisfies q.lower.scheme.ranges ν ↔ ∀ r ∈ (ty.quant.getD ⟨[], [], []⟩).ranges,
      Numeric.Source.rangeHolds (Numeric.Source.Meaning.named q.plain.params.sizes ν) r := by
  have law := Numeric.Source.Meaning.admits_iff src.1 ν
  cases ty with | mk quant _ => cases quant <;> exact law

def Signed (i : Fin k) : Prop :=
  ∃ ns ty site, s.familySpecs.lookup (h.name i) = some (ns, ty) ∧
    Specifies (h.spec i) ns (Numeric.Class.Qualified.lookup (w := w) ns notes site) ty ∧
    s.pendingFamilies.lookup (h.name i) = some (h.spec i).lower ∧
    (Numeric.Class.specifications notes).lookup (s.key (h.name i)) = some (h.spec i)

theorem signed {h : Header k} {i src} (a : Row h w notes s i src) : Signed h w notes s i := by
  obtain ⟨ns,ty,site,look,⟨sig,ds,_,nd⟩,pending,log⟩ := a.specifies
  exact ⟨ns,ty,site,look,⟨sig,ds,nd⟩,pending,log⟩

def plainSig (v : h.Index) : Signature h.params.types.length k :=
  ⟨fun i => (h.dom i).erase v.val, fun i => (h.cod i).erase v.val⟩

/-- Split each symbolic member arrow at its written arity before erasure. -/
structure Layout (bs : List Source.Binding) where
  order : Clauses.Order bs (List.ofFn h.name)
  count : Fin k → Nat
  rest : (i : Fin k) → Fin (count i) → h.params.Ty
  result : Fin k → h.params.Ty
  split : ∀ i, h.cod i = (List.ofFn (rest i)).foldr Numeric.Ty.arr (result i)
  arity : ∀ i j, Source.name (bs.get j) = h.name i → (order.head j).rest.length = count i

namespace Layout
variable {h} {bs : List Source.Binding} (a : Layout h bs) (i : Fin k)

theorem erase_rest {n k d : Nat} (ts : Fin d → Numeric.Ty n k)
    (r : Numeric.Ty n k) (ν : Numeric.Assignment k) :
    ((List.ofFn ts).foldr Numeric.Ty.arr r).erase ν = Core.Ty.arrows (fun j => (ts j).erase ν) (r.erase ν) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [List.ofFn_succ, List.foldr_cons, Numeric.Ty.erase, ih]; rfl

def args (v : h.Index) : Arguments (plainSig h v) :=
  ⟨a.count, fun i j => (a.rest i j).erase v.val, fun i => (a.result i).erase v.val,
    fun j => (congrArg (Numeric.Ty.erase v.val) (a.split j)).trans (erase_rest _ _ _)⟩

abbrev rows := a.order.rows (i.cast List.length_ofFn.symm)
abbrev raw (j : Fin (a.rows i).length) := bs.get (a.order.index (i.cast List.length_ofFn.symm) j)
abbrev owner (j : Fin bs.length) : Fin k := (a.order.owner j).cast List.length_ofFn
abbrev offset (j : Fin bs.length) : Fin (a.rows (a.owner j)).length := a.order.offset j

theorem original (j) : a.raw (a.owner j) (a.offset j) = bs.get j :=
  congrArg bs.get (a.order.index_offset j)

theorem annotation (j) : ((a.rows i).get j).2 = Elaboration.annotate (a.raw i j).annotation (a.raw i j).body :=
  congrArg Prod.snd (a.order.at_index _ j)

end Layout

variable {h} {bs : List Source.Binding} (a : Layout h bs) (i : Fin k)

/-- Binders occur in pattern-scope order, before the recursive values
and the entire dictionary prefix. The original RHS has one symbolic
lowering, including its reference choices at *all* admitted widths. -/
structure RHS (j : Fin (a.rows i).length) where
  binders : Numeric.Source.Locals (h.plain i)
  annotation : ∀ t ∈ (a.raw i j).annotation, Numeric.Source.Ascribed s.visible h.params t (a.result i)
  checked : Numeric.Source.CheckedIn (Numeric.Class.Qualified.resolution w notes s.visible (h.spec i).needs)
    (binders ++ h.initial i) (a.raw i j).body.val (a.result i)

def specialize {u : Numeric.Source.Signature} (ν : Numeric.Assignment u.params.sizes.length)
    (ls : Numeric.Source.Locals u) : Pattern.Locals u.params.types.length :=
  ls.map fun (x, t) => (x, t.erase ν)

theorem telescope {u : Numeric.Source.Signature} (ν : Numeric.Assignment u.params.sizes.length)
    (ls : Numeric.Source.Locals u) :
    (⟨_, (specialize ν ls).ctx⟩ : Telescope u.params.types.length) = ⟨_, Numeric.Source.ctx ls ν⟩ := by
  induction ls with
  | nil => rfl
  | cons t _ ih => exact congrArg (Telescope.push · (t.2.erase ν)) ih

/-- Use the preceding resolver, specializing complete numeric annotations
before matching. Constructor and other pattern views remain profile-specific. -/
def resolver (P : Profile) (view : P.Evidence w.frame) (lib : Imports w.frame) (v : h.Index) :
    @Pattern.Resolver w.types (P.observations view) _ w.runtime h.params.types.length :=
  letI := w.types
  letI : @Pattern.Observations w.types := P.observations view
  let R := P.resolver view lib s.visible h.params.types
  { R with annotation? := fun ty =>
      match Numeric.Source.lowerTypeIn s.visible h.params (ty.span.stop.offset + 1) ty with
      | .ok x => some (x.val.erase v.val)
      | .error _ => @Pattern.Resolver.annotation? _ (P.observations view) _ _ _ R ty }

variable (P : Profile)
structure Matrix (bs : List Source.Binding) where
  signed : ∀ i, Signed h w notes s i
  layout : Layout h bs
  lib : Imports w.frame
  view : P.Evidence w.frame
  lists : @Model.reduct w.types _ _ w.lists w.runtime = @Lists.model w.types
  rhs : ∀ i j, RHS w notes s layout i j
  arms : ∀ (v : h.Index) i, Pattern.Source.Arms (ps := h.params.types) (resolver w s P view lib v)
    (specialize v.val (h.initial i)) (Pattern.Expression.packed (Clauses.inputs (layout.args v) i)) (layout.rows i)
  scope : letI := w.types
    letI : @Pattern.Observations w.types := P.observations view
    ∀ v i j, ((arms v i).pat j).scope (specialize v.val (h.initial i)) =
    specialize v.val ((rhs i j).binders ++ h.initial i)
  /-- Exhaust the domain, or explicitly supply the containing policy's
  permission for a point on missed parameter patterns. -/
  covers : (∀ v i, (arms v i).Exhaustive) ∨
    ∃ r base, w.rules = some r ∧ (Pattern.Partial.Parameter.rules P base).Included r

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered
