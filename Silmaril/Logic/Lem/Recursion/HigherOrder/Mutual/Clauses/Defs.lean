module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Thms
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Arguments
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Batch
public import Silmaril.Logic.Lem.Pattern.Source.Parameters

/-! # Curried recursive clauses in one simultaneous lexical scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses
open Core Reconstruction.Expression
open Elaboration (World Scope)
open Pattern.Expression (packed pack)
open Source (Binding)

variable {n k : Nat} {S : Signature n k} (a : Arguments S) (i : Fin k)

def inputs : Ctx n (a.count i + 1) := Fin.cons (S.dom i) (a.rest i)

theorem arrow : Ty.arrows (inputs a i) (a.result i) = ctx S i :=
  congrArg (Ty.arr (S.dom i)) (a.split i).symm

/-- A group is indexed by distinct names, but its rows by occurrences. -/
def positions (bs : List Binding) (x : String) : List (Fin bs.length) :=
  (List.finRange bs.length).filter fun j => Source.name (bs.get j) == x

theorem positions_ordered (bs : List Binding) (x : String) : (positions bs x).Pairwise (· < ·) :=
  List.Pairwise.filter _ (List.pairwise_lt_finRange _)

structure Head (b : Binding) where
  name : Surface.Name
  first : Surface.Pattern
  rest : List Surface.Pattern
  original : b.head = .function name (first :: rest)

def head? (b : Binding) : Option (Head b) :=
  match eq : b.head with
  | .function x (p :: qs) => some ⟨x, p, qs, eq⟩
  | _ => none

structure Header (w : World) (s : Scope) (bs : List Binding) (ps xs : List String)
    (S : Signature ps.length xs.length) (e : Exports ps S) where
  nonempty : bs ≠ []
  params : ps.Nodup
  names : (bs.map Source.name).eraseDups = xs
  spec : ∀ i, Spine.Specification s (xs.get i) (e.sig i)
  slot : ∀ i, Source.index s xs (s.key (xs.get i)) = some i
  fresh : ∀ i, w.lookup (s.key (xs.get i)) = none ∧ w.familyAt (s.key (xs.get i)) = none
  args : Arguments S
  head : (j : Fin bs.length) → Head (bs.get j)
  arity : ∀ i j, Source.name (bs.get j) = xs.get i → (head j).rest.length = args.count i

variable {w : World} {s : Scope} {bs : List Binding} {ps xs : List String}
  {S : Signature ps.length xs.length} {e : Exports ps S} (h : Header w s bs ps xs S e)

namespace Header

def slots : Slots w xs.length := ⟨fun i => s.key (xs.get i), h.slot, h.fresh⟩

def row (j : Fin bs.length) : Surface.Pattern × Surface.Expr :=
  (Pattern.Expression.params (h.head j).first (h.head j).rest,
    Elaboration.annotate (bs.get j).annotation (bs.get j).body)

def rows (i : Fin xs.length) : Pattern.Expression.Rows :=
  (positions bs (xs.get i)).map h.row

def owner (j : Fin bs.length) : Fin xs.length :=
  ⟨xs.idxOf (Source.name (bs.get j)), List.idxOf_lt_length_iff.mpr
    (h.names ▸ List.mem_eraseDups.mpr (List.mem_map_of_mem (List.get_mem bs j)))⟩

theorem owner_name (j : Fin bs.length) : xs.get (h.owner j) = Source.name (bs.get j) :=
  List.getElem_idxOf _

def offset (j : Fin bs.length) : Fin (h.rows (h.owner j)).length :=
  let js := positions bs (xs.get (h.owner j))
  have mem : j ∈ js := List.mem_filter.mpr ⟨List.mem_finRange _, beq_iff_eq.mpr (h.owner_name j).symm⟩
  (⟨js.idxOf j, List.idxOf_lt_length_iff.mpr mem⟩ : Fin js.length).cast (List.length_map ..).symm

theorem original (j : Fin bs.length) : (h.rows (h.owner j)).get (h.offset j) = h.row j := by
  simp only [rows, offset, List.get_eq_getElem, List.getElem_map, Fin.val_cast, List.getElem_idxOf]

end Header

variable {D : TypeModel} {O : @Pattern.Observations D} {M : Model w.frag}
  (R : Pattern.Resolver M ps.length)

abbrev peers (xs : List String) (S : Signature n xs.length) := Pattern.Linker.locals xs (ctx S)

abbrev Arms (i : Fin xs.length) :=
  Pattern.Source.Arms (ps := ps) R (peers xs S).val (packed (inputs h.args i)) (h.rows i)

/-- Every annotated body has its own pattern locals in front of the same
recursive names. The containing policy may license other expression forms. -/
structure Matrix (h : Header w s bs ps xs S e) (R : Pattern.Resolver M ps.length) (X : Forms ps) where
  data : M.reduct w.data = Data.model
  lists : M.reduct w.lists = Lists.model
  code : Handler X (Site.Code w.frag)
  ready : Condition X w.frag
  licensed : Licensed w s.visible code ready
  exposes : Reconstruction.Expression.Binding.Exposes X
  meaning : (δ : TyEnv ps.length) → Handler X (Site.Value δ)
  realizes : ∀ δ, Realizes M δ code ready (meaning δ)
  arms : ∀ i, Arms h R i
  covers : ∀ i, (arms i).Exhaustive
  tree : ∀ i j, let q := (arms i).sites (h.args.result i) j
    Tree w.lookup s.visible ps X q.locals q.ctx q.node q.type
  meets : ∀ i j, (tree i j).Meets code ready

namespace Matrix
variable {h R} {X : Forms ps} (m : Matrix h R X) (i : Fin xs.length)

def emitted (j) := (m.tree i j).emit m.code

def decision :=
  Pattern.Source.functionCode R ⟨w.lists, m.lists⟩ (inputs h.args i) ((m.arms i).clauses (m.emitted i))

def compiled : Term w.frag (ctx S) (Ty.arrows (inputs h.args i) (h.args.result i)) :=
  (peers xs S).property.outward (m.decision i)

def bodies : Bodies w.frag S := fun i => arrow h.args i ▸ m.compiled i

variable (δ : TyEnv ps.length) (f : Table S δ Id)

def rhs (j) := (m.tree i j).denote M δ (m.meaning δ)

def applyAt (v : Val δ (ctx S i)) (ys : Env δ (inputs h.args i)) :=
  Curried.uncurry δ (inputs h.args i) (h.args.result i) ((arrow h.args i).symm ▸ v) ys

/-- The least matching row supplies both the local assignment and the
answer. No decision code or default on a missed pattern appears here. -/
def Unfolds (out : Table S δ Id) : Prop :=
  ∀ i ys, ∃ j σ, (m.arms i).Priority δ ((peers xs S).property.env δ (env f))
    (pack δ (inputs h.args i) ys) j σ ∧
    m.rhs i δ j (Pattern.Source.toScope (Pattern.Linker.scope _).property δ σ) =
      applyAt (h := h) i δ (env out i) ys

def Equations : Prop := m.Unfolds δ f f

def Solves (v : Model e.fragment) : Prop := ∀ δ, m.Equations δ (Family.table e.instances v δ)

end Matrix
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses
