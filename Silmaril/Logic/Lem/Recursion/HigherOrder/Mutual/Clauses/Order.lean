module

public import Silmaril.Logic.Lem.Recursion.Source.Clause
public import Silmaril.Logic.Lem.Pattern.Source.Parameters

/-! # Clause occurrences independent of the exported schemes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses
open Source (Binding)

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

structure Order (bs : List Binding) (xs : List String) where
  names : (bs.map Source.name).eraseDups = xs
  head : (j : Fin bs.length) → Head (bs.get j)

namespace Order
variable {bs : List Binding} {xs : List String} (h : Order bs xs)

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

def index (i : Fin xs.length) (j : Fin (h.rows i).length) : Fin bs.length :=
  (positions bs (xs.get i)).get (j.cast (List.length_map ..))

theorem at_index (i j) : (h.rows i).get j = h.row (h.index i j) := by
  unfold rows at j
  simp only [rows, index, List.get_eq_getElem, List.getElem_map, Fin.val_cast]

theorem index_offset (j) : h.index (h.owner j) (h.offset j) = j := by
  exact List.getElem_idxOf _

end Order
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses
