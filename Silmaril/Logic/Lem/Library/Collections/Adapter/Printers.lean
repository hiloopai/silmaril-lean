module

public import Silmaril.Logic.Lem.Library.Collections.Catalog.Defs
public import Silmaril.Logic.Lem.Library.Lists.Defs

/-! # Selected collection printer shapes at Lem 3802cb0 -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections
open Elaboration

/-- Common shapes use the list library recognizer. The extra shapes
describe nested operands and the finite-map update template. -/
inductive Printer where
  | common (p : Lists.Printer)
  | predicate (token : String)
  | nested (var outer inner : String) (quoted : Bool)
  | updates
  | update
  deriving DecidableEq

namespace Printer

def token (s : String) := common (.token s)
def op (s : String) := common (.op s)
def call (names : List String) (s : String) (args : List String) := common (.call names s args)

def accepts : Printer → List String → Surface.TermRep → Bool
  | .common p, xs, rhs => p.accepts xs rhs
  | .predicate s, ["P", "s"], .replacement ⟨_, .app head ⟨_, .paren arg⟩⟩ =>
    Lists.applied s ["P"] head && Lists.applied "SET_TO_LIST" ["s"] arg
  | .nested name outer inner quoted, [x], .replacement ⟨_, .app f ⟨_, .paren ⟨_, .app g arg⟩⟩⟩ =>
    x == name && Lists.applied outer [] f && Lists.localName arg name &&
    (if quoted then Lists.applied inner [] g else Lists.localName g inner)
  | .updates, ["l"], .replacement ⟨_, .app ⟨_, .app f m⟩ xs⟩ =>
    Lists.applied "FUPDATE_LIST" [] f && Lists.applied "FEMPTY" [] m && Lists.localName xs "l"
  | .update, ["k", "v", "m"], .special "%e |+ (%e, %e)" [m, k, v] =>
    Lists.localName m "m" && Lists.localName k "k" && Lists.localName v "v"
  | _, _, _ => false

end Printer

/-- Use the canonical key after alias resolution. A missing printer
for one target does not license the other target's printer. -/
def printer? (t : Surface.Target) (k : Key) : Option Printer :=
  let hol := fun (p : Printer) => if t == .hol then some p else none
  let isa := fun (p : Printer) => if t == .isabelle then some p else none
  let both := fun p q => hol p <|> isa q
  match k with
  | ["Set_helpers", "fold"] => both (.token "ITSET") (.call ["f", "A", "q"] "Finite_Set.fold" ["f", "q", "A"])
  | ["Set", "empty"] => both (.token "EMPTY") (.token "{}")
  | ["Set", "any"] => both (.predicate "EXISTS") (.call ["P", "s"] "Set.Bex" ["s", "P"])
  | ["Set", "all"] => both (.predicate "EVERY") (.call ["P", "s"] "Set.Ball" ["s", "P"])
  | ["Set", "IN"] => both (.op "IN") (.op "\\<in>")
  | ["Set", "NIN"] => isa (.op "\\<notin>")
  | ["Set", "size"] => both (.token "CARD") (.token "card")
  | ["Set", "set_case"] => both (.token "set_CASE") (.token "set_case")
  | ["Set", "union"] => both (.op "UNION") (.op "\\<union>")
  | ["Set", "insert"] => both (.op "INSERT") (.token "Set.insert")
  | ["Set", "filter"] => both (.token "SET_FILTER") (.token "set_filter")
  | ["Set", "isSubsetOf"] => both (.op "SUBSET") (.op "\\<subseteq>")
  | ["Set", "isProperSubsetOf"] => both (.op "PSUBSET") (.op "\\<subset>")
  | ["Set", "bigunion"] => both (.token "BIGUNION") (.token "\\<Union>")
  | ["Set", "difference"] => both (.op "DIFF") (.op "-")
  | ["Set", "intersection"] => both (.op "INTER") (.op "\\<inter>")
  | ["Set", "map"] => both (.token "IMAGE") (.token "Set.image")
  | ["Set", "findMin"] => both (.token "ARB") (.token "Elf_Types_Local.find_min_element")
  | ["Set", "findMax"] => both (.token "ARB") (.token "Elf_Types_Local.find_max_element")
  | ["Set", "fromList"] => both (.token "LIST_TO_SET") (.token "List.set")
  | ["Set", "sigma"] => both (.token "SET_SIGMA") (.token "Sigma")
  | ["Set", "cross"] => both (.op "CROSS") (.op "\\<times>")
  | ["Set", "finite"] => both (.token "FINITE") (.token "finite")
  | ["Set_extra", "choose"] => both (.token "CHOICE") (.token "set_choose")
  | ["Set_extra", "universal"] => both (.token "UNIV") (.token "UNIV")
  | ["Set_extra", "toList"] => both (.token "SET_TO_LIST") (.token "list_of_set")
  | ["Set_extra", "toOrderedListBy"] => both (.token "ARB") (.token "ordered_list_of_set")
  | ["Set_extra", "leastFixedPointUnbounded"] => isa (.call ["f", "s"] "LemExtraDefs.unbounded_lfp" ["s", "f"])
  | ["Map", "empty"] => both (.token "FEMPTY") (.token "Map.empty")
  | ["Map", "insert"] => both .update (.token "map_update")
  | ["Map", "lookup"] => both (.call ["k", "m"] "FLOOKUP" ["m", "k"]) (.call ["k", "m"] "" ["m", "k"])
  | ["Map", "fromList"] => both .updates (.nested "l" "Map.map_of" "reverse" false)
  | ["Map", "toSet"] => both (.token "FMAP_TO_SET") (.token "map_to_set")
  | ["Map", "domain"] => both (.token "FDOM") (.token "Map.dom")
  | ["Map", "range"] => both (.token "FRANGE") (.token "Map.ran")
  | ["Map", "any"] => isa (.token "map_any")
  | ["Map", "all"] => both (.nested "P" "FEVERY" "uncurry" false) (.token "map_all")
  | ["Map", "delete"] => isa (.token "map_remove")
  | ["Map", "deleteSwap"] => hol (.op "\\\\")
  | ["Map", "union"] => both (.token "FUNION") (.op "++")
  | ["Map", "map"] => both (.op "o_f") (.token "map_image")
  | ["Map", "mapi"] => isa (.token "map_domain_image")
  | ["Map", "size"] => hol (.token "FCARD")
  | ["Map_extra", "find"] => both (.call ["k", "m"] "FAPPLY" ["m", "k"]) (.token "map_find")
  | ["Map_extra", "fromSet"] => hol (.token "FUN_FMAP")
  | ["Map_extra", "toList"] =>
    both (.token "MAP_TO_LIST") (.nested "m" "list_of_set" "LemExtraDefs.map_to_set" true)
  | ["Relation", "relId"] => isa (.token "Id")
  | ["Relation", "relComp"] => both (.token "rcomp") (.op "O")
  | ["Relation", "relRestrict"] => hol (.token "rrestrict")
  | ["Relation", "relConverse"] => isa (.token "converse")
  | ["Relation", "relDomain"] => both (.token "domain") (.token "Domain")
  | ["Relation", "relRange"] => both (.token "range") (.token "Range")
  | ["Relation", "relApply"] => isa (.token "Image")
  | ["Relation", "isReflexive"] => isa (.token "refl")
  | ["Relation", "isIrreflexiveOn"] => hol (.token "irreflexive")
  | ["Relation", "isIrreflexive"] => isa (.token "irrefl")
  | ["Relation", "isSymmetric"] => isa (.token "sym")
  | ["Relation", "isAntisymmetric"] => both (.token "antisym") (.token "antisym")
  | ["Relation", "isTransitive"] => both (.token "transitive") (.token "trans")
  | ["Relation", "isTotal"] => isa (.token "total")
  | ["Relation", "isWellFounded"] => hol (.nested "r" "WF" "reln_to_rel" true)
  | ["Relation", "transitiveClosure"] => both (.token "transitive_closure") (.token "trancl")
  | ["Relation", "withoutTransitiveEdges"] => isa (.token "LemExtraDefs.without_trans_edges")
  | _ => none

end Silmaril.Logic.Lem.Library.Collections
