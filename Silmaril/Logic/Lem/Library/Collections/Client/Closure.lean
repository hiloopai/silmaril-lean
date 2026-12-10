module

public import Silmaril.Logic.Lem.Library.Collections.Catalog.Thms
public import Silmaril.Logic.Lem.Library.Collections.Unavailable.Defs
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The transitive closure imported by a Lem relation client -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Closure
open Core Elaboration
open scoped Shallow

/-- Pinned aliases, class headers and the complete closure specification
block of relation.lem, followed by a local re-export (NOTICES/Lem/LICENSE). -/
def files := lem_files% [
  "basic_classes.lem" => "class ( Eq 'a )
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
type ordering = LT | EQ | GT
class ( SetType 'a )
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end",
  "relation.lem" => "open import Basic_classes
open import {hol} `set_relationTheory`
type rel_set 'a 'b = set ('a * 'b)
type rel 'a 'b = rel_set 'a 'b
val transitiveClosure : forall 'a. SetType 'a, Eq 'a => rel 'a 'a -> rel 'a 'a
val transitiveClosureByEq  : forall 'a. ('a -> 'a -> bool) -> rel 'a 'a -> rel 'a 'a
val transitiveClosureByCmp : forall 'a. ('a * 'a -> 'a * 'a -> ordering) -> rel 'a 'a -> rel 'a 'a

declare ocaml    target_rep function transitiveClosureByCmp = `Pset.tc`
declare hol      target_rep function transitiveClosure = `transitive_closure`
declare isabelle target_rep function transitiveClosure = `trancl`
declare coq      target_rep function transitiveClosureByEq = `set_tc`

let inline {coq} transitiveClosure = transitiveClosureByEq (=)
let inline {ocaml} transitiveClosure = transitiveClosureByCmp setElemCompare",
  "client.lem" => "include import Relation"]

/-- Prepare the carrier table and class machinery for the exact parse. -/
def prepared (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) :=
  (Shallow.success (Standard.prepare t files.val) (by rcases ok with rfl | rfl <;> lem_rfl)).val

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

abbrev types := (prepared t ok).types
theorem carriers : Carriers (types t ok) := ⟨(prepared t ok).sets, (prepared t ok).maps⟩

/-- The closure interpretation needs no off-domain or foreign imports. -/
noncomputable def supply := (carriers t ok).mathematical t (prepared t ok).results? (fun _ => none)

noncomputable def hooks :=
  let p := prepared t ok
  let base := over (supply t ok) p.adapter p.classes (some ⟨p.maps⟩)
  ((Collections.Unavailable.adapter t p.types (supply t ok)).combine base rfl).hooks

noncomputable def linked :=
  files.link _ _ (hooks t ok) (by rcases ok with rfl | rfl <;> lem_rfl)

theorem linked_ok : linkSourcesWith _ _ (hooks t ok) _ = .ok (linked t ok) :=
  files.link_ok _

theorem comparisons_unavailable (o : Op) (aux : o = .closureByEq ∨ o = .closureByCmp) :
    let d := (linked t ok).development
    ((publicNames d.exports).unavailable o.slot.key).isSome && d.world.vacant o.slot.key := by
  rcases ok with rfl | rfl <;> rcases aux with rfl | rfl <;> lem_rfl

noncomputable def exported :=
  (Shallow.value? (linked t ok).development ["Client", "transitiveClosure"] Op.closure.profile.lower).get
    (by rcases ok with rfl | rfl <;> lem_rfl)

/-- The actual re-export has the mathematical interpretation with the source prefix. -/
theorem applied (δ : TyEnv 1) :
    (exported t ok).apply δ = lift .closure (carriers t ok).closure δ := by
  rcases ok with rfl | rfl <;> lem_rfl

abbrev pairTy : Ty 1 := .prod (.param 0) (.param 0)
abbrev Args (δ : TyEnv 1) := @Env 1 _ (types t ok) δ (Op.closure.profile.domains Ty.param)

/-- Encode a graph, apply the imported function with its dictionaries, and decode the result. -/
noncomputable def graph (δ : TyEnv 1) (ds : Args t ok δ)
    (R : Set ((δ 0).carrier × (δ 0).carrier)) : Set ((δ 0).carrier × (δ 0).carrier) :=
  letI := types t ok
  let fn := Curried.uncurry δ (Op.closure.profile.domains Ty.param) Op.closure.profile.plain.body
    ((exported t ok).apply δ) ds
  (carriers t ok).elts δ pairTy (fn ((carriers t ok).encode δ pairTy R))

/-- Positive paths. The operation creates a loop only when there is a nonempty return path. -/
theorem graph_eq (δ : TyEnv 1) (ds : Args t ok δ) (R : Set ((δ 0).carrier × (δ 0).carrier)) :
    graph t ok δ ds R = Sets.closure R := by
  unfold graph; dsimp only
  erw [applied, lift_apply .closure (carriers t ok).closure δ ds,
    Carriers.closure_eq, Carriers.elts_encode]
  rfl

variable (δ : TyEnv 1) (ds : Args t ok δ) (R : Set ((δ 0).carrier × (δ 0).carrier))

-- Graph laws corresponding to transitiveClosure_spec1 through spec4.
theorem contains : R ⊆ graph t ok δ ds R := by rw [graph_eq]; exact Sets.closure_contains R

theorem transitive : ∀ x y z, Sets.edges (graph t ok δ ds R) x y → Sets.edges (graph t ok δ ds R) y z →
    Sets.edges (graph t ok δ ds R) x z := by rw [graph_eq]; exact fun _ _ _ => Sets.closure_trans R

theorem least (S : Set ((δ 0).carrier × (δ 0).carrier)) (sub : R ⊆ S)
    (tr : ∀ x y z, Sets.edges S x y → Sets.edges S y z → Sets.edges S x z) :
    graph t ok δ ds R ⊆ S := by rw [graph_eq]; exact Sets.closure_least R S sub tr

theorem fixed_iff : graph t ok δ ds R = R ↔ ∀ x y z, Sets.edges R x y → Sets.edges R y z → Sets.edges R x z := by
  rw [graph_eq]; exact Sets.closure_fixed R

private abbrev nats : TyEnv 1 := fun _ => ⟨Nat, 0⟩

-- The whole graph of transitive_closure_0, including exclusion of other pairs.
example (args : Args t ok nats) : graph t ok nats args ({(2, 3), (3, 4)} : Set (Nat × Nat)) =
    ({(2, 3), (2, 4), (3, 4)} : Set (Nat × Nat)) := by
  rw [graph_eq]
  exact Sets.closure_two (2 : Nat) 3 4 (by decide)

end Silmaril.Logic.Lem.Library.Collections.Client.Closure
