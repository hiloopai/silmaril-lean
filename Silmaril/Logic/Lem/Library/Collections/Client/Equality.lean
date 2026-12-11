module

public import Silmaril.Logic.Lem.Library.Collections.Client.Defs
public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Extensional equality in Lem's ordinary map definition -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Equality
open Core Elaboration
open scoped Shallow

/-- Pinned class headers and both comparison blocks, with reduced imports
(NOTICES/Lem/LICENSE). The target decides which inline definitions to check. -/
def files := lem_files% [
  "basic_classes.lem" => "class ( Eq 'a )\x20
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
val unsafe_structural_equality : forall 'a. 'a -> 'a -> bool
declare hol      target_rep function unsafe_structural_equality = infix `=`
declare ocaml    target_rep function unsafe_structural_equality = infix `=`
declare isabelle target_rep function unsafe_structural_equality = infix `=`
declare coq      target_rep function unsafe_structural_equality = `classical_boolean_equivalence`
type ordering = LT | EQ | GT
class ( SetType 'a )\x20
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end",
  "set.lem" => "open import Basic_classes
val setEqualBy : forall 'a. ('a -> 'a -> ordering) -> set 'a -> set 'a -> bool
declare coq target_rep function setEqualBy = `set_equal_by`
val setEqual : forall 'a. SetType 'a => set 'a -> set 'a -> bool
let inline {hol; isabelle} setEqual = unsafe_structural_equality
let inline {coq} setEqual = setEqualBy setElemCompare
declare ocaml    target_rep function setEqual = `Pset.equal`",
  "map.lem" => "open import Basic_classes Set
type map 'k 'v
val mapEqual : forall 'k 'v. Eq 'k, Eq 'v => map 'k 'v -> map 'k 'v -> bool
val mapEqualBy : forall 'k 'v. ('k -> 'k -> bool) -> ('v -> 'v -> bool) -> map 'k 'v -> map 'k 'v -> bool
declare ocaml target_rep function mapEqualBy eq_k eq_v = `Pmap.equal` eq_v
declare coq target_rep function mapEqualBy = `fmap_equal_by`
let inline ~{hol;isabelle} mapEqual = mapEqualBy (=) (=)
let inline {hol;isabelle} mapEqual = unsafe_structural_equality"]

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
  (q : (D : TypeModel) → Standard.Predicates D)

def linked :=
  files.standardWith t (some q) (by rcases ok with rfl | rfl <;> lem_rfl)

theorem linked_ok : Standard.linkSources t _ (some q) = .ok (linked t ok q) :=
  files.standardWith_ok _

abbrev types := (linked t ok q).prepared.types

theorem comparisons_unavailable (o : Op) (byArg : o = .equalBy ∨ o = .mapEqualBy) :
    let d := (linked t ok q).development
    ((publicNames d.exports).unavailable o.slot.key).isSome && d.world.vacant o.slot.key := by
  rcases ok with rfl | rfl <;> rcases byArg with rfl | rfl <;> lem_rfl

/-- Primitive equality installed by Basic_classes in this same chain. -/
def structural :=
  (Shallow.value? (linked t ok q).development Basic.Op.structural.key Basic.Op.structural.scheme).get
    (by rcases ok with rfl | rfl <;> lem_rfl)

private def installsEquality : Job → Bool
  | .install s ⟨_, .spec ..⟩ p => decide (s.path = ["Basic_classes"] ∧ p = Basic.structuralSite)
  | _ => false

private theorem realized {u ss} (d : Standard.Linked u ss) (h : d.development.files.jobs.any installsEquality) :
    Basic.Op.structural.Realized d.development.world.frame := by
  obtain ⟨⟨s, ⟨l, n⟩, p⟩ | _ | _, mem, hit⟩ := List.any_eq_true.mp h <;> try cases hit
  cases n <;> try cases hit
  obtain ⟨scope, rfl⟩ := of_decide_eq_true hit; exact (d.structural mem scope).2

theorem structural_iff (A : HOL.Pointed) (x y : A.carrier) :
    (structural t ok q).apply (fun _ => A) x y = true ↔ x = y :=
  (realized (linked t ok q) (by rcases ok with rfl | rfl <;> lem_rfl)).shallow
    (structural t ok q) (by rcases ok with rfl | rfl <;> lem_rfl) (fun _ => A) x y

private abbrev At (T : TypeModel) (a : Scheme) := (δ : TyEnv a.arity) → @Val _ T δ a.body

private theorem transported {target reg w fs} {b : Build target reg w fs} {path a z}
    (u : Shallow.Value b path a) (h : a = z) :
    (h ▸ u : Shallow.Value b path z).apply = cast (congrArg (At w.types) h) u.apply := by cases h; rfl

abbrev mapProfile := (mkSlot "Map" "mapEqual" 2 [⟨eqType, 0⟩, ⟨eqType, 1⟩]
  (Basic.cmpTy (mapTy (.param 0) (.param 1)))).selected

abbrev mapArgs (δ : TyEnv 2) := @Env 2 _ (types t ok q) δ (mapProfile.domains Ty.param)

/-- First retrieve the export at its resolved nominal scheme. Compare
the finite argument vectors pointwise before transporting the import. -/
def mapScheme :=
  ((linked t ok q).development.world.lookup ["Map", "mapEqual"] |>.map Sigma.fst).get
    (by rcases ok with rfl | rfl <;> lem_rfl)

theorem mapScheme_eq : mapScheme t ok q = mapProfile.lower := by
  let _ := Library.Adapter.sameScheme
  apply of_decide_eq_true
  rcases ok with rfl | rfl <;> lem_rfl

def mapExport :=
  (Shallow.value? (linked t ok q).development ["Map", "mapEqual"] (mapScheme t ok q)).get
    (by rcases ok with rfl | rfl <;> lem_rfl)

theorem mapExport_key : (mapExport t ok q).key = ["Map", "mapEqual"] := by
  rcases ok with rfl | rfl <;> lem_rfl

def mapRef : Shallow.Value (linked t ok q).development ["Map", "mapEqual"] mapProfile.lower :=
  mapScheme_eq t ok q ▸ mapExport t ok q

/-- The selected source body ignores all dictionaries. -/
theorem map_applied (δ : TyEnv 2) (ds : mapArgs t ok q δ) :
    @Curried.uncurry 2 (types t ok q) δ _ (mapProfile.domains Ty.param) mapProfile.plain.body
      ((mapRef t ok q).apply δ) ds =
      (structural t ok q).apply (fun _ => @Ty.denote 2 (types t ok q) δ (mapTy (.param 0) (.param 1))) := by
  rw [mapRef, transported]
  rcases ok with rfl | rfl <;> lem_rfl

/-- Compare partial functions through the ordinary map export. -/
def mapEqual (δ : TyEnv 2) (ds : mapArgs t ok q δ) (x y : Map.Table (δ 0).carrier (δ 1).carrier) : Bool :=
  letI := types t ok q
  let e := (carriers (linked t ok q)).table δ (.param 0) (.param 1)
  let eq := Curried.uncurry δ (mapProfile.domains Ty.param) mapProfile.plain.body
    ((mapRef t ok q).apply δ) ds
  eq (e.symm x) (e.symm y)

theorem mapEqual_iff (δ : TyEnv 2) (ds : mapArgs t ok q δ) (x y : Map.Table (δ 0).carrier (δ 1).carrier) :
    mapEqual t ok q δ ds x y = true ↔ ∀ k, x k = y k := by
  unfold mapEqual; dsimp only
  erw [map_applied, structural_iff]
  exact ((carriers (linked t ok q)).table δ (.param 0) (.param 1)).symm.injective.eq_iff.trans funext_iff

/-- On finite tables the same import recognizes equality of Finmap values.
Only the observation of a Finmap needs decidable key equality. -/
theorem finiteMapEqual_iff (δ : TyEnv 2) (ds : mapArgs t ok q δ) [DecidableEq (δ 0).carrier]
    (x y : Finmap (fun _ : (δ 0).carrier => (δ 1).carrier)) :
    mapEqual t ok q δ ds (Map.read x) (Map.read y) = true ↔ x = y := by
  rw [mapEqual_iff]
  exact ⟨Finmap.ext_lookup, fun h => congrFun (congrArg Map.read h)⟩

/-- Equal observations on either target, even with independent dictionaries. -/
theorem mapEqual_agree (δ : TyEnv 2) (hs : mapArgs .hol (.inl rfl) q δ)
    (is : mapArgs .isabelle (.inr rfl) q δ) (x y : Map.Table (δ 0).carrier (δ 1).carrier) :
    mapEqual .hol (.inl rfl) q δ hs x y = mapEqual .isabelle (.inr rfl) q δ is x y :=
  Bool.eq_iff_iff.mpr ((mapEqual_iff _ _ _ _ _ _ _).trans (mapEqual_iff _ _ _ _ _ _ _).symm)

-- Absence differs from a stored false for every dictionary prefix.
private abbrev bits : TyEnv 2 := fun _ => ⟨Bool, false⟩

example (ds : mapArgs t ok q bits) :
    mapEqual t ok q bits ds Map.empty (fun _ => some false) = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  cases (mapEqual_iff t ok q bits ds _ _).mp bad true

end Silmaril.Logic.Lem.Library.Collections.Client.Equality
