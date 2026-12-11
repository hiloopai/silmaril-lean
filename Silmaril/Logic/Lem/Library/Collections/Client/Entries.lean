module

public import Silmaril.Logic.Lem.Library.Collections.Catalog.Thms
public import Silmaril.Logic.Lem.Library.Collections.Adapter.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Finite graph enumeration through the Map_extra.toList export -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Entries
open Core Elaboration
open scoped Shallow

/-- Map type and class headers and the pinned toList specification
with its representations (NOTICES/Lem/LICENSE). -/
def files := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT",
  "map.lem" => "open import Basic_classes
type map 'k 'v
declare ocaml    target_rep type map = `Pmap.map`\x20
declare isabelle target_rep type map = `Map.map`\x20
declare hol      target_rep type map = `fmap`
declare coq      target_rep type map = `fmap`
class ( MapKeyType 'a )
  val {ocaml;coq} mapKeyCompare : 'a -> 'a -> ordering
end",
  "map_extra.lem" => "open import Basic_classes Map
val toList: forall 'k 'v. MapKeyType 'k => map 'k 'v -> list ('k * 'v)
declare ocaml    target_rep function toList = `Pmap.bindings_list`
declare coq target_rep function toList = `fmap_elements` (* TODO *)
declare hol target_rep function toList = `MAP_TO_LIST`
declare isabelle target_rep function toList m = `list_of_set` (`LemExtraDefs.map_to_set` m)"]

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

private def problem? {α} : Check α → Option String
  | .error d => some d.message
  | .ok _ => none

-- The same source is rejected without a value for the abstract specification.
example (prover : t = .hol ∨ t = .isabelle) :
    problem? (Standard.linkFiles t files.val) = some "missing collection interpretation for Map_extra.toList" := by
  rcases prover with rfl | rfl <;> lem_rfl

def prepared :=
  (Shallow.success (Standard.prepare t files.val) (by rcases ok with rfl | rfl <;> lem_rfl)).val

abbrev types := (prepared t ok).types

theorem carriers : Carriers (types t ok) := ⟨(prepared t ok).sets, (prepared t ok).maps⟩

def imports {D} (off : Op.entries.Value D) : Supply D
  | .entries => some off
  | _ => none

variable (off : Op.entries.Value (types t ok))
noncomputable section

/-- Only behavior on infinite domains is a parameter. -/
def lib := (carriers t ok).mathematical t (prepared t ok).results? (imports off)

def hooks :=
  let p := prepared t ok
  (over (lib t ok off) p.adapter p.classes (some ⟨p.maps⟩)).hooks

def linked :=
  files.link _ _ (hooks t ok off) (by rcases ok with rfl | rfl <;> lem_rfl)

theorem linked_ok : linkSourcesWith _ _ (hooks t ok off) _ = .ok (linked t ok off) :=
  files.link_ok _

def ref :=
  (Shallow.value? (linked t ok off).development Op.entries.slot.key Op.entries.profile.lower).get
    (by rcases ok with rfl | rfl <;> lem_rfl)

theorem canonical : (ref t ok off).key = Op.entries.slot.key := by
  rcases ok with rfl | rfl <;> lem_rfl

-- Reconstruct the primitive inclusion in the prefix preceding the actual installation.
private def deps := (Shallow.success (linkFilesWith _ _ (hooks t ok off) (files.val.take 2))
  (by rcases ok with rfl | rfl <;> lem_rfl)).val

section
variable {D : TypeModel} {u : Surface.Target} {r : Rules} {inputs : List Surface.File}
  (f : Supply D) (h : (rules f u).target = r.target)
  (b : DevelopmentWith ((rules f u).union r h) D inputs)

private def inclusion :=
  let part := Component.left (D := D) h
  includeThrough (part.includes (w := b.world) b.files.extension.rules_eq b.files.extension.types_eq)
    (Basis.onSelf (model f))

private def codeAt (has : (f .entries).isSome) (δ : TyEnv 2) : @Val _ D δ Op.entries.profile.lower.body :=
  letI := D
  ((body f .entries has).map (inclusion f h b).hom).value (b.world.runtimeAt b.files.extension.types_eq) δ

private theorem codeAt_eq (has : (f .entries).isSome) (δ : TyEnv 2) :
    codeAt f h b has δ = lift .entries ((f .entries).get has) δ :=
  ((inclusion f h b).eval δ (body f .entries has) _).trans (body_value f .entries has δ)
end

private theorem ready : ((lib t ok off) .entries).isSome := rfl

private theorem applied (δ : TyEnv 2) :
    (ref t ok off).apply δ = codeAt (u := t) (r := (prepared t ok).rules) (lib t ok off) rfl
      (deps t ok off) (ready t ok off) δ := by
  rcases ok with rfl | rfl <;> lem_rfl

theorem primitive (δ : TyEnv 2) :
    (ref t ok off).apply δ = lift .entries ((carriers t ok).entries off) δ := by
  rw [applied]
  exact codeAt_eq (u := t) (r := (prepared t ok).rules) (lib t ok off) rfl (deps t ok off) (ready t ok off) δ

abbrev Args (δ : TyEnv 2) := @Env 2 _ (types t ok) δ (Op.entries.profile.domains Ty.param)

variable (δ : TyEnv 2) (ds : Args t ok δ) (m : Map.Table (δ 0).carrier (δ 1).carrier)

/-- Invoke the public, class-qualified import on the nominal map carrier. -/
def toList : List ((δ 0).carrier × (δ 1).carrier) :=
  letI := types t ok
  let f := Curried.uncurry δ (Op.entries.profile.domains Ty.param) Op.entries.profile.plain.body
    ((ref t ok off).apply δ) ds
  f (((carriers t ok).table δ (.param 0) (.param 1)).symm m)

theorem toList_eq :
    toList t ok off δ ds m = (carriers t ok).entries off δ
      (((carriers t ok).table δ (.param 0) (.param 1)).symm m) := by
  unfold toList; dsimp only
  erw [primitive]
  exact congrFun (lift_apply .entries ((carriers t ok).entries off) δ ds) _

/-- The enumeration contract is satisfiable exactly on finite domains. -/
theorem enumerates_iff :
    Sets.Enumerates (Map.graph m) (toList t ok off δ ds m) ↔ (Map.domain m).Finite := by
  have law := (carriers t ok).entries_spec δ (((carriers t ok).table δ (.param 0) (.param 1)).symm m) off
  erw [Equiv.apply_symm_apply, ← toList_eq t ok off δ ds m] at law
  exact ⟨fun h => (Map.finite_graph_iff _).mp (Sets.enumerates_iff.mp ⟨_, h⟩), law⟩

theorem mem_iff (fin : (Map.domain m).Finite) (k : (δ 0).carrier) (v : (δ 1).carrier) :
    (k, v) ∈ toList t ok off δ ds m ↔ m k = some v :=
  ((enumerates_iff t ok off δ ds m).mpr fin).2 (k, v)

theorem keys_nodup (fin : (Map.domain m).Finite) :
    ((toList t ok off δ ds m).map Prod.fst).Nodup := by
  obtain ⟨nd, members⟩ := (enumerates_iff t ok off δ ds m).mpr fin
  exact nd.map_on (fun x hx y hy => Map.graph_injOn m ((members x).mp hx) ((members y).mp hy))

theorem length_eq (fin : (Map.domain m).Finite) :
    (toList t ok off δ ds m).length = (Map.domain m).ncard := by
  rw [((enumerates_iff t ok off δ ds m).mpr fin).length, ← Map.domain_eq, (Map.graph_injOn m).ncard_image]

/-- An infinite domain has no list enumeration. On that input the import
returns the supplied interpretation without imposing a completeness law. -/
theorem infinite (inf : (Map.domain m).Infinite) :
    toList t ok off δ ds m = off δ (((carriers t ok).table δ (.param 0) (.param 1)).symm m) := by
  rw [toList_eq]
  unfold Carriers.entries
  erw [Equiv.apply_symm_apply, dite_eq_right ((Map.finite_graph_iff m).not.mpr inf)]

private theorem lookup_mem {K V : Type} [BEq K] [LawfulBEq K] {xs : List (K × V)} {k v}
    (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem missing {K V : Type} [BEq K] [LawfulBEq K] {xs : List (K × V)} {k v}
    (h : xs.lookup k = none) (mem : (k, v) ∈ xs) : False := by
  have bad := List.lookup_eq_none_iff.mp h (k, v) mem
  simp at bad

/-- A lawful Boolean key comparison suffices to reconstruct a finite map. -/
theorem lookup_eq [BEq (δ 0).carrier] [LawfulBEq (δ 0).carrier]
    (fin : (Map.domain m).Finite) (k : (δ 0).carrier) :
    (toList t ok off δ ds m).lookup k = m k := by
  cases h : (toList t ok off δ ds m).lookup k
  · cases j : m k; rfl; exact (missing h ((mem_iff t ok off δ ds m fin k _).mpr j)).elim
  · exact ((mem_iff t ok off δ ds m fin k _).mp (lookup_mem h)).symm

theorem perm {t' : Surface.Target} (ok' : t' = .hol ∨ t' = .isabelle)
    (off' : Op.entries.Value (types t' ok')) (ds' : Args t' ok' δ) (fin : (Map.domain m).Finite) :
    (toList t ok off δ ds m).Perm (toList t' ok' off' δ ds' m) :=
  ((enumerates_iff t ok off δ ds m).mpr fin).perm ((enumerates_iff t' ok' off' δ ds' m).mpr fin)

private abbrev bits : TyEnv 2 := fun _ => ⟨Bool, false⟩

-- Recover both an absent key and a stored false without fixing list order.
example (args : Args t ok bits) (b : Bool) :
    (toList t ok off bits args (fun k => if k then some false else none)).lookup b =
      if b then some false else none :=
  lookup_eq t ok off bits args _ (Set.toFinite _) b

end
end Silmaril.Logic.Lem.Library.Collections.Client.Entries
