module

public import Silmaril.Logic.Lem.Library.Collections.Catalog.Thms
public import Silmaril.Logic.Lem.Library.Collections.Adapter.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Choice and finite enumeration in linked Lem collections -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Enumeration
open Core Elaboration
open scoped Shallow

/-- Class headers and the pinned primitive declarations with
their warnings and representation directives (NOTICES/Lem/LICENSE). -/
def files := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT
class ( SetType 'a )
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end",
  "set.lem" => "open import Basic_classes
val size : forall 'a. SetType 'a => set 'a -> nat
declare ocaml    target_rep function size = `Pset.cardinal`
declare coq      target_rep function size = `set_cardinal`
declare hol      target_rep function size = `CARD`
declare isabelle target_rep function size = `card`",
  "set_extra.lem" => "open import Basic_classes Set
val choose : forall 'a. SetType 'a => set 'a -> 'a
declare compile_message choose = \"choose is non-deterministic and only defined for non-empty sets. Its result may differ between different backends. It may even not be a logical function, because the result may depend on the low-level representation of sets and be different for two representations of the same set.\"
declare hol      target_rep function choose = `CHOICE`
declare isabelle target_rep function choose = `set_choose`
declare ocaml    target_rep function choose = `Pset.choose`
val universal : forall 'a. SetType 'a => set 'a
declare compile_message universal = \"universal sets are usually infinite and only available in HOL and Isabelle\"
declare hol      target_rep function universal = `UNIV`
declare isabelle target_rep function universal = `UNIV`
val toList        : forall 'a. SetType 'a => set 'a -> list 'a
declare compile_message toList = \"toList is only defined on finite sets and the order of the resulting list is unspecified and therefore might differ for different backend implementations.\"
declare ocaml    target_rep function toList = `Pset.elements`
declare isabelle target_rep function toList = `list_of_set`
declare hol      target_rep function toList = `SET_TO_LIST`
declare coq      target_rep function toList = `set_to_list`
val toOrderedListBy : forall 'a. ('a -> 'a -> bool) -> set 'a -> list 'a
declare isabelle target_rep function toOrderedListBy = `ordered_list_of_set`
declare hol      target_rep function toOrderedListBy = `ARB`"]

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

def prepared :=
  (Shallow.success (Standard.prepare t files.val) (by rcases ok with rfl | rfl <;> lem_rfl)).val

abbrev types := (prepared t ok).types

theorem carriers : Carriers (types t ok) := ⟨(prepared t ok).sets, (prepared t ok).maps⟩

/-- Empty-set choice and infinite-input behavior are explicit. HOL4 leaves
the entire comparison-parameterized conversion unspecified. -/
structure Imports (D : TypeModel) where
  choose : Op.choose.Value D
  size : Op.size.Value D
  toList : Op.toList.Value D
  ordered : Op.ordered.Value D

def Imports.supply {D} (inputs : Imports D) : Supply D
  | .choose => some inputs.choose
  | .size => some inputs.size
  | .toList => some inputs.toList
  | .ordered => some inputs.ordered
  | _ => none

variable (inputs : Imports (types t ok))

noncomputable def hooks :=
  let p := prepared t ok
  let lib := (carriers t ok).mathematical t p.results? inputs.supply
  (over lib p.adapter p.classes (some ⟨p.maps⟩)).hooks

noncomputable def linked :=
  files.link _ _ (hooks t ok inputs) (by rcases ok with rfl | rfl <;> lem_rfl)

theorem linked_ok : linkSourcesWith _ _ (hooks t ok inputs) _ = .ok (linked t ok inputs) :=
  files.link_ok _

noncomputable def exported? (o : Op) :=
  Shallow.value? (linked t ok inputs).development o.slot.key o.profile.lower

abbrev Args (o : Op) (δ : TyEnv o.profile.plain.arity) :=
  @Env _ _ (types t ok) δ (o.profile.domains Ty.param)

noncomputable def call (o : Op) (h : (exported? t ok inputs o).isSome)
    (δ : TyEnv o.profile.plain.arity) (ds : Args t ok o δ) : @Val _ (types t ok) δ o.profile.plain.body :=
  letI := types t ok
  Curried.uncurry δ (o.profile.domains Ty.param) o.profile.plain.body
    (((exported? t ok inputs o).get h).apply δ) ds

noncomputable def choose :=
  call t ok inputs .choose (by rcases ok with rfl | rfl <;> lem_rfl)

theorem choose_eq (δ : TyEnv 1) (ds : Args t ok .choose δ) :
    choose t ok inputs δ ds = (carriers t ok).choose inputs.choose δ := by
  rcases ok with rfl | rfl <;> lem_rfl

noncomputable def size :=
  call t ok inputs .size (by rcases ok with rfl | rfl <;> lem_rfl)

theorem size_eq (δ : TyEnv 1) (ds : Args t ok .size δ) :
    size t ok inputs δ ds = (carriers t ok).size inputs.size δ := by
  rcases ok with rfl | rfl <;> lem_rfl

noncomputable def toList :=
  call t ok inputs .toList (by rcases ok with rfl | rfl <;> lem_rfl)

theorem toList_eq (δ : TyEnv 1) (ds : Args t ok .toList δ) :
    toList t ok inputs δ ds = (carriers t ok).toList inputs.toList δ := by
  rcases ok with rfl | rfl <;> lem_rfl

noncomputable def universal :=
  call t ok inputs .universal (by rcases ok with rfl | rfl <;> lem_rfl)

theorem universal_eq (δ : TyEnv 1) (ds : Args t ok .universal δ) :
    (carriers t ok).elts δ (.param 0) (universal t ok inputs δ ds) = Set.univ := by
  have eq : universal t ok inputs δ ds = ((carriers t ok).executable t none .universal).get rfl δ := by
    rcases ok with rfl | rfl <;> lem_rfl
  erw [eq, Carriers.universal_eq]

section Sets
variable (δ : TyEnv 1) (ds : Args t ok .toList δ) (s : @Val 1 (types t ok) δ (set (.param 0)))

theorem choose_mem (ne : ((carriers t ok).elts δ (.param 0) s).Nonempty) :
    choose t ok inputs δ ds s ∈ (carriers t ok).elts δ (.param 0) s := by
  erw [choose_eq]
  exact (carriers t ok).choose_mem δ s inputs.choose ne

theorem choose_singleton (x : (δ 0).carrier) :
    choose t ok inputs δ ds ((carriers t ok).encode δ (.param 0) {x}) = x := by
  have h := choose_mem t ok inputs δ ds ((carriers t ok).encode δ (.param 0) {x})
    (by erw [Carriers.elts_encode]; exact ⟨x, rfl⟩)
  erw [Carriers.elts_encode] at h; exact h

theorem enumerates_iff :
    Sets.Enumerates ((carriers t ok).elts δ (.param 0) s) (toList t ok inputs δ ds s) ↔
      ((carriers t ok).elts δ (.param 0) s).Finite := by
  erw [toList_eq]
  exact ⟨fun h => Sets.enumerates_iff.mp ⟨_, h⟩, (carriers t ok).toList_spec δ s inputs.toList⟩

theorem size_eq_length (ds' : Args t ok .size δ) (fin : ((carriers t ok).elts δ (.param 0) s).Finite) :
    size t ok inputs δ ds' s = (toList t ok inputs δ ds s).length := by
  erw [size_eq]
  exact (carriers t ok).size_eq δ s inputs.size ((enumerates_iff t ok inputs δ ds s).mpr fin)

private abbrev naturals : TyEnv 1 := fun _ => ⟨Nat, 0⟩

-- The singleton and the three-element set from set_extra.lem.
example (args : Args t ok .choose naturals) :
    choose t ok inputs naturals args ((carriers t ok).encode naturals (.param 0) ({6} : Set Nat)) = (6 : Nat) :=
  choose_singleton t ok inputs naturals args (6 : Nat)

private theorem three : Sets.Enumerates ({6, 1, 2} : Set Nat) [6, 1, 2] :=
  ⟨by decide, by simp⟩

example (args : Args t ok .toList naturals) :
    List.Perm (toList t ok inputs naturals args ((carriers t ok).encode naturals (.param 0) ({6, 1, 2} : Set Nat)))
      ([6, 1, 2] : List Nat) := by
  have h := enumerates_iff t ok inputs naturals args ((carriers t ok).encode naturals (.param 0) ({6, 1, 2} : Set Nat))
  erw [Carriers.elts_encode] at h
  exact (h.mpr (Sets.enumerates_iff.mp ⟨_, three⟩)).perm three

end Sets

/-- The comparator is an explicit function argument. There is no class prefix. -/
noncomputable def ordered : Op.ordered.Value (types t ok) :=
  ((exported? t ok inputs .ordered).get (by rcases ok with rfl | rfl <;> lem_rfl)).apply

theorem ordered_hol (a : Imports (types .hol (.inl rfl))) (δ : TyEnv 1) :
    ordered .hol (.inl rfl) a δ = a.ordered δ := by lem_rfl

theorem ordered_isabelle (isa : t = .isabelle) (δ : TyEnv 1) :
    ordered t ok inputs δ = (carriers t ok).ordered inputs.ordered δ := by subst t; lem_rfl

theorem ordered_unique (isa : t = .isabelle) (δ : TyEnv 1)
    (s : @Val 1 (types t ok) δ (set (.param 0)))
    (fin : ((carriers t ok).elts δ (.param 0) s).Finite)
    (le : (δ 0).carrier → (δ 0).carrier → Bool) (xs : List (δ 0).carrier)
    (trans : ∀ x y z, le x y → le y z → le x z) (total : ∀ x y, le x y || le y x)
    (anti : ∀ x y, le x y → le y x → x = y) :
    Sets.Enumerates ((carriers t ok).elts δ (.param 0) s) xs ∧
        xs.Pairwise (fun x y => le x y) ↔ xs = ordered t ok inputs δ le s := by
  rw [ordered_isabelle t ok inputs isa]
  exact (carriers t ok).ordered_spec δ s inputs.ordered fin le xs trans total anti

end Silmaril.Logic.Lem.Library.Collections.Client.Enumeration
