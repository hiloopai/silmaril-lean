module

public import Silmaril.Logic.Lem.Library.Collections.Catalog.Logical
public import Silmaril.Logic.Lem.Library.Collections.Map.Thms
import Silmaril.Proofs.Logic.Lem.Library.Collections.Catalog

/-! # Decoded equations of the prover collection interpretations -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Supply

variable {D : Core.TypeModel} (base extra : Supply D) {o : Op}

@[simp] theorem supplement_lookup : supplement base extra .lookup = base .lookup := rfl

theorem supplement_preserves {f : o.Value D} (given : base o = some f) :
    supplement base extra o = some f := by simp [supplement, given]

theorem supplement_missing (missing : base o = none) (other : o ≠ .lookup) :
    supplement base extra o = extra o := by simp [supplement, missing, other]

@[simp] theorem supplement_none : supplement base (fun _ => none) = base := by
  funext o
  simp [supplement]

/-- Agreement requires equality of the actual optional interpretations
at every open slot. Matching source identities alone is insufficient. -/
theorem supplement_eq_iff (rhs : Supply D) :
    supplement base extra = supplement base rhs ↔
      ∀ o, o ≠ .lookup → base o = none → extra o = rhs o := by
  rw [funext_iff]
  apply forall_congr'; intro o
  by_cases key : o = .lookup <;> cases h : base o <;> simp [supplement, key, h]

end Silmaril.Logic.Lem.Library.Collections.Supply

namespace Silmaril.Logic.Lem.Library.Collections.Carriers
open Core

variable {D : TypeModel} (h : Carriers D) (t : Surface.Target) (r : Option (Indreln.Source.Adapter.Results D))

theorem extends_exec {o : Op} {v : o.Value D} (imports : Supply D)
    (found : h.executable t r o = some v) : h.mathematical t r imports o = some v :=
  Proofs.extends_exec h t r imports found

/-- Full and executable modes can share one installer and codec. -/
theorem supplement_mathematical (imports : Supply D) :
    Supply.supplement (h.executable t r) (h.mathematical t r imports) = h.mathematical t r imports :=
  Proofs.supplement_mathematical h t r imports

theorem available (o : Op) (imports : Supply D) :
    (h.mathematical t r imports o).isSome =
      match o.needs t with
      | .internal => true
      | .maybeCodec => r.isSome
      | .offDomain | .foreign => (imports o).isSome :=
  Proofs.available h t r o imports

theorem foreign_eq {o : Op} (imports : Supply D) (foreign : o.needs t = .foreign) :
    h.mathematical t r imports o = imports o :=
  Proofs.foreign_eq h t r imports foreign

local notation "a" => Ty.param 0
local notation "b" => Ty.param 1
local notation "c" => Ty.param 2
local notation "pair" => Ty.prod (Ty.param 0) (Ty.param 0)

@[simp] theorem elts_encode {n} (δ : TyEnv n) (x : Ty n) (s : Set (Val δ x)) :
    h.elts δ x (h.encode δ x s) = s := by simp [elts, encode]

@[simp] theorem encode_elts {n} (δ : TyEnv n) (x : Ty n) (s : Val δ (set x)) :
    h.encode δ x (h.elts δ x s) = s := by simp [elts, encode]

section Sets
variable (δ : TyEnv 1) (s u : Val δ (set a))

theorem empty_eq : h.elts δ a ((h.executable t r .empty).get rfl δ) = ∅ := by
  simp only [elts, executable, Option.get, Equiv.apply_symm_apply]
  ext; simp [Sets.elements]

theorem universal_eq : h.elts δ a ((h.executable t r .universal).get rfl δ) = Set.univ := by
  simp only [elts, executable, Option.get, Equiv.apply_symm_apply]
  ext; simp [Sets.elements]

theorem member_iff (x : Val δ a) :
    (h.executable t r .member).get rfl δ x s = true ↔ x ∈ h.elts δ a s := Iff.rfl

theorem union_eq :
    h.elts δ a ((h.executable t r .union).get rfl δ s u) = h.elts δ a s ∪ h.elts δ a u := by
  simp only [executable, Option.get, elts, Equiv.apply_symm_apply, Sets.union_eq]

theorem inter_eq :
    h.elts δ a ((h.executable t r .inter).get rfl δ s u) = h.elts δ a s ∩ h.elts δ a u := by
  simp only [executable, Option.get, elts, Equiv.apply_symm_apply, Sets.inter_eq]

theorem diff_eq :
    h.elts δ a ((h.executable t r .diff).get rfl δ s u) = h.elts δ a s \ h.elts δ a u := by
  simp only [executable, Option.get, elts, Equiv.apply_symm_apply, Sets.diff_eq]

theorem insert_eq (x : Val δ a) :
    h.elts δ a (h.insert δ x s) = {x} ∪ h.elts δ a s := by
  classical
  simp only [insert, elts, Equiv.apply_symm_apply, Sets.insert_eq]

theorem fromList_eq (xs : List (Val δ a)) :
    h.elts δ a (h.fromList δ xs) = {x | x ∈ xs} := by
  classical
  simp only [fromList, elts, Equiv.apply_symm_apply, Sets.fromList_eq]

theorem subset_iff : h.subset δ s u = true ↔ h.elts δ a s ⊆ h.elts δ a u := by classical exact decide_eq_true_iff

theorem proper_iff : h.proper δ s u = true ↔ h.elts δ a s ⊂ h.elts δ a u := by classical exact decide_eq_true_iff

theorem finite_iff : h.finite δ s = true ↔ (h.elts δ a s).Finite := by classical exact decide_eq_true_iff

theorem choose_mem (off : Op.choose.Value D) (ne : (h.elts δ a s).Nonempty) :
    h.choose off δ s ∈ h.elts δ a s := by
  unfold choose
  erw [dite_eq_left ne]
  exact Sets.choose_mem ne

theorem toList_spec (off : Op.toList.Value D) (fin : (h.elts δ a s).Finite) :
    Sets.Enumerates (h.elts δ a s) (h.toList off δ s) := by
  unfold toList
  erw [dite_eq_left fin]
  exact Sets.enumerate_spec fin

theorem size_eq (off : Op.size.Value D) {xs : List (Val δ a)} (hx : Sets.Enumerates (h.elts δ a s) xs) :
    h.size off δ s = xs.length := by
  unfold size
  erw [ite_eq_left (Sets.enumerates_iff.mp ⟨xs, hx⟩)]
  exact hx.length.symm

theorem ordered_spec (off : Op.ordered.Value D) (fin : (h.elts δ a s).Finite)
    (le : Val δ a → Val δ a → Bool) (xs : List (Val δ a))
    (trans : ∀ x y z, le x y → le y z → le x z) (total : ∀ x y, le x y || le y x)
    (anti : ∀ x y, le x y → le y x → x = y) :
    Sets.Enumerates (h.elts δ a s) xs ∧ xs.Pairwise (fun x y => le x y) ↔ xs = h.ordered off δ le s := by
  unfold ordered
  erw [dite_eq_left fin]
  exact Sets.ordered_unique fin le trans total anti

theorem relId_eq : h.elts δ pair (h.relId δ) = {p | p.1 = p.2} := h.elts_encode ..

theorem closure_eq (g : Val δ (rel a)) :
    h.elts δ pair (h.closure δ g) = Sets.closure (h.elts δ pair g) := h.elts_encode ..

end Sets

section Maps
variable (δ : TyEnv 2) (m n : Val δ (mapTy a b)) (k j : Val δ a) (v : Val δ b)

theorem mapEmpty_eq : h.table δ a b ((h.executable t r .mapEmpty).get rfl δ) = Map.empty :=
  Equiv.apply_symm_apply ..

theorem lookup_eq (codec : Indreln.Source.Adapter.Results D) :
    (codec.maybeAt δ b).symm (h.lookup codec δ k m) = h.table δ a b m k :=
  Equiv.symm_apply_apply ..

theorem mapUnion_eq :
    h.table δ a b (h.mapUnion t δ m n) =
      if t == .hol then Map.prefer (h.table δ a b m) (h.table δ a b n)
      else Map.prefer (h.table δ a b n) (h.table δ a b m) := Equiv.apply_symm_apply ..

theorem mapInsert_eq [DecidableEq (Val δ a)] :
    h.table δ a b (h.mapInsert δ k v m) j = if j = k then some v else h.table δ a b m j := by
  simp [mapInsert, Map.insert, Function.update_apply]

theorem delete_eq [DecidableEq (Val δ a)] :
    h.table δ a b (h.delete δ k m) j = if j = k then none else h.table δ a b m j := by
  simp [delete, Map.delete, Function.update_apply]

theorem domain_eq :
    h.elts δ a ((h.executable t r .domain).get rfl δ m) = Map.domain (h.table δ a b m) := by
  simp only [elts, executable, Option.get, Equiv.apply_symm_apply]
  rfl

theorem graph_eq : h.elts δ (.prod a b) (h.graph δ m) = Map.graph (h.table δ a b m) := h.elts_encode ..

theorem range_eq : h.elts δ b (h.range δ m) = Map.range (h.table δ a b m) := h.elts_encode ..

theorem entries_spec (off : Op.entries.Value D) (fin : (Map.domain (h.table δ a b m)).Finite) :
    Sets.Enumerates (Map.graph (h.table δ a b m)) (h.entries off δ m) := by
  unfold entries
  erw [dite_eq_left ((Map.finite_graph_iff _).mpr fin)]
  exact Sets.enumerate_spec _

end Maps

theorem map_eq (δ : TyEnv 3) (m : Val δ (mapTy a b)) (f : Val δ b → Val δ c) :
    h.table δ a c ((h.executable t r .map).get rfl δ f m) = Map.image (fun _ => f) (h.table δ a b m) :=
  Equiv.apply_symm_apply ..

theorem mapi_eq (δ : TyEnv 3) (m : Val δ (mapTy a b)) (f : Val δ a → Val δ b → Val δ c) :
    h.table δ a c ((h.executable t r .mapi).get rfl δ f m) = Map.image f (h.table δ a b m) :=
  Equiv.apply_symm_apply ..

theorem fold_spec (off : Op.fold.Value D) (δ : TyEnv 2) (f : Val δ a → Val δ b → Val δ b)
    (s : Val δ (set a)) (fin : (h.elts δ a s).Finite) (z : Val δ b) :
    Sets.Folds f (h.elts δ a s) z (h.fold off δ f s z) := by
  unfold fold
  erw [dite_eq_left fin]
  exact ⟨_, Sets.enumerate_spec fin, rfl⟩

end Silmaril.Logic.Lem.Library.Collections.Carriers
