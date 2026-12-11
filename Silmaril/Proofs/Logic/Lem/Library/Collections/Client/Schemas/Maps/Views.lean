module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Views
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Maps.Model

/-! # Finite views of characteristic functions -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Proofs
open Core Elaboration Literals
local notation "ε" => (Fin.elim0 : TyEnv 0)
local notation "η " i:arg => (@Recursion.emptyEnv (types (Input.base i)) 0 ε)
local notation "E " i:arg u:arg => (@Term.eval _ (types (Input.base i)) _ (Input.model i) ε _ _ _ u (η i))
variable {w : World} (i : Input w)

theorem graph_exact (m : Finite Bool) : Map.graph (Map.read m) = ↑(entries m) := by
  ext ⟨k,v⟩
  simp only [Map.graph, Set.mem_ofPred_eq, Map.read, entries, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, and_true]
  exact ⟨fun h => ⟨Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some h), h⟩, And.right⟩

theorem keys_exact {V} (m : Finite V) : (fun k => (Map.read m k).isSome) = Sets.char ↑m.keys := by
  apply (Sets.equal_iff ..).mpr
  rw [Sets.elements_char]
  exact Set.ext fun k => Finmap.lookup_isSome.trans Finmap.mem_keys.symm

theorem char_inj {A : Type} : Function.Injective (fun s : Finset A => Sets.char (s : Set A)) := by
  intro x y eq
  exact Finset.coe_injective (by simpa only [Sets.elements_char] using congrArg Sets.elements eq)

theorem display_value {a : Ty 0} [DecidableEq (i.val a)] (test : Test i a) (xs : List (Atom i a)) :
    i.v (displayTerm i test xs) = Sets.char (↑(xs.map Read.out).toFinset : Set (i.val a)) := by
  let _ := types i.base
  let k := box i.same i.sets
  let body : Closed w (Sugar.setTy a) :=
    if xs.isEmpty then .lam (.bool false) else i.L.setLiteral test (xs.map Read.term)
  change (E i k.write) (i.v body) = _
  erw [k.write_eq]
  change i.v body = _
  apply (Sets.equal_iff ..).mpr
  rw [Sets.elements_char]
  ext y
  change i.v body y = true ↔ y ∈ (xs.map Read.out).toFinset
  rw [List.mem_toFinset, ← values i xs, List.mem_map]
  cases xs with
  | nil => simp [body, Input.v, Term.value, Term.eval]
  | cons x xs => exact Sugar.eval_setLiteral i.L ε (η i) test _ y

theorem size_value (u : Slot i .size) (dict : Closed w .bool) (xs : View i .nat) :
    i.v (lem_app% (size u.val .nat) [dict, xs.term]) = xs.out.card := by
  let _ := types i.base
  obtain ⟨_, h, _⟩ := i.installed .size u.property
  obtain ⟨off, ok, _⟩ := Option.map_eq_some_iff.mp h
  have law := imported u (f := (carriers i.base).size off) (by
    change (i.off .size).map _ = _
    rw [ok]; rfl)
  have eq := eq_of_heq ((ref₂ u.val .nat .nat).eval_term rfl i.model ε (η i))
  change (E i ((ref₂ u.val .nat .nat).term rfl)) (i.v dict) (i.v xs.term) = _
  erw [eq, law, xs.law]
  classical
  let s : Finset Nat := xs.out
  change (if (Sets.elements (Sets.char (s : Set Nat))).Finite then
    (Sets.elements (Sets.char (s : Set Nat))).ncard else _) = s.card
  rw [Sets.elements_char]
  exact (ite_eq_left s.finite_toSet).trans (Set.ncard_coe_finset s)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Proofs
