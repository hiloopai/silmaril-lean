module

import Silmaril.Logic.Lem.Library.Collections.Catalog.Thms
import Silmaril.Logic.Lem.Library.Collections.Adapter.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Kernel replay of Set_helpers with an arbitrary totalization -/

namespace Silmaril.Logic.Lem.Library.Collections
open Core Elaboration
open scoped Shallow

-- All declarations of library/set_helpers.lem at 3802cb0 (NOTICES/Lem/LICENSE).
-- Its five imports are header slices. Client is a local re-export.
private def spec := lem_files% [
  "bool.lem" => "declare {isabelle;hol;ocaml;coq} rename module = lem_bool",
  "basic_classes.lem" => "type ordering = LT | EQ | GT",
  "maybe.lem" => "declare {hol;isabelle;ocaml;coq} rename module = lem_maybe
open import Bool Basic_classes Function",
  "function.lem" => "open import Bool Basic_classes
declare {isabelle;hol;ocaml;coq} rename module = lem_function",
  "num.lem" => "declare {isabelle;ocaml;hol;coq} rename module = lem_num
open import Bool Basic_classes",
  "set_helpers.lem" => "open import Bool Basic_classes Maybe Function Num
declare {isabelle;hol;ocaml;coq} rename module = lem_set_helpers
open import {coq} `Coq.Lists.List`
val fold : forall 'a 'b. ('a -> 'b -> 'b) -> set 'a -> 'b -> 'b
declare compile_message fold = \"fold is non-deterministic because the order of the iteration is unclear. Its result may differ between different backends. It may even not be a logical function, because the result may depend on the low-level representation of sets and be different for two representations of the same set.\"
declare hol      target_rep function fold = `ITSET`
declare isabelle target_rep function fold f A q = `Finite_Set.fold` f q A
declare ocaml    target_rep function fold = `Pset.fold`
declare coq      target_rep function fold = `set_fold`",
  "client.lem" => "include import Set_helpers"]

private def prep (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) :=
  (Shallow.success (Standard.prepare t spec.val) (by rcases ok with rfl | rfl <;> lem_rfl)).val

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

private abbrev D := (prep t ok).types
private theorem h : Carriers (D t ok) := ⟨(prep t ok).sets, (prep t ok).maps⟩

private def shared (lib : Supply (D t ok)) :=
  let p := prep t ok
  (over lib p.adapter p.classes (some ⟨p.maps⟩)).hooks

private def residual (off : Op.fold.Value (D t ok)) : Supply (D t ok)
  | .fold => some off
  | _ => none

private noncomputable def lib (off : Op.fold.Value (D t ok)) :=
  Supply.supplement (prep t ok).collections
    ((h t ok).mathematical t (prep t ok).results? (residual t ok off))

-- A supplement cannot impersonate an absent Maybe codec or change
-- the bias of the selected prover's map union.
example {T : TypeModel} (cs : Carriers T) (extra : Supply T) :
    Supply.supplement (cs.executable t none) extra .lookup = none ∧
    Supply.supplement (cs.executable t none) extra .mapUnion = some (cs.mapUnion t) := ⟨rfl, rfl⟩

private noncomputable def linked (off : Op.fold.Value (D t ok)) :=
  spec.link _ _ (shared t ok (lib t ok off)) (by rcases ok with rfl | rfl <;> lem_rfl)

private noncomputable def exported (off : Op.fold.Value (D t ok)) :=
  (Shallow.value? (linked t ok off).development ["Client", "fold"] Op.fold.profile.lower).get
    (by rcases ok with rfl | rfl <;> lem_rfl)

private theorem importedFold
    (off : Op.fold.Value (D t ok)) (δ : TyEnv 2) : (exported t ok off).apply δ = (h t ok).fold off δ := by
  rcases ok with rfl | rfl <;> lem_rfl

example (off : Op.fold.Value (D t ok))
    (δ : TyEnv 2) (f : (δ 0).carrier → (δ 1).carrier → (δ 1).carrier) [LeftCommutative f]
    (s : @Val 2 (D t ok) δ (set (.param 0))) (z : (δ 1).carrier) (xs : List (δ 0).carrier)
    (enum : Sets.Enumerates ((h t ok).elts δ (.param 0) s) xs) :
    (exported t ok off).apply δ f s z = xs.foldr f z := by
  erw [importedFold]
  exact Sets.folds_unique f ((h t ok).fold_spec off δ f s (Sets.enumerates_iff.mp ⟨xs, enum⟩) z) ⟨xs, enum, rfl⟩

-- Apply the imported fold to the update action of Map_extra.fromSet.
-- This law does not require an order on the keys or values.
private def tableEnv (K V : HOL.Pointed) : TyEnv 2 :=
  Fin.cases K (fun _ => ⟨Map.Table K.carrier V.carrier, Map.empty⟩)

example (off : Op.fold.Value (D t ok)) (K V : HOL.Pointed) [DecidableEq K.carrier]
    (f : K.carrier → V.carrier) (s : @Val 2 (D t ok) (tableEnv K V) (set (.param 0)))
    (fin : ((h t ok).elts (tableEnv K V) (.param 0) s).Finite) (k : K.carrier) (v : V.carrier) :
    (exported t ok off).apply (tableEnv K V) (fun (j : K.carrier) => Map.insert j (f j)) s Map.empty k = some v ↔
      k ∈ (h t ok).elts (tableEnv K V) (.param 0) s ∧ f k = v := by
  erw [importedFold]
  exact Sets.fromSet_lookup f _ ((h t ok).fold_spec off (tableEnv K V) _ s fin Map.empty) k v

end Silmaril.Logic.Lem.Library.Collections
