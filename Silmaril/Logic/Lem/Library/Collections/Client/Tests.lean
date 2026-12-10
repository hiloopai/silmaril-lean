module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Library.Collections.Client.Thms

/-! # A parsed re-export and the exact condition for target agreement -/

namespace Silmaril.Logic.Lem.Library.Collections.Client
open scoped Shallow
open Core

-- Pinned Maybe, Map.map, MapKeyType, lookup, union and representation sites (NOTICES/Lem/LICENSE).
private def spec := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT",
  "maybe.lem" => "type maybe 'a = Nothing | Just of 'a",
  "map.lem" => "open import Basic_classes Maybe
type map 'k 'v
declare isabelle target_rep type map = `Map.map`
declare hol target_rep type map = `fmap`
class ( MapKeyType 'a )
  val {ocaml;coq} mapKeyCompare : 'a -> 'a -> ordering
end
val lookup : forall 'k 'v. MapKeyType 'k => 'k -> map 'k 'v -> maybe 'v
let inline {coq} lookup = lookupBy mapKeyCompare
declare isabelle target_rep function lookup k m = ``m k
declare hol target_rep function lookup k m = `FLOOKUP` m k
val (union) : forall 'k 'v. MapKeyType 'k => map 'k 'v -> map 'k 'v -> map 'k 'v
declare isabelle target_rep function (union) = infix `++`
declare hol target_rep function (union) = `FUNION`",
  "merge.lem" => "include import Map"]

private def linked (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) :=
  spec.standard t (by rcases ok with rfl | rfl <;> lem_rfl)

private def lookup (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) :=
  (Shallow.value? (linked t ok).development ["Merge", "lookup"] Op.lookup.profile.lower).get
    (by rcases ok with rfl | rfl <;> lem_rfl)

private theorem hasLookup (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) :
    (linked t ok).development.files.jobs.any (installs .lookup) := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem lookupKey (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) :
    (lookup t ok).key = Op.lookup.slot.key := by
  rcases ok with rfl | rfl <;> lem_rfl

private def fn (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) :=
  (Shallow.value? (linked t ok).development ["Merge", "union"] Op.mapUnion.profile.lower).get
    (by rcases ok with rfl | rfl <;> lem_rfl)

private theorem present (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) :
    (linked t ok).development.files.jobs.any (installs .mapUnion) := by
  rcases ok with rfl | rfl <;> lem_rfl

private theorem canonical (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) :
    (fn t ok).key = Op.mapUnion.slot.key := by
  rcases ok with rfl | rfl <;> lem_rfl

private abbrev args (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) (δ : TyEnv 2) :=
  @Env 2 _ (linked t ok).prepared.types δ (Op.mapUnion.profile.domains Ty.param)

private theorem effect (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (δ : TyEnv 2) (ds : args t ok δ) (m n : Map.Table (δ 0).carrier (δ 1).carrier) :
    merge (linked t ok) (fn t ok) δ ds m n = if t == .hol then Map.prefer m n else Map.prefer n m :=
  merge_eq _ _ (present t ok) (canonical t ok) δ ds m n

-- Both imports take a MapKeyType prefix. Decode the actual optional
-- result even when both input tables are missing this key.
example (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) (δ : TyEnv 2)
    (getDs mergeDs : args t ok δ) (k : (δ 0).carrier) (m n : Map.Table (δ 0).carrier (δ 1).carrier) :
    read (linked t ok) (lookup t ok) (hasCodec _ (hasLookup t ok)) δ getDs k
      (merge (linked t ok) (fn t ok) δ mergeDs m n) =
      if t == .hol then (m k <|> n k) else (n k <|> m k) := by
  erw [read_eq _ _ _ (hasLookup t ok) (lookupKey t ok), effect]
  split <;> rfl

example (δ : TyEnv 2) (hol : args .hol (.inl rfl) δ) (isa : args .isabelle (.inr rfl) δ)
    (m n : Map.Table (δ 0).carrier (δ 1).carrier) :
    merge (linked .hol (.inl rfl)) (fn .hol (.inl rfl)) δ hol m n =
      merge (linked .isabelle (.inr rfl)) (fn .isabelle (.inr rfl)) δ isa m n ↔
        ∀ k ∈ Map.domain m ∩ Map.domain n, m k = n k := by
  rw [effect, effect]
  exact Map.prefer_comm_iff m n

end Silmaril.Logic.Lem.Library.Collections.Client
