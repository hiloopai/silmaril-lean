module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Library.Collections.Client.Thms

/-! # A parsed re-export and the exact condition for target agreement -/

namespace Silmaril.Logic.Lem.Library.Collections.Client
open scoped Shallow
open Core

-- Pinned Map.map, MapKeyType, union and representation sites (NOTICES/Lem/LICENSE).
private def spec := lem_files% [
  "basic_classes.lem" => "type ordering = LT | EQ | GT",
  "map.lem" => "open import Basic_classes
type map 'k 'v
declare isabelle target_rep type map = `Map.map`
declare hol target_rep type map = `fmap`
class ( MapKeyType 'a )
  val {ocaml;coq} mapKeyCompare : 'a -> 'a -> ordering
end
val (union) : forall 'k 'v. MapKeyType 'k => map 'k 'v -> map 'k 'v -> map 'k 'v
declare isabelle target_rep function (union) = infix `++`
declare hol target_rep function (union) = `FUNION`",
  "merge.lem" => "include import Map"]

private def linked (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) :=
  spec.standard t (by rcases ok with rfl | rfl <;> lem_rfl)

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

example (δ : TyEnv 2) (hol : args .hol (.inl rfl) δ) (isa : args .isabelle (.inr rfl) δ)
    (m n : Map.Table (δ 0).carrier (δ 1).carrier) :
    merge (linked .hol (.inl rfl)) (fn .hol (.inl rfl)) δ hol m n =
      merge (linked .isabelle (.inr rfl)) (fn .isabelle (.inr rfl)) δ isa m n ↔
        ∀ k ∈ Map.domain m ∩ Map.domain n, m k = n k := by
  rw [effect, effect]
  exact Map.prefer_comm_iff m n

end Silmaril.Logic.Lem.Library.Collections.Client
