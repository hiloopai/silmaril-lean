module

public import Silmaril.Computability.Pds.Normalize.Defs
public import Silmaril.Computability.Pds.Checker.Thms
public import Silmaril.Computability.Pds.Store.Uniform.Thms
public import Silmaril.Computability.Pds.RawClass.Defs
import Silmaril.Proofs.Computability.Pds.Normalize

/-!
# Normalizing a valid query's declarations: the theorems

For every query with `Checker.valid q = true`:

* `normQuery q` is valid (`valid_normQuery`), its declarations are duplicate-free
  (`nodup_declDedup`), and it is a `Store.PreparedValid` query (`preparedValid_normQuery`).
  That is the hypothesis `query_machine_uniform` and `wordAccepts_of_caps` need, so they apply
  with no restriction on the raw language.
* Its target automaton accepts exactly what the original's does (`accepts_normQuery`,
  `configSet_normQuery`). The coupling goes through membership of obligation sets only: no
  table internals are compared. So the reachability question is the same
  (`reaches_normQuery`), and `RawClass.rawReach` of the original bits is the normalized query's
  `valid ∧ reaches` (`rawReach_iff_normQuery`).
* Its prepared frame is **no longer** than the original's (`queryFrame_normQuery_le`), so the
  prepared machine run on the normalized frame decides the original query within
  `2 ^ (129 * (n + 1))` transitions, where `n` is the original frame's length
  (`normalized_reaches`).

On canonicality: an original valid edge has `e.targets = canon q.states e.targets`. Its
normalized obligations are `canon S e.targets`, which is canonical for `S` (`canon_canon`) and
equals `declDedup e.targets` (`canon_declDedup`), so a machine can deduplicate inside each edge
instead of re-filtering the declarations. Whole-edge `Nodup` survives because the normalization
is injective on canonical edges (`normEdge_inj`), so no edge deduplication is needed.
-/

public section

namespace Silmaril.Computability.Pds.Normalize

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Store
open Silmaril.Computability.Pds.Stage

variable {α : Type} [DecidableEq α]

/-! ## Stable deduplication -/

theorem mem_declDedup {xs : List α} {x : α} : x ∈ declDedup xs ↔ x ∈ xs :=
  Proofs.Computability.Pds.Normalize.mem_declDedup

theorem nodup_declDedup (xs : List α) : (declDedup xs).Nodup :=
  Proofs.Computability.Pds.Normalize.nodup_declDedup xs

theorem declDedup_sublist (xs : List α) : List.Sublist (declDedup xs) xs :=
  Proofs.Computability.Pds.Normalize.declDedup_sublist xs

theorem declDedup_length_le (xs : List α) : (declDedup xs).length ≤ xs.length :=
  (declDedup_sublist xs).length_le

/-- First-occurrence deduplication commutes with filtering. -/
theorem declDedup_filter (p : α → Bool) (xs : List α) :
    declDedup (xs.filter p) = (declDedup xs).filter p :=
  Proofs.Computability.Pds.Normalize.declDedup_filter p xs

/-! ## Obligations -/

theorem canon_canon (S T : List α) : canon S (canon S T) = canon S T :=
  Proofs.Computability.Pds.Normalize.canon_canon S T

/-- **Streaming form**: on a canonical obligation list, the normalized obligations are the
list's own first occurrences. -/
theorem canon_declDedup {S T : List (Nat ⊕ Nat)} (hT : T = canon S T) :
    canon (declDedup S) T = declDedup T :=
  Proofs.Computability.Pds.Normalize.canon_declDedup hT

/-- The normalized obligations have the same members as the canonical original. -/
theorem mem_normTargets {S T : List (Nat ⊕ Nat)} (hT : T = canon S T) {x : Nat ⊕ Nat} :
    x ∈ canon (declDedup S) T ↔ x ∈ T :=
  Proofs.Computability.Pds.Normalize.mem_normTargets hT

/-- The normalization is injective on canonical edges. -/
theorem normEdge_inj {S : List (Nat ⊕ Nat)} {e e' : Edge (Nat ⊕ Nat) Nat}
    (he : e.targets = canon S e.targets) (he' : e'.targets = canon S e'.targets)
    (h : normEdge (declDedup S) e = normEdge (declDedup S) e') : e = e' :=
  Proofs.Computability.Pds.Normalize.normEdge_inj he he' h

/-! ## Validity and `PreparedValid` -/

theorem valid_normQuery {q : Query} (h : Checker.valid q = true) :
    Checker.valid (normQuery q) = true :=
  Proofs.Computability.Pds.Normalize.valid_normQuery h

/-- A valid query with duplicate-free declarations is a prepared valid one. -/
theorem preparedValid_of_valid {q : Query} (h : Checker.valid q = true) (hnd : q.states.Nodup) :
    PreparedValid q.states q.letters q.system q.automaton q.queryState :=
  Proofs.Computability.Pds.Normalize.preparedValid_of_valid h hnd

/-- **Every valid query normalizes to a prepared valid one.** -/
theorem preparedValid_normQuery {q : Query} (h : Checker.valid q = true) :
    PreparedValid (normQuery q).states q.letters q.system (normQuery q).automaton q.queryState :=
  Proofs.Computability.Pds.Normalize.preparedValid_normQuery h

/-! ## The same question -/

theorem accepts_normQuery {q : Query} (h : Checker.valid q = true) {s : Nat ⊕ Nat}
    {w : List Nat} : (normQuery q).automaton.Accepts s w ↔ q.automaton.Accepts s w :=
  Proofs.Computability.Pds.Normalize.accepts_normQuery h

theorem configSet_normQuery {q : Query} (h : Checker.valid q = true) :
    configSet (normQuery q).automaton = configSet q.automaton :=
  Proofs.Computability.Pds.Normalize.configSet_normQuery h

/-- **Reachability is unchanged.** -/
theorem reaches_normQuery {q : Query} (h : Checker.valid q = true) :
    (normQuery q).system.Reaches (configSet (normQuery q).automaton)
        (Checker.queryConfig (normQuery q))
      ↔ q.system.Reaches (configSet q.automaton) (Checker.queryConfig q) :=
  Proofs.Computability.Pds.Normalize.reaches_normQuery h

/-- **The raw language is untouched**: raw bits are in `rawReach` exactly when they decode to a
query whose normalization is valid and reaches, and the original is valid. -/
theorem rawReach_iff_normQuery (bs : List Bool) :
    RawClass.rawReach bs ↔ ∃ q, Raw.rawQuery bs = some q ∧ Checker.valid q = true ∧
      Checker.valid (normQuery q) = true ∧
      (normQuery q).system.Reaches (configSet (normQuery q).automaton)
        (Checker.queryConfig (normQuery q)) :=
  ⟨fun ⟨q, hq, hv, hr⟩ => ⟨q, hq, hv, valid_normQuery hv, (reaches_normQuery hv).mpr hr⟩,
    fun ⟨q, hq, hv, _, hr⟩ => ⟨q, hq, hv, (reaches_normQuery hv).mp hr⟩⟩

/-! ## Sizes -/

/-- **The normalized prepared frame is no longer than the original.** -/
theorem queryFrame_normQuery_le {q : Query} (h : Checker.valid q = true) (q0 : Nat ⊕ Nat)
    (word : List Nat) (trailer : List WSym) :
    (queryFrame (normQuery q).states q.system (normQuery q).automaton q.letters q0 word
        trailer).length ≤
      (queryFrame q.states q.system q.automaton q.letters q0 word trailer).length :=
  Proofs.Computability.Pds.Normalize.queryFrame_normQuery_le h q0 word trailer

/-- **The prepared machine on the normalized frame decides the original query**, within
`2 ^ (129 * (n + 1))` transitions, where `n` is the **original** frame's length. -/
theorem normalized_reaches {q : Query} (h : Checker.valid q = true) (trailer : List WSym)
    (w : WSt) :
    ∃ (j : Nat) (w' : WSt) (b : Bool),
      j ≤ 2 ^ (129 * ((queryFrame q.states q.system q.automaton q.letters q.queryState q.stack
        trailer).length + 1)) ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] [] (queryFrame (normQuery q).states q.system
          (normQuery q).automaton q.letters q.queryState q.stack trailer) [] [] [] [] []))
        (whlt w' (wska [bitSym b] [] (stateStore q.final) [] trailer [] [] [] [] [])) ∧
      (b = true ↔ q.system.Reaches (configSet q.automaton) (Checker.queryConfig q)) :=
  Proofs.Computability.Pds.Normalize.normalized_reaches h trailer w

end Silmaril.Computability.Pds.Normalize

end
