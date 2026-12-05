module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Named.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Axiom.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Named.Defs
import Mathlib.Tactic.IntervalCases

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.Halting.ZFC.Certificates.Godel
open Silmaril.Logic.Halting.ZFC.Certificates
open Silmaril.Logic.SetTheory.Inductive

private theorem analyzePredicate_eq (k code : Nat) :
    analyzePredicate k code = (decodeNamed k code).map (fun p => p.vars.map Fin.val) := by
  have empty : assignmentImages (fun _ : Fin k => (none : Option (Fin 0))) =
      List.replicate k none := by simp [assignmentImages, List.ofFn_const]
  rw [analyzePredicate, ← empty, summarizeNamed_eq]
  cases decodeNamed k code <;> rfl

private theorem name_mem {k : Nat} (name : Fin k) (names : List (Fin k)) :
    name.val ∈ names.map Fin.val ↔ name ∈ names := by
  simp [List.mem_map, Fin.val_inj]

set_option maxHeartbeats 800000 in
theorem namedSchemaCode_eq (k code : Nat) :
    namedSchemaCode k code = ((decodeSchema k code).bind SchemaCertificate.check).map
      (fun parsed => encodeNamed parsed.val) := by
  rcases fields : Nat.unpair (code / 32) with ⟨x, rest⟩
  rcases yz : Nat.unpair rest with ⟨y, last⟩
  rcases zw : Nat.unpair last with ⟨z, tail⟩
  rcases wp : Nat.unpair tail with ⟨w, predicate⟩
  simp only [namedSchemaCode, decodeSchema, unpack, fields, yz, zw, wp]
  generalize tagEq : code % 32 = tag
  have within : tag < 32 := tagEq ▸ Nat.mod_lt code (by decide)
  interval_cases tag <;> try rfl
  · by_cases hx : x < k <;> by_cases hy : y < k <;> by_cases hl : last < k <;>
      simp [fields, yz, distinctNames, decodeName, hx, hy, hl, SchemaCertificate.check, List.nodup_cons, Fin.ext_iff]
    split <;> rfl
  · by_cases hx : x < k <;> by_cases hy : y < k <;> by_cases hz : z < k <;> by_cases hw : w < k <;>
      simp [fields, yz, zw, wp, distinctNames, decodeName, hx, hy, hz, hw, analyzePredicate_eq,
        SchemaCertificate.check, List.nodup_cons, Fin.ext_iff]
    cases hp : decodeNamed k predicate with
    | none => simp
    | some p =>
      have exactCode := encodeNamed_of_decode hp
      simp [← exactCode]
      split <;> rfl
  · by_cases hx : x < k <;> by_cases hy : y < k <;> by_cases hz : z < k <;>
      simp [fields, yz, zw, distinctNames, decodeName, hx, hy, hz, analyzePredicate_eq,
        SchemaCertificate.check, List.nodup_cons, Fin.ext_iff]
    cases hp : decodeNamed k tail with
    | none => simp
    | some p =>
      have exactCode := encodeNamed_of_decode hp
      have freshY : y ∈ p.vars.map Fin.val ↔ (⟨y, hy⟩ : Fin k) ∈ p.vars :=
        name_mem ⟨y, hy⟩ p.vars
      have freshZ : z ∈ p.vars.map Fin.val ↔ (⟨z, hz⟩ : Fin k) ∈ p.vars :=
        name_mem ⟨z, hz⟩ p.vars
      by_cases fresh : (⟨y, hy⟩ : Fin k) ∉ p.vars ∧ (⟨z, hz⟩ : Fin k) ∉ p.vars <;>
        simp [← exactCode, freshY, freshZ, fresh]
      split <;> rfl
  · by_cases hx : x < k <;> by_cases hr : rest < k <;>
      simp [fields, distinctNames, decodeName, hx, hr, SchemaCertificate.check, List.nodup_cons, Fin.ext_iff]
    split <;> rfl
  · by_cases hx : x < k <;> by_cases hy : y < k <;> by_cases hz : z < k <;> by_cases ht : tail < k <;>
      simp [fields, yz, zw, distinctNames, decodeName, hx, hy, hz, ht, SchemaCertificate.check, List.nodup_cons, Fin.ext_iff]
    split <;> rfl
  · by_cases hx : x < k <;> by_cases hy : y < k <;> by_cases hz : z < k <;> by_cases ht : tail < k <;>
      simp [fields, yz, zw, distinctNames, decodeName, hx, hy, hz, ht, SchemaCertificate.check, List.nodup_cons, Fin.ext_iff]
    split <;> rfl
  · by_cases hx : x < k <;> by_cases hy : y < k <;> by_cases hz : z < k <;> by_cases ht : tail < k <;>
      simp [fields, yz, zw, distinctNames, decodeName, hx, hy, hz, ht, SchemaCertificate.check, List.nodup_cons, Fin.ext_iff]
    split <;> rfl
  · by_cases hx : x < k <;> by_cases hy : y < k <;> by_cases hl : last < k <;>
      simp [fields, yz, distinctNames, decodeName, hx, hy, hl, SchemaCertificate.check, List.nodup_cons, Fin.ext_iff]
    split <;> rfl
  · by_cases hx : x < k <;> by_cases hy : y < k <;> by_cases hz : z < k <;> by_cases ht : tail < k <;>
      simp [fields, yz, zw, distinctNames, decodeName, hx, hy, hz, ht, SchemaCertificate.check, List.nodup_cons, Fin.ext_iff]
    split <;> rfl

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
