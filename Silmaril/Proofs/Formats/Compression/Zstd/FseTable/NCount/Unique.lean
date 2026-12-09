module

public import Silmaril.Formats.Compression.Zstd.FseTable.NCount.Defs
import Init.Omega

public section

/-! A transmitted normalized-count prefix is determined by its input. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.FseTable.NCount.Unique

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Zstd.FseTable
open Silmaril.Formats.Compression.Zstd.FseTable.NCount

theorem weight_unique {remaining : Nat} {first last last' : LSBReader} {weight weight' : Int}
    (wire : WeightWire remaining first weight last)
    (wire' : WeightWire remaining first weight' last') :
    weight = weight' ∧ last = last' := by
  cases wire with
  | short rd small =>
    cases wire' with
    | short rd' small' =>
      rw [rd] at rd'; simp only [Option.some.injEq, Prod.mk.injEq] at rd'
      obtain ⟨rfl, rfl⟩ := rd'; exact ⟨rfl, rfl⟩
    | long rd' large' _ =>
      rw [rd] at rd'; simp only [Option.some.injEq, Prod.mk.injEq] at rd'
      obtain ⟨rfl, rfl⟩ := rd'; omega
  | long rd large high =>
    cases wire' with
    | short rd' small' =>
      rw [rd] at rd'; simp only [Option.some.injEq, Prod.mk.injEq] at rd'
      obtain ⟨rfl, rfl⟩ := rd'; omega
    | long rd' large' high' =>
      rw [rd] at rd'; simp only [Option.some.injEq, Prod.mk.injEq] at rd'
      obtain ⟨rfl, rfl⟩ := rd'
      rw [high] at high'; simp only [Option.some.injEq, Prod.mk.injEq] at high'
      obtain ⟨rfl, rfl⟩ := high'; exact ⟨rfl, rfl⟩

theorem zeroRun_unique :
    ∀ {first last last' : LSBReader} {count count' : Nat},
      ZeroRunWire first count last → ZeroRunWire first count' last' → count = count' ∧ last = last'
  | _, _, _, _, _, .stop rd small, .stop rd' _ => by
    rw [rd] at rd'; simp only [Option.some.injEq, Prod.mk.injEq] at rd'
    obtain ⟨rfl, rfl⟩ := rd'; exact ⟨rfl, rfl⟩
  | _, _, _, _, _, .stop rd small, .more rd' _ => by
    rw [rd] at rd'; simp only [Option.some.injEq, Prod.mk.injEq] at rd'
    omega
  | _, _, _, _, _, .more rd _, .stop rd' small' => by
    rw [rd] at rd'; simp only [Option.some.injEq, Prod.mk.injEq] at rd'
    omega
  | _, _, _, _, _, .more rd rest, .more rd' rest' => by
    rw [rd] at rd'; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at rd'
    subst rd'
    obtain ⟨rfl, rfl⟩ := zeroRun_unique rest rest'
    exact ⟨rfl, rfl⟩

theorem counts_unique :
    ∀ {remaining : Nat} {first last last' : LSBReader} {weights weights' : List Int},
      CountsWire remaining first weights last → CountsWire remaining first weights' last' →
      weights = weights' ∧ last = last'
  | _, _, _, _, _, _, .done _, .done _ => ⟨rfl, rfl⟩
  | _, _, _, _, _, _, .done _, .nonzero positive _ _ _ _ => by omega
  | _, _, _, _, _, _, .done _, .zeros positive _ _ _ => by omega
  | _, _, _, _, _, _, .nonzero positive _ _ _ _, .done _ => by omega
  | _, _, _, _, _, _, .zeros positive _ _ _, .done _ => by omega
  | _, _, _, _, _, _, .nonzero _ weight nonzero _ rest, .nonzero _ weight' _ _ rest' => by
    obtain ⟨rfl, rfl⟩ := weight_unique weight weight'
    obtain ⟨rfl, rfl⟩ := counts_unique rest rest'
    exact ⟨rfl, rfl⟩
  | _, _, _, _, _, _, .nonzero _ weight nonzero _ _, .zeros _ weight' _ _ => by
    exact absurd (weight_unique weight weight').1 nonzero
  | _, _, _, _, _, _, .zeros _ weight _ _, .nonzero _ weight' nonzero' _ _ => by
    exact absurd (weight_unique weight weight').1.symm nonzero'
  | _, _, _, _, _, _, .zeros _ weight run rest, .zeros _ weight' run' rest' => by
    obtain ⟨-, rfl⟩ := weight_unique weight weight'
    obtain ⟨rfl, rfl⟩ := zeroRun_unique run run'
    obtain ⟨rfl, rfl⟩ := counts_unique rest rest'
    exact ⟨rfl, rfl⟩

/-- With the accuracy log at least 5 (which `Distribution.Valid` requires),
the input determines the whole prefix. -/
theorem prefixWire_unique {input : List UInt8} {result result' : Prefix}
    (wire : PrefixWire input result) (wire' : PrefixWire input result')
    (log : 5 ≤ result.distribution.log) (log' : 5 ≤ result'.distribution.log) :
    result = result' := by
  obtain ⟨used, afterLog, final, split, usedLength, bytes, readLog, counts, rest, bits⟩ := wire
  obtain ⟨used', afterLog', final', split', usedLength', bytes', readLog', counts', rest',
    bits'⟩ := wire'
  rw [readLog] at readLog'
  simp only [Option.some.injEq, Prod.mk.injEq] at readLog'
  obtain ⟨logs, rfl⟩ := readLog'
  have sameLog : result.distribution.log = result'.distribution.log := by omega
  have sizes : result.distribution.size = result'.distribution.size := by
    simp only [Distribution.size, sameLog]
  rw [sizes] at counts
  obtain ⟨weights, rfl⟩ := counts_unique counts counts'
  obtain ⟨⟨l, w⟩, b, n, r⟩ := result
  obtain ⟨⟨l', w'⟩, b', n', r'⟩ := result'
  simp only at sameLog weights rest rest' bits bits' bytes bytes'
  subst sameLog weights
  have sameBits : b = b' := bits.symm.trans bits'
  have sameRest : r = r' := rest.symm.trans rest'
  subst sameBits sameRest
  rw [bytes, bytes']

end Silmaril.Proofs.Formats.Compression.Zstd.FseTable.NCount.Unique
