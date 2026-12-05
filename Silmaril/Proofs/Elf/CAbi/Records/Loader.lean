module

public import Silmaril.Elf.CAbi.Records.Loader.Defs
import Silmaril.Proofs.Elf.CAbi.Records.Dynamic
import Init.Omega

public section

namespace Silmaril.Proofs.Elf.CAbi.Records

open Silmaril.Elf.CAbi.Records
open Silmaril.Elf.Link.DynElf (Rd)

private theorem run_le_bind {α : Type} (r : Nat → Nat → Option Nat) (o w : Nat)
    (f : Nat → Rd α) :
    Rd.run r (Rd.le o w >>= f) = (r o w).bind fun v => Rd.run r (f v) := by
  show Rd.run r (.read o w fun v => Rd.bind (.pure v) f) = _
  simp only [Rd.run, Rd.bind]
  cases r o w <;> rfl

private theorem tag_toNat_eq_zero (t : Int64) :
    t.toUInt64.toNat = 0 ↔ t = Constants.Dynamic.DT_NULL := by
  constructor
  · intro h
    have hu : t.toUInt64 = 0 := UInt64.toNat_inj.mp (by simpa using h)
    have : Int64.ofUInt64 t.toUInt64 = Int64.ofUInt64 0 := by rw [hu]
    exact this
  · intro h; subst h; rfl

private theorem run_bind {α β : Type} (r : Nat → Nat → Option Nat) :
    ∀ (x : Rd α) (f : α → Rd β), Rd.run r (x >>= f) = (Rd.run r x).bind fun a => Rd.run r (f a)
  | .pure _, _ => rfl
  | .fail, _ => rfl
  | .read o w k, f => by
    show Rd.run r (.read o w fun v => Rd.bind (k v) f) = _
    simp only [Rd.run]
    cases r o w with
    | none => rfl
    | some v => exact run_bind r (k v) f

/-- The loader model's `_DYNAMIC` reader, run on a byte buffer, reads exactly the raw entries
of `readArray`, as `(tag, value)` pairs. -/
theorem dynFrom_run (bytes : Bytes) :
    ∀ (o k : Nat), Rd.run bytes.readLE (Silmaril.Elf.Link.DynElf.Elf.dynFrom o k) =
      (Elf64_Dyn.readArray bytes o k).map (List.map Elf64_Dyn.toPair)
  | _, 0 => rfl
  | o, k + 1 => by
    simp only [Silmaril.Elf.Link.DynElf.Elf.dynFrom, Silmaril.Elf.Link.DynElf.Elf.u64,
      Elf64_Dyn.readArray]
    rw [run_le_bind, ← readI64_map_toNat]
    cases Wire.readI64 bytes o with
    | none => rfl
    | some t =>
      by_cases ht : t = Constants.Dynamic.DT_NULL
      · subst ht; simp; rfl
      · have h0 : t.toUInt64.toNat ≠ 0 := fun h => ht ((tag_toNat_eq_zero t).mp h)
        simp only [Option.map_some, Option.bind_some, h0, ite_false]
        rw [run_le_bind, ← readU64_map_toNat]
        cases Wire.readU64 bytes (o + 8) with
        | none => simp [ht]
        | some u =>
          simp only [Option.map_some, Option.bind_some]
          rw [run_bind, dynFrom_run bytes (o + 16) k]
          cases Elf64_Dyn.readArray bytes (o + 16) k <;> simp [ht]; rfl

theorem ofAst?_toAst (d : Elf64_Dyn) : Elf64_Dyn.ofAst? d.toAst = some d := by
  have ht : d.d_tag.toUInt64.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have hu : d.d_un.toNat < 2 ^ 64 := UInt64.toNat_lt _
  simp only [Elf64_Dyn.ofAst?, Elf64_Dyn.toAst, ht, hu, and_self, ite_true, UInt64.ofNat_toNat]

theorem toAst_of_ofAst? {e : Silmaril.Elf.Dyn} {d : Elf64_Dyn} (h : Elf64_Dyn.ofAst? e = some d) :
    d.toAst = e := by
  unfold Elf64_Dyn.ofAst? at h
  by_cases hb : e.tag < 2 ^ 64 ∧ e.val < 2 ^ 64
  · simp only [hb, and_self, ite_true, Option.some.injEq] at h
    subst h
    cases e
    simp only [Elf64_Dyn.toAst, Silmaril.Elf.Dyn.mk.injEq]
    exact ⟨UInt64.toNat_ofNat_of_lt hb.1, UInt64.toNat_ofNat_of_lt hb.2⟩
  · simp only [hb, ite_false] at h
    cases h

/-- The AST's `(tag, val)` entries, as `Silmaril.Elf.Parse.dynamic` builds them from
`dynFrom`, are `toAst` of `readArray`. -/
theorem dynFrom_run_ast (bytes : Bytes) (o k : Nat) :
    (Rd.run bytes.readLE (Silmaril.Elf.Link.DynElf.Elf.dynFrom o k)).map
        (List.map fun (t, v) => (⟨t, v⟩ : Silmaril.Elf.Dyn)) =
      (Elf64_Dyn.readArray bytes o k).map (List.map Elf64_Dyn.toAst) := by
  rw [dynFrom_run]
  cases Elf64_Dyn.readArray bytes o k <;> simp [Elf64_Dyn.toPair, Elf64_Dyn.toAst]

end Silmaril.Proofs.Elf.CAbi.Records
