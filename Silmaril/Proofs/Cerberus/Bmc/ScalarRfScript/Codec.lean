module

public import Silmaril.Cerberus.Bmc.ScalarRfScript.Defs
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Mathlib.Data.List.FinRange

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.ScalarRfScript

open Silmaril.Cerberus.Bmc
open CoreVariadic ScalarRfScript Silmaril.Logic.Smt

private theorem valueName_inj : Function.Injective valueName := by
  intro a b h
  have he := congrArg (fun s => WitnessSmt.nameIndex (String.ofList s.toList.tail)) h
  simpa [valueName, WitnessSmt.nameIndex_name] using he

private theorem names_disjoint (a b : Nat) : WitnessSmt.name a ≠ valueName b := by
  intro h
  have e := congrArg (fun s => s.toList.head?) h
  simp [WitnessSmt.name, valueName] at e

theorem declarations_nodup (n : Nat) : ((declarations n).map Prod.fst).Nodup := by
  rw [declarations, List.map_append, List.nodup_append]
  refine ⟨WitnessSmt.declarations_nodup n, ?_, ?_⟩
  · unfold valueDecls
    rw [List.map_ofFn, List.nodup_ofFn]
    intro i j h
    exact Fin.ext (valueName_inj h)
  · intro a ha b hb
    obtain ⟨⟨_, _⟩, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨_, _⟩, hj, rfl⟩ := List.mem_map.mp hb
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hi
    obtain ⟨l, hl⟩ := List.mem_ofFn.mp hj
    have hi := congrArg Prod.fst hk
    have hj := congrArg Prod.fst hl
    exact hi ▸ hj ▸ names_disjoint k.val l.val

theorem old_decl {n : Nat} {d : String × Ty} (h : d ∈ WitnessSmt.declarations n) : d ∈ declarations n :=
  List.mem_append_left _ h

private theorem value_decl {n k : Nat} (h : k < n+n+n+n) :
    (valueName k, valueSort n k) ∈ declarations n :=
  List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨k, h⟩, rfl⟩)

private theorem val_var {n k : Nat} (h : k < n+n+n+n) (ρ : Model) :
    (Term.var (valueName k)).eval (declarations n) ρ = some (ρ (valueName k)) := by
  have hm : (declarations n).any (fun d => d.1 == valueName k) = true :=
    List.any_eq_true.mpr ⟨_, value_decl h, by simp⟩
  simp [Term.eval, hm]

private theorem slot_bool {n k : Nat} {ρ : Model} (h : Sorted n ρ) (hk : k < n+n) :
    ∃ b, ρ (valueName k) = .bool b := by
  have hs := List.all_eq_true.mp h _ (value_decl (by omega : k < n+n+n+n))
  simp [valueSort, hk] at hs
  cases he : ρ (valueName k) <;> simp_all [Val.hasSort]

private theorem slot_int {n k : Nat} {ρ : Model} (h : Sorted n ρ) (hk : n+n ≤ k) (ht : k < n+n+n+n) :
    ∃ z, ρ (valueName k) = .int z := by
  have hs := List.all_eq_true.mp h _ (value_decl ht)
  simp [valueSort, Nat.not_lt.mpr hk] at hs
  cases he : ρ (valueName k) <;> simp_all [Val.hasSort]

theorem decode_agrees {n : Nat} {ρ : Model} (h : Sorted n ρ) (active : Fin n → Bool) :
    (inputs active).Agrees (declarations n) ρ active (decodeValues n ρ) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro i
    obtain ⟨b, hb⟩ := slot_bool h (show i.val < n+n by omega)
    obtain ⟨z, hz⟩ := slot_int h (show n+n ≤ n+n+i.val by omega) (by omega)
    refine ⟨b, z, (val_var (by omega) ρ).trans (congrArg some hb),
      (val_var (by omega) ρ).trans (congrArg some hz), ?_⟩
    cases b <;> simp [decodeValues, hb, hz, readCell]
  · intro i
    obtain ⟨b, hb⟩ := slot_bool h (show n+i.val < n+n by omega)
    obtain ⟨z, hz⟩ := slot_int h (show n+n ≤ n+n+n+i.val by omega) (by omega)
    refine ⟨b, z, (val_var (by omega) ρ).trans (congrArg some hb),
      (val_var (by omega) ρ).trans (congrArg some hz), ?_⟩
    cases b <;> simp [decodeValues, hb, hz, readCell]

private theorem encode_witness_name {n : Nat} (w : WitnessSmt.Choices n) (values : ScalarValues n) (k : Nat) :
    encode w values (WitnessSmt.name k) = WitnessSmt.encode w (WitnessSmt.name k) := by
  simp [encode, WitnessSmt.name]

private theorem encode_value_name {n : Nat} (w : WitnessSmt.Choices n) (values : ScalarValues n) (k : Nat) :
    encode w values (valueName k) = encodeSlot values k := by
  simp [encode, valueName, WitnessSmt.nameIndex_name]

theorem encode_represents {n : Nat} (w : WitnessSmt.Choices n) (values : ScalarValues n) :
    WitnessSmt.Represents (encode w values) w :=
  ⟨fun i => (encode_witness_name w values _).trans ((WitnessSmt.encode_represents w).rf i),
    fun i => (encode_witness_name w values _).trans ((WitnessSmt.encode_represents w).clock i)⟩

theorem encode_sorted {n : Nat} (w : WitnessSmt.Choices n) (values : ScalarValues n) : Sorted n (encode w values) := by
  apply List.all_eq_true.mpr
  intro d hd
  rcases List.mem_append.mp hd with ho | hv
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ho
    simpa only [encode_witness_name] using List.all_eq_true.mp (WitnessSmt.encode_wellTyped w) _ ho
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
    rw [encode_value_name]
    have h₄ := k.isLt
    by_cases h₁ : k.val < n
    · simp [encodeSlot, valueSort, h₁, show k.val < n+n by omega, Val.hasSort]
    · by_cases h₂ : k.val < n+n
      · simp [encodeSlot, valueSort, h₁, h₂, Val.hasSort]
      · by_cases h₃ : k.val < n+n+n <;> simp [encodeSlot, valueSort, h₁, h₂, h₃, h₄, Val.hasSort]

theorem decode_encode {n : Nat} (w : WitnessSmt.Choices n) (values : ScalarValues n) :
    decodeValues n (encode w values) = values := by
  cases values with
  | mk r s =>
    unfold decodeValues
    congr 1
    · funext i
      have h₁ : ¬ n+n+i.val < n := by omega
      have h₂ : ¬ n+n+i.val < n+n := by omega
      have h₃ : n+n+i.val < n+n+n := by omega
      simp only [encode_value_name, encodeSlot, i.isLt, h₁, h₂, h₃, dite_true, dite_false,
        Nat.add_sub_cancel_left]
      cases r i <;> rfl
    · funext i
      have h₁ : ¬ n+i.val < n := by omega
      have h₂ : n+i.val < n+n := by omega
      have h₃ : ¬ n+n+n+i.val < n := by omega
      have h₄ : ¬ n+n+n+i.val < n+n := by omega
      have h₅ : ¬ n+n+n+i.val < n+n+n := by omega
      have h₆ : n+n+n+i.val < n+n+n+n := by omega
      simp only [encode_value_name, encodeSlot, h₁, h₂, h₃, h₄, h₅, h₆,
        dite_true, dite_false, Nat.add_sub_cancel_left]
      cases s i <;> rfl

end Silmaril.Proofs.Cerberus.Bmc.ScalarRfScript
