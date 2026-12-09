module

public import Silmaril.Cerberus.Bmc.WitnessSmt.Defs
public import Init.Data.List.Nat.Pairwise

public section
namespace Silmaril.Cerberus.Bmc.WitnessSmt.Proofs

open Silmaril.Logic.Smt

@[simp] theorem nameIndex_name (i : Nat) : nameIndex (name i) = i := by
  simp [nameIndex, name, Nat.ofDigitChars_ten_toDigits]

theorem nodup_declarations (n : Nat) : ((declarations n).map Prod.fst).Nodup := by
  change ((List.ofFn (fun i : Fin (n+n) => (name i.val, Ty.int))).map Prod.fst).Nodup
  rw [List.map_ofFn]
  change (List.ofFn (fun i : Fin (n+n) => name i.val)).Pairwise (· ≠ ·)
  simpa only [List.finRange, List.map_ofFn, Function.comp_def] using
    (List.nodup_finRange (n+n)).map (S := (· ≠ ·)) (fun i : Fin (n+n) => name i.val)
      (fun a b hab he => hab (Fin.ext (by simpa using congrArg nameIndex he)))

theorem mem_decl {n k : Nat} (hk : k < n+n) : (name k, Ty.int) ∈ declarations n :=
  List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩

theorem model_int {n k : Nat} {ρ : Model} (hs : WellTyped n ρ) (hk : k < n+n) :
    ρ (name k) = .int (readInt ρ (name k)) := by
  have h := List.all_eq_true.mp hs (name k, Ty.int) (mem_decl hk)
  change (ρ (name k)).hasSort .int = true at h
  cases he : ρ (name k) <;> simp_all [readInt, Val.hasSort]

theorem encode_typed {n : Nat} (w : Choices n) : WellTyped n (encode w) := by
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
  simp only [encode, nameIndex_name]
  split <;> try rfl
  split <;> rfl

theorem encode_represents {n : Nat} (w : Choices n) : Represents (encode w) w := by
  constructor
  · intro i
    simp [encode, i.isLt]
  · intro i
    have hn : ¬ n + i.val < n := by omega
    simp [encode, hn, i.isLt]

theorem represents_range {n : Nat} {w : Choices n} {ρ : Model} (h : Represents ρ w) : @InRange n ρ := by
  intro i
  simp [readInt, h.rf i, (w.rf i).isLt]

theorem decode_represents {n : Nat} {ρ : Model} (hs : WellTyped n ρ) (hr : @InRange n ρ) :
    Represents ρ (decode ρ hr) := by
  constructor
  · intro i
    have hi := hr i
    have hk : i.val < n+n := by omega
    rw [model_int hs hk]
    change Val.int (readInt ρ (name i.val)) = Val.int (Int.ofNat (readInt ρ (name i.val)).toNat)
    exact congrArg Val.int (Int.toNat_of_nonneg hi.1).symm
  · intro i
    exact model_int hs (by omega)

theorem decode_encode {n : Nat} (w : Choices n) (hr : @InRange n (encode w)) : decode (encode w) hr = w := by
  have he := encode_represents w
  have hd := decode_represents (encode_typed w) hr
  have ha : (decode (encode w) hr).rf = w.rf := by
    funext i
    apply Fin.ext
    exact Int.ofNat_inj.mp (Val.int.inj ((hd.rf i).symm.trans (he.rf i)))
  have hb : (decode (encode w) hr).clock = w.clock := by
    funext i
    exact Val.int.inj ((hd.clock i).symm.trans (he.clock i))
  calc
    decode (encode w) hr = ⟨(decode (encode w) hr).rf, (decode (encode w) hr).clock⟩ := rfl
    _ = w := by rw [ha, hb]

end Silmaril.Cerberus.Bmc.WitnessSmt.Proofs
