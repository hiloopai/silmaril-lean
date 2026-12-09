module

public import Silmaril.Formats.Compression.Lz4Hadoop.Defs
import Silmaril.Formats.Compression.Lz4Raw.Thms

public section

namespace Silmaril.Proofs.Formats.Compression.Lz4Hadoop

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Lz4Hadoop

theorem split8 (input : List UInt8) (c : Nat) :
    input = input.take 4 ++ (input.drop 4).take 4 ++ ((input.drop 8).take c ++ (input.drop 8).drop c) := by
  rw [List.take_append_drop, List.append_assoc, show input.drop 8 = (input.drop 4).drop 4 by
    simp [List.drop_drop], List.take_append_drop, List.take_append_drop]

theorem decodeFrames_sound : ∀ {fuel budget : Nat} {input out : List UInt8},
    decodeFrames fuel budget input = .ok out → Frames input out ∧ out.length ≤ budget
  | _, _, [], out, read => by
    simp only [decodeFrames, Except.ok.injEq] at read
    subst read
    exact ⟨.nil, by simp⟩
  | 0, _, _ :: _, _, read => by simp [decodeFrames] at read
  | fuel + 1, budget, byte :: bytes, out, read => by
    unfold decodeFrames at read
    simp only at read
    split at read
    · simp at read
    · rename_i long
      split at read
      · simp at read
      · rename_i positive
        split at read
        · simp at read
        · rename_i signed
          split at read
          · simp at read
          · rename_i fits
            split at read
            · simp at read
            · rename_i available
              split at read
              · simp at read
              · rename_i block blockRead
                split at read
                · simp at read
                · rename_i more moreRead
                  simp only [Except.ok.injEq] at read
                  subst read
                  obtain ⟨frames, moreFits⟩ := decodeFrames_sound moreRead
                  obtain ⟨parsed, wire, denotes, compressed, _, expanded, _⟩ :=
                    Lz4Raw.decode_eq_ok_iff.mp blockRead
                  have total := split8 (byte :: bytes) (beValue (((byte :: bytes).drop 4).take 4))
                  simp only [List.length_cons, Nat.not_lt] at long
                  simp only [not_or, Nat.not_le] at signed
                  refine ⟨?_, ?_⟩
                  · rw [total, ← List.append_assoc]
                    exact .cons (by simp only [List.length_take, List.length_cons]; omega)
                      (by simp only [List.length_take, List.length_drop, List.length_cons]; omega)
                      (by omega) signed.1 signed.2 compressed wire denotes expanded frames
                  · simp only [List.length_append, expanded]
                    omega

theorem decodeFrames_complete {input out : List UInt8} (frames : Frames input out) :
    ∀ {fuel budget : Nat}, input.length ≤ fuel → out.length ≤ budget →
      decodeFrames fuel budget input = .ok out := by
  induction frames with
  | nil => intro fuel budget _ _; cases fuel <;> rfl
  | @cons size length body rest out more block sizeField lengthField positive sizeSigned lengthSigned
      bodyLength wire denotes
      outLength _ ih =>
    intro fuel budget fuelFits budgetFits
    obtain ⟨s0, s1, s2, s3, rfl⟩ : ∃ s0 s1 s2 s3, size = [s0, s1, s2, s3] := by
      match size, sizeField with
      | [s0, s1, s2, s3], _ => exact ⟨s0, s1, s2, s3, rfl⟩
    obtain ⟨l0, l1, l2, l3, rfl⟩ : ∃ l0 l1 l2 l3, length = [l0, l1, l2, l3] := by
      match length, lengthField with
      | [l0, l1, l2, l3], _ => exact ⟨l0, l1, l2, l3, rfl⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at fuelFits budgetFits
    cases fuel with
    | zero => omega
    | succ fuel =>
      have block := Lz4Raw.decode_complete
        (bounds := ⟨beValue [l0, l1, l2, l3], beValue [l0, l1, l2, l3], beValue [s0, s1, s2, s3],
          beValue [s0, s1, s2, s3]⟩) wire denotes bodyLength (Nat.le_refl _) outLength (Nat.le_refl _)
      have tail := ih (fuel := fuel) (budget := budget - beValue [s0, s1, s2, s3]) (by omega) (by omega)
      have taken : (body ++ rest).take (beValue [l0, l1, l2, l3]) = body := List.take_left' bodyLength
      have dropped : (body ++ rest).drop (beValue [l0, l1, l2, l3]) = rest := List.drop_left' bodyLength
      have available : ¬ (body ++ rest).length < beValue [l0, l1, l2, l3] := by
        simp only [List.length_append]; omega
      have nonzero : beValue [s0, s1, s2, s3] ≠ 0 := by omega
      have signed : ¬ (2 ^ 31 ≤ beValue [s0, s1, s2, s3] ∨ 2 ^ 31 ≤ beValue [l0, l1, l2, l3]) := by omega
      have fits : ¬ budget < beValue [s0, s1, s2, s3] := by omega
      have long : ¬ (body ++ rest).length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 < 8 := by omega
      show decodeFrames (fuel + 1) budget (s0 :: s1 :: s2 :: s3 :: l0 :: l1 :: l2 :: l3 :: (body ++ rest)) =
        .ok (out ++ more)
      unfold decodeFrames
      simp only [List.length_cons, List.take, List.drop, nonzero, signed, fits, available, long, ↓reduceIte,
        taken, dropped, block, tail]

end Silmaril.Proofs.Formats.Compression.Lz4Hadoop
