module

public import Silmaril.Formats.Email.Mime.Transfer.Defs

@[expose] public section

namespace Silmaril.Proofs.Formats.Email.Mime.Transfer

open Silmaril.Formats.Email.Mime.Transfer
open Silmaril.Base64

private def dataByte (b : UInt8) : Prop := b ≠ 0 ∧ b ≠ 13 ∧ b ≠ 10 ∧ b < 128

private theorem equals_clean : dataByte 61 := by unfold dataByte; decide

private abbrev shortLine (line : Octets) : Prop := line.length ≤ 76 ∧ ∀ b ∈ line, dataByte b

private theorem sevenBit_of_short {wire : Octets}
    (h : ∀ line ∈ physicalLines wire, shortLine line) : Domain.sevenBit.Accepts wire := by
  refine Or.inr (fun line hl => ?_)
  obtain ⟨bound, chars⟩ := h line hl
  exact ⟨by omega, fun b hb => ⟨(chars b hb).1, (chars b hb).2.1, (chars b hb).2.2.1,
    fun _ => (chars b hb).2.2.2⟩⟩

private theorem scan_data (line suffix acc : Octets) (clean : ∀ b ∈ line, dataByte b) :
    physicalLines.go (line ++ suffix) acc = physicalLines.go suffix (line.reverse ++ acc) := by
  induction line generalizing acc with
  | nil => simp
  | cons b rest ih =>
    have ne := (clean b List.mem_cons_self).2.1
    have hr (a) (ha : a ∈ rest) := clean a (List.mem_cons_of_mem _ ha)
    simp [physicalLines.go, ne, ih _ hr]

private theorem wrapped_short {xs w : Octets} (h : B64.Wrapped xs w)
    (clean : ∀ b ∈ xs, dataByte b) : ∀ line ∈ physicalLines w, shortLine line := by
  induction h with
  | last line bound =>
    have eqn := scan_data line [] [] clean
    simp [physicalLines.go] at eqn
    simpa [physicalLines, eqn] using And.intro bound clean
  | @more line digits wire bound _ ih =>
    simp only [List.mem_append, or_imp, forall_and] at clean
    have eqn := scan_data line ([13, 10] ++ wire) [] clean.1
    simp [physicalLines.go] at eqn
    simp [physicalLines, List.append_assoc, eqn, shortLine, bound]
    exact ⟨clean.1, ih clean.2⟩

private theorem alphabet_clean : ∀ i : Fin 64,
    dataByte (UInt8.ofNat (Alphabet.std.digit i).toNat) := by
  unfold dataByte
  decide

private theorem digits_clean : ∀ p : Octets, ∀ b ∈ B64.digits p, dataByte b
  | [], _, h => by cases h
  | [_], _, h => by
    simp [B64.digits, encodeChars, Alphabet.enc1] at h
    rcases h with rfl | rfl | rfl <;> first | exact alphabet_clean _ | exact equals_clean
  | [_, _], _, h => by
    simp [B64.digits, encodeChars, Alphabet.enc2] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact alphabet_clean _ | exact equals_clean
  | a :: b :: c :: rest, x, h => by
    change x ∈ _ :: _ :: _ :: _ :: B64.digits rest at h
    rcases List.mem_cons.mp h with rfl | h
    · exact alphabet_clean _
    rcases List.mem_cons.mp h with rfl | h
    · exact alphabet_clean _
    rcases List.mem_cons.mp h with rfl | h
    · exact alphabet_clean _
    rcases List.mem_cons.mp h with rfl | h
    · exact alphabet_clean _
    exact digits_clean rest x h

theorem base64_sevenBit {w p : Octets} (h : B64.Generated w p) : Domain.sevenBit.Accepts w :=
  sevenBit_of_short (wrapped_short h (digits_clean p))

private theorem literal_clean : ∀ b : UInt8, QP.literal b → dataByte b := by
  unfold dataByte
  decide +kernel

private theorem nibble_clean {m : QP.Mode} {b : UInt8} {n : Nat}
    (h : QP.nibble? m b = some n) : dataByte b := by
  unfold QP.nibble? at h
  unfold dataByte
  split at h <;> (try split at h) <;> (try split at h) <;> grind

private theorem frag_clean {m : QP.Mode} {w p : Octets} (h : QP.Fragment m w p) :
    ∀ b ∈ w, dataByte b := by
  induction h with
  | nil => simp
  | lit ok _ ih => simpa using And.intro (literal_clean _ ok) ih
  | @hex hi lo b w p ok _ ih =>
    cases hh : QP.nibble? m hi with
    | none => simp [QP.escaped?, hh] at ok
    | some a =>
      cases hl : QP.nibble? m lo with
      | none => simp [QP.escaped?, hh, hl] at ok
      | some c =>
        simpa using And.intro equals_clean (And.intro (nibble_clean hh) (And.intro (nibble_clean hl) ih))

private theorem content_clean (w : Octets) (h : ∀ b ∈ QP.content w, dataByte b) :
    ∀ b ∈ w, dataByte b := by
  unfold QP.content QP.soft at h
  split at h
  · rename_i endEq
    have last : w.getLast? = some 61 := by simpa using endEq
    obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp last
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact (by simpa using h : ∀ a ∈ init, dataByte a) b hb
    · simpa only [List.mem_singleton.mp hb] using equals_clean
  · exact h

private theorem qp_short {form : MediaForm} {ls : List Octets} {p : Octets}
    (h : QP.Lines form.qpMode ls p) : ∀ line ∈ ls, shortLine line := by
  induction h with
  | nil => simp
  | @cons wire rest part tail ok frag _ ih =>
    have shape : wire = QP.trimPadding wire ∧ (QP.trimPadding wire).length ≤ 76 := by
      cases form <;> simp [QP.lineOK, QP.Mode.sender, MediaForm.qpMode] at ok <;> tauto
    have clean := content_clean _ (frag_clean frag)
    have bound : shortLine wire := shape.1 ▸ And.intro shape.2 clean
    simpa using And.intro bound ih

theorem qp_sevenBit {form : MediaForm} {w p : Octets} (h : QP.Rel form.qpMode w p) :
    Domain.sevenBit.Accepts w := sevenBit_of_short (qp_short h)

end Silmaril.Proofs.Formats.Email.Mime.Transfer
