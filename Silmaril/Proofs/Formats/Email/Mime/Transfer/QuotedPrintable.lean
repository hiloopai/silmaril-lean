module

public import Silmaril.Formats.Email.Mime.Transfer.Defs
import Mathlib.Data.List.Induction

@[expose] public section

namespace Silmaril.Proofs.Formats.Email.Mime.Transfer

open Silmaril.Formats.Email.Mime.Transfer
open QP

private theorem escape_byte : ∀ b : UInt8, escaped? .generateBinary
    (upperDigit (b.toNat / 16)) (upperDigit (b.toNat % 16)) = some b := by decide +kernel

private theorem quoted_fragment (p : Octets) : Fragment .generateBinary (p.flatMap quoteOctet) p := by
  induction p with
  | nil => exact .nil
  | cons b _ ih => exact .hex (escape_byte b) ih

private theorem quoted_length (p : Octets) : (p.flatMap quoteOctet).length = 3 * p.length := by
  induction p with
  | nil => rfl
  | cons b t ih => simp [quoteOctet, ih]; omega

private theorem digit_props : ∀ i : Fin 16,
    upperDigit i.val ≠ 13 ∧ wsp (upperDigit i.val) = false ∧ upperDigit i.val ≠ 61 := by decide

private theorem scan_quoted (p suffix acc : Octets) :
    physicalLines.go (p.flatMap quoteOctet ++ suffix) acc =
      physicalLines.go suffix ((p.flatMap quoteOctet).reverse ++ acc) := by
  induction p generalizing acc with
  | nil => simp
  | cons b rest ih =>
    have hi := (digit_props ⟨b.toNat / 16, by have := b.toNat_lt; omega⟩).1
    have lo := (digit_props ⟨b.toNat % 16, by omega⟩).1
    simp [quoteOctet, physicalLines.go, hi, lo, ih]

private theorem final_shape (p : Octets) :
    trimPadding (p.flatMap quoteOctet) = p.flatMap quoteOctet ∧ soft (p.flatMap quoteOctet) = false := by
  induction p using List.reverseRecOn with
  | nil => decide
  | append_singleton rest b _ =>
    have d := (digit_props ⟨b.toNat % 16, by omega⟩).2
    simp [trimPadding, soft, quoteOctet, d.1, d.2]

private theorem lines_not_empty (xs acc : Octets) : (physicalLines.go xs acc).isEmpty = false := by
  fun_induction physicalLines.go <;> simp_all

theorem qp_binary_generated (p : Octets) : Rel .generateBinary (encodeBinary p) p := by
  unfold Rel physicalLines
  rw [encodeBinary]
  split
  · rename_i short
    rw [← List.append_nil (p.flatMap quoteOctet), scan_quoted]
    simp only [List.append_nil, physicalLines.go, List.reverse_reverse]
    have shape := final_shape p
    have ok : lineOK .generateBinary (p.flatMap quoteOctet) (trimPadding (p.flatMap quoteOctet)) false := by
      simp only [lineOK, shape.1, shape.2, quoted_length]
      simp; omega
    simpa [breakBytes, shape.1, shape.2] using Lines.cons (rest := []) ok
      (show Fragment .generateBinary (content (trimPadding (p.flatMap quoteOctet))) p by
        simpa [content, shape.1, shape.2] using quoted_fragment p) Lines.nil
  · rename_i long
    let chunk := p.take 25
    let wire := chunk.flatMap quoteOctet
    change Lines _ (physicalLines.go ((wire ++ [61, 13, 10]) ++ _) []) p
    rw [List.append_assoc, scan_quoted]
    simp [physicalLines.go]
    have ih := qp_binary_generated (p.drop 25)
    have next := lines_not_empty (encodeBinary (p.drop 25)) []
    have shape : trimPadding (wire ++ [61]) = wire ++ [61] := by simp [trimPadding, wsp]
    have mark : soft (wire ++ [61]) = true := by simp [soft]
    have width : wire.length ≤ 75 := by
      dsimp [wire, chunk]
      rw [quoted_length, List.length_take]
      omega
    have ok : lineOK .generateBinary (wire ++ [61]) (trimPadding (wire ++ [61])) true := by
      simp [lineOK, shape, mark]; omega
    have frag : Fragment .generateBinary (content (trimPadding (wire ++ [61]))) chunk := by
      simpa [content, shape, mark] using quoted_fragment chunk
    change Lines _ ((wire ++ [61]) :: physicalLines (encodeBinary (p.drop 25))) p
    simpa [breakBytes, shape, mark, chunk] using
      (Lines.cons (by simpa [physicalLines, next] using ok) frag ih)
termination_by p.length
decreasing_by simp; omega

end Silmaril.Proofs.Formats.Email.Mime.Transfer
