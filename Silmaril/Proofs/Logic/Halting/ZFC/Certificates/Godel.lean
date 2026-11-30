module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.SetTheory.Inductive
open Silmaril.Logic.Halting.ZFC.Certificates
open Silmaril.Logic.Halting.ZFC.Certificates.Godel

@[local simp] private theorem unpack_node {tag : Nat} (payload : Nat) (h : tag < 32) :
    unpack (node tag payload) = (tag, payload) := by
  unfold unpack node
  congr 1 <;> omega

@[local simp] theorem decodeName_encode {n : Nat} (x : Fin n) :
    decodeName n (encodeName x) = some x := by
  simp [decodeName, encodeName, x.isLt]

@[local simp] theorem decodeAssignment_encode {n k : Nat} (v : Vector (Option (Fin n)) k) :
    decodeAssignment n k (encodeAssignment v) = some v := by
  simp [decodeAssignment, encodeAssignment, Vector.toList_inj.symm]

private theorem payload_lt {tag payload fuel : Nat} (h : node tag payload < fuel + 1)
    (positive : 0 < tag) : payload < fuel := by
  unfold node at h
  omega

private theorem lePairLeft {a b child : Nat} (h : child ≤ a) : child ≤ Nat.pair a b :=
  h.trans (Nat.left_le_pair _ _)

private theorem lePairRight {a b child : Nat} (h : child ≤ b) : child ≤ Nat.pair a b :=
  h.trans (Nat.right_le_pair _ _)

private theorem decodeFormulaFuel_encode {n : Nat} (p : Formula n) {fuel : Nat}
    (h : encodeFormula p < fuel) : decodeFormulaFuel fuel n (encodeFormula p) = some p := by
  induction p generalizing fuel <;> cases fuel with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ fuel =>
    simp only [encodeFormula] at h
    have payloadBound := payload_lt h (by decide)
    simp (disch := first
      | decide
      | exact payloadBound
      | apply Nat.lt_of_le_of_lt _ payloadBound
        solve_by_elim (maxDepth := 6) only [lePairLeft, lePairRight, Nat.le_refl])
      [encodeFormula, decodeFormulaFuel, *]

@[local simp] theorem decodeFormula_encode {n : Nat} (p : Formula n) :
    decodeFormula n (encodeFormula p) = some p :=
  decodeFormulaFuel_encode p (Nat.lt_succ_self _)

private theorem decodeNamedFuel_encode {k : Nat} (p : Named.Formula (Fin k)) {fuel : Nat}
    (h : encodeNamed p < fuel) : decodeNamedFuel fuel k (encodeNamed p) = some p := by
  induction p generalizing fuel <;> cases fuel with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ fuel =>
    simp only [encodeNamed] at h
    have payloadBound := payload_lt h (by decide)
    simp (disch := first
      | decide
      | exact payloadBound
      | apply Nat.lt_of_le_of_lt _ payloadBound
        solve_by_elim (maxDepth := 6) only [lePairLeft, lePairRight, Nat.le_refl])
      [encodeNamed, decodeNamedFuel, *]

@[local simp] theorem decodeNamed_encode {k : Nat} (p : Named.Formula (Fin k)) :
    decodeNamed k (encodeNamed p) = some p :=
  decodeNamedFuel_encode p (Nat.lt_succ_self _)

@[local simp] theorem decodeSchema_encode {k : Nat} (s : SchemaCertificate k) :
    decodeSchema k (encodeSchema s) = some s := by
  cases s <;> simp (disch := decide) [encodeSchema, decodeSchema]

@[local simp] theorem decodeAxiom_encode {n : Nat} (a : AxiomCertificate n) :
    decodeAxiom n (encodeAxiom a) = some a := by
  cases a with
  | zf k schema assignment =>
    simp only [encodeAxiom, decodeAxiom, unpack_node _ (by decide : 1 < 32)]
    rw [Nat.unpair_pair]
    simp [decodeZF]
  | choice x => simp (disch := decide) [encodeAxiom, decodeAxiom]

private theorem decodeCertificateFuel_encode {n : Nat} (c : Certificate n)
    {fuel : Nat} (h : encodeCertificate c < fuel) :
    decodeCertificateFuel fuel n (encodeCertificate c) = some c := by
  induction c generalizing fuel <;> cases fuel with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ fuel =>
    simp only [encodeCertificate] at h
    have payloadBound := payload_lt h (by decide)
    simp (disch := first
      | decide
      | exact payloadBound
      | apply Nat.lt_of_le_of_lt _ payloadBound
        solve_by_elim (maxDepth := 6) only [lePairLeft, lePairRight, Nat.le_refl])
      [encodeCertificate, decodeCertificateFuel, *]

theorem decodeCertificate_encode {n : Nat} (c : Certificate n) :
    decodeCertificate n (encodeCertificate c) = some c :=
  decodeCertificateFuel_encode c (Nat.lt_succ_self _)

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
