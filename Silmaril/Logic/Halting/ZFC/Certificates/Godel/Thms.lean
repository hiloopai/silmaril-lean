module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Thms
public import Silmaril.Logic.Halting.ZFC.Thms
import Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

public section

namespace Silmaril.Logic.Halting.ZFC.Certificates.Godel

open SetTheory.Inductive

@[simp] theorem decodeName_encode {n : Nat} (x : Fin n) :
    decodeName n (encodeName x) = some x :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.decodeName_encode x

@[simp] theorem decodeAssignment_encode {n k : Nat} (v : Vector (Option (Fin n)) k) :
    decodeAssignment n k (encodeAssignment v) = some v :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.decodeAssignment_encode v

@[simp] theorem decodeFormula_encode {n : Nat} (p : Formula n) :
    decodeFormula n (encodeFormula p) = some p :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.decodeFormula_encode p

@[simp] theorem decodeNamed_encode {k : Nat} (p : Named.Formula (Fin k)) :
    decodeNamed k (encodeNamed p) = some p :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.decodeNamed_encode p

@[simp] theorem decodeSchema_encode {k : Nat} (s : SchemaCertificate k) :
    decodeSchema k (encodeSchema s) = some s :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.decodeSchema_encode s

@[simp] theorem decodeAxiom_encode {n : Nat} (a : AxiomCertificate n) :
    decodeAxiom n (encodeAxiom a) = some a :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.decodeAxiom_encode a

@[simp] theorem decodeCertificate_encode {n : Nat} (c : Certificate n) :
    decodeCertificate n (encodeCertificate c) = some c :=
  Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel.decodeCertificate_encode c

/-- A total codec at each scoped context size, including the empty root context. -/
def certificateCodec (n : Nat) : Silmaril.Godel.Codec (Certificate n) Nat :=
  ⟨encodeCertificate, decodeCertificate n, decodeCertificate_encode⟩

/-- Decode each candidate number and check the resulting tree against the requested sentence. -/
def coding : ProofCoding :=
  let codec := certificateCodec 0
  proofCoding codec.decode? fun c => ⟨codec.encode c, codec.decode_encode c⟩

/-- The concrete natural-number scan halts exactly when native scoped ZFC derives bottom. -/
theorem halts_iff_inconsistent : (computation coding).Halts () ↔ Provable .bot :=
  Silmaril.Logic.Halting.ZFC.halts_iff_inconsistent coding

end Silmaril.Logic.Halting.ZFC.Certificates.Godel
