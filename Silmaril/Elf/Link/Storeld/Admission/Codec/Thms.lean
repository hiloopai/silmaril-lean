module

public import Silmaril.Elf.Link.Storeld.Admission.Codec.Defs
import Silmaril.Proofs.Elf.Link.Storeld.Admission.Codec

/-!
# Admission files: theorems

* Round trips: each decoder inverts its encoder on values whose integers and counts fit
  `uint64` (`TrustStore.decode_encode`, `Witness.decode_encode`).
* Canonical files: a decoded file is the encoding of the value it decodes to, so each value has
  exactly one file and a decoder accepts nothing else (`TrustStore.encode_decode`,
  `Witness.encode_decode`).
* Kinds: the four kinds of file begin with four different magics, so no file decodes as another
  kind, across planes or between stores and certs (`kairos_cert_not_chronos_cert`, …).
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Admission.Kairos

open Silmaril.Formats

theorem TrustStore.decode_encode {store : TrustStore} (fits : store.Encodable) :
    TrustStore.decode store.encode = some store :=
  Proofs.Elf.Link.Storeld.Admission.Codec.kairos_store_decode_encode fits

theorem TrustStore.encode_decode {bytes : Mtc.Bytes} {store : TrustStore}
    (decoded : TrustStore.decode bytes = some store) : store.encode = bytes ∧ store.Encodable :=
  Proofs.Elf.Link.Storeld.Admission.Codec.kairos_store_encode_decode decoded

theorem Witness.decode_encode {w : Witness} (fits : w.Encodable) :
    Witness.decode w.encode = some w :=
  Proofs.Elf.Link.Storeld.Admission.Codec.kairos_witness_decode_encode fits

theorem Witness.encode_decode {bytes : Mtc.Bytes} {w : Witness}
    (decoded : Witness.decode bytes = some w) : w.encode = bytes ∧ w.Encodable :=
  Proofs.Elf.Link.Storeld.Admission.Codec.kairos_witness_encode_decode decoded

end Silmaril.Elf.Link.Storeld.Admission.Kairos

namespace Silmaril.Elf.Link.Storeld.Admission.Chronos

open Silmaril.Formats

theorem TrustStore.decode_encode {store : TrustStore} (fits : store.Encodable) :
    TrustStore.decode store.encode = some store :=
  Proofs.Elf.Link.Storeld.Admission.Codec.chronos_store_decode_encode fits

theorem TrustStore.encode_decode {bytes : Mtc.Bytes} {store : TrustStore}
    (decoded : TrustStore.decode bytes = some store) : store.encode = bytes ∧ store.Encodable :=
  Proofs.Elf.Link.Storeld.Admission.Codec.chronos_store_encode_decode decoded

theorem Witness.decode_encode {w : Witness} (fits : w.Encodable) :
    Witness.decode w.encode = some w :=
  Proofs.Elf.Link.Storeld.Admission.Codec.chronos_witness_decode_encode fits

theorem Witness.encode_decode {bytes : Mtc.Bytes} {w : Witness}
    (decoded : Witness.decode bytes = some w) : w.encode = bytes ∧ w.Encodable :=
  Proofs.Elf.Link.Storeld.Admission.Codec.chronos_witness_encode_decode decoded

end Silmaril.Elf.Link.Storeld.Admission.Chronos

namespace Silmaril.Elf.Link.Storeld.Admission.Codec

open Silmaril.Formats

/-! ## Kinds of file -/

/-- The first eight bytes of each kind of file. -/
theorem magics :
    (∀ s : Kairos.TrustStore, s.encode.take 8 = kairosStoreMagic) ∧
    (∀ w : Kairos.Witness, w.encode.take 8 = Wire.kairosTag) ∧
    (∀ s : Chronos.TrustStore, s.encode.take 8 = chronosStoreMagic) ∧
    (∀ w : Chronos.Witness, w.encode.take 8 = Wire.chronosTag) :=
  Proofs.Elf.Link.Storeld.Admission.Codec.magics

theorem magics_distinct :
    [kairosStoreMagic, Wire.kairosTag, chronosStoreMagic, Wire.chronosTag].Nodup := by
  decide

theorem kairos_cert_not_chronos_cert (w : Kairos.Witness) : Chronos.Witness.decode w.encode = none :=
  Proofs.Elf.Link.Storeld.Admission.Codec.kairos_cert_not_chronos_cert w

theorem chronos_cert_not_kairos_cert (w : Chronos.Witness) : Kairos.Witness.decode w.encode = none :=
  Proofs.Elf.Link.Storeld.Admission.Codec.chronos_cert_not_kairos_cert w

theorem kairos_store_not_chronos_store (s : Kairos.TrustStore) :
    Chronos.TrustStore.decode s.encode = none :=
  Proofs.Elf.Link.Storeld.Admission.Codec.kairos_store_not_chronos_store s

theorem chronos_store_not_kairos_store (s : Chronos.TrustStore) :
    Kairos.TrustStore.decode s.encode = none :=
  Proofs.Elf.Link.Storeld.Admission.Codec.chronos_store_not_kairos_store s

theorem kairos_cert_not_store (w : Kairos.Witness) : Kairos.TrustStore.decode w.encode = none :=
  Proofs.Elf.Link.Storeld.Admission.Codec.kairos_cert_not_store w

theorem chronos_cert_not_store (w : Chronos.Witness) : Chronos.TrustStore.decode w.encode = none :=
  Proofs.Elf.Link.Storeld.Admission.Codec.chronos_cert_not_store w

end Silmaril.Elf.Link.Storeld.Admission.Codec
