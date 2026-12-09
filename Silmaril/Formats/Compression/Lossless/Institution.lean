module

public import Silmaril.Formats.Compression.Lossless.Institution.Thms
public import Silmaril.Formats.Compression.Lossless.Institution.Family.Thms
public import Silmaril.Formats.Compression.Lossless.Institution.Carrier.Thms
public import Silmaril.Formats.Compression.Lossless.Institution.Carrier.Lawful.Thms
public import Silmaril.Formats.Compression.Lossless.Institution.Measured.Thms

/-! # Institutions of named lawful families

Imported separately from the `Compression.Lossless` root because it depends on
`Silmaril.Logic.Institution`. It provides `Inst.inst α`, the institution of
named lawful families with equations between `(name, bytes)` terms, and
`Inst.nullInst`, the byte specialization with a null name read as the literal
identity. It also provides `Inst.mInst α` and `Inst.tInst α`, the measured
compression institutions with partial and total sound encoders. Their
sentences are strict aggregate bounds, a ratio of expectations, on finite
measured laws. Those are the **named** variant. The standalone
measured-carrier institution, `CarrierInst.pInst`/`tInst`, has measured
carriers as signatures, measure-preserving maps, and observational (possibly
lossy) encoder models. Its lossless variant, `CarrierInst.Lawful.lInst`/`ltInst`,
has size-preserving embeddings and lawful codes with sound encoders. -/
