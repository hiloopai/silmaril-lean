module

public import Silmaril.Formats.Dasl.AsmFuncType.Defs
import Silmaril.Proofs.Formats.Dasl.AsmFuncType.Basic

public section

namespace Silmaril.Formats.Dasl.AsmFuncType

theorem check_iff (t : FuncType) : t.check = true ↔ t.WF :=
  Proofs.Formats.Dasl.AsmFuncType.check_iff t

theorem dasl_roundtrip {Ref Name : Type} (t : CheckedFuncType) :
    fromDasl? (toDasl (Ref := Ref) (Name := Name) t) = some t :=
  Proofs.Formats.Dasl.AsmFuncType.dasl_roundtrip t

theorem wire_roundtrip {t : CheckedFuncType} {bytes : ByteArray}
    (encoded : wireEncode? t = some bytes) : wireDecode? bytes = some t :=
  Proofs.Formats.Dasl.AsmFuncType.wire_roundtrip encoded

theorem wire_decode_eq_iff {bytes : ByteArray} {t : CheckedFuncType} :
    wireDecode? bytes = some t ↔
      ∃ tree, Wire.parse? bytes = some tree ∧ fromDasl? tree = some t :=
  Proofs.Formats.Dasl.AsmFuncType.wire_decode_eq_iff

theorem wf_param_arity {t : FuncType} (h : t.WF) :
    t.abi.paramLocs.length = t.typeSig.params.length :=
  Proofs.Formats.Dasl.AsmFuncType.wf_param_arity h

theorem wf_return_arity {t : FuncType} (h : t.WF) :
    t.abi.returnLocs.length = t.typeSig.returns.length :=
  Proofs.Formats.Dasl.AsmFuncType.wf_return_arity h

theorem wf_clobbered_disjoint_preserved {t : FuncType} (h : t.WF) :
    ∀ r ∈ t.abi.clobbered, r ∉ t.abi.preserved :=
  Proofs.Formats.Dasl.AsmFuncType.wf_clobbered_disjoint_preserved h

theorem wf_return_not_preserved {t : FuncType} (h : t.WF) :
    ∀ loc ∈ t.abi.returnLocs, ∀ r w, loc = .reg r w → r ∉ t.abi.preserved :=
  Proofs.Formats.Dasl.AsmFuncType.wf_return_not_preserved h

end Silmaril.Formats.Dasl.AsmFuncType
