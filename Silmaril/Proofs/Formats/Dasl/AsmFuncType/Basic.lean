module

public import Silmaril.Formats.Dasl.AsmFuncType.Defs
public import Silmaril.Formats.Dasl.Wire.Canonical.Thms

public section

namespace Silmaril.Proofs.Formats.Dasl.AsmFuncType

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType

theorem check_iff (t : FuncType) : t.check = true ↔ t.WF := by
  simp [FuncType.check]

theorem dasl_roundtrip {Ref Name : Type} (t : CheckedFuncType) :
    fromDasl? (toDasl (Ref := Ref) (Name := Name) t) = some t := by
  simp [fromDasl?, toDasl, FuncType.checked?, Shape.funcType.recovers, t.property]

theorem wire_roundtrip {t : CheckedFuncType} {bytes : ByteArray}
    (encoded : wireEncode? t = some bytes) : wireDecode? bytes = some t := by
  unfold wireDecode?
  rw [Wire.parse_renderBounded encoded]
  exact dasl_roundtrip t

theorem wire_decode_eq_iff {bytes : ByteArray} {t : CheckedFuncType} :
    wireDecode? bytes = some t ↔
      ∃ tree, Wire.parse? bytes = some tree ∧ fromDasl? tree = some t := by
  unfold wireDecode?
  exact Option.bind_eq_some_iff

theorem wf_param_arity {t : FuncType} (h : t.WF) :
    t.abi.paramLocs.length = t.typeSig.params.length := h.1

theorem wf_return_arity {t : FuncType} (h : t.WF) :
    t.abi.returnLocs.length = t.typeSig.returns.length := h.2.1

theorem wf_clobbered_disjoint_preserved {t : FuncType} (h : t.WF) :
    ∀ r ∈ t.abi.clobbered, r ∉ t.abi.preserved :=
  h.2.2.2.2.2.2.2.2.1

theorem wf_return_not_preserved {t : FuncType} (h : t.WF) :
    ∀ loc ∈ t.abi.returnLocs, ∀ r w, loc = .reg r w → r ∉ t.abi.preserved :=
  h.2.2.2.2.2.2.2.2.2.1

end Silmaril.Proofs.Formats.Dasl.AsmFuncType
