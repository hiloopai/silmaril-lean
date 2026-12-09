module

public import Silmaril.Formats.Dasl.BasicIr.Defs
import Silmaril.Proofs.Formats.Dasl.BasicIr.Basic

public section

namespace Silmaril.Formats.Dasl.BasicIr

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType

theorem envelope_dasl_roundtrip {Name : Type} (env : IrEnvelope Name) :
    Shape.envelope.decode? (Shape.envelope.encode env) = some env :=
  Proofs.Formats.Dasl.BasicIr.envelope_dasl_roundtrip env

theorem envelope_bdasl_wire_roundtrip {env : IrEnvelope Wire.BdaslCid}
    (valid : Wire.BdaslEncodable (Shape.envelope.encode env)) :
    let bytes := (Wire.canonicalBdaslModel (Shape.envelope.encode env)).encode.toByteArray
    IrEnvelope.wireEncode? Wire.Profile.bdasl env = some bytes ∧
      IrEnvelope.wireDecode? Wire.Profile.bdasl bytes = some env :=
  Proofs.Formats.Dasl.BasicIr.envelope_bdasl_wire_roundtrip valid

theorem dialect_decode_sound {Name Body : Type} {d : DialectSpec Name Body}
    {env : IrEnvelope Name} {body : Body}
    (h : d.decodeEnvelope env = .ok body) :
    env.WF ∧ env.dialect = d.tag ∧ env.profileVersion = d.profileVersion ∧
      (∀ e ∈ env.criticalExts, e ∈ d.supportedCritical) ∧
      d.codec.decode? env.payload = some body ∧ d.WF env.sig env.criticalExts body :=
  Proofs.Formats.Dasl.BasicIr.dialect_decode_sound h

theorem dialect_roundtrip {Name Body : Type} (d : DialectSpec Name Body) (sig : TypeSig)
    (exts : List String) (body : Body) (anns : List Annotation)
    (htag : d.tag ≠ "") (hver : d.profileVersion ≠ 0)
    (hextsNonEmpty : ∀ e ∈ exts, e ≠ "") (hextsChain : exts.IsChain (· < ·))
    (hextsSup : ∀ e ∈ exts, e ∈ d.supportedCritical)
    (hanns : AnnotationsWF anns) (hwf : d.WF sig exts body) :
    d.decodeEnvelope (d.encodeEnvelope sig exts body anns) = .ok body :=
  Proofs.Formats.Dasl.BasicIr.dialect_roundtrip d sig exts body anns htag hver
    hextsNonEmpty hextsChain hextsSup hanns hwf

theorem dialect_rejects_unknown_critical {Name Body : Type} (d : DialectSpec Name Body)
    (env : IrEnvelope Name)
    (hwf : env.WF) (htag : env.dialect = d.tag) (hver : env.profileVersion = d.profileVersion)
    (ext : String) (hmem : ext ∈ env.criticalExts) (hnot : ext ∉ d.supportedCritical) :
    ∃ bad, d.decodeEnvelope env = .error (.unsupportedCriticalExt bad) ∧
      bad ∈ env.criticalExts ∧ bad ∉ d.supportedCritical :=
  Proofs.Formats.Dasl.BasicIr.dialect_rejects_unknown_critical d env hwf htag hver ext hmem hnot

theorem decodeIr_strict_rejects_opaque {Name : Type} (env : IrEnvelope Name) (hwf : env.WF)
    (htag : env.dialect = opaqueDialectTag) :
    decodeIr .strict env = .error .opaqueRejected :=
  Proofs.Formats.Dasl.BasicIr.decodeIr_strict_rejects_opaque env hwf htag

theorem decodeIr_sound {Name : Type} {policy : DecodePolicy} {env : IrEnvelope Name}
    {res : DecodedIr} (h : decodeIr policy env = .ok res) :
    env.WF ∧
    match res with
    | .scalarExpr e =>
      env.dialect = scalarExprDialectTag ∧
        (∀ ext ∈ env.criticalExts, ext ∈ (scalarExprDialect (Name := Name)).supportedCritical) ∧
        ScalarExpr.WF env.sig env.criticalExts e
    | .scalarCfg c =>
      env.dialect = scalarCfgDialectTag ∧
        (∀ ext ∈ env.criticalExts, ext ∈ (scalarCfgDialect (Name := Name)).supportedCritical) ∧
        ScalarCfg.WF env.sig env.criticalExts c
    | .opaque o =>
      policy = .allowOpaque ∧ env.dialect = opaqueDialectTag ∧
        env.criticalExts = [] ∧ OpaqueBody.WF env.sig env.criticalExts o :=
  Proofs.Formats.Dasl.BasicIr.decodeIr_sound h

end Silmaril.Formats.Dasl.BasicIr
