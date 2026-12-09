module

public import Silmaril.Formats.Dasl.BasicIr.Defs
public import Silmaril.Formats.Dasl.Wire.Canonical.Thms

public section

namespace Silmaril.Proofs.Formats.Dasl.BasicIr

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType
open Silmaril.Formats.Dasl.BasicIr

theorem firstUnsupportedExt_none_iff {supported : List String} :
    ∀ {exts : List String}, firstUnsupportedExt supported exts = none ↔ ∀ e ∈ exts, e ∈ supported
  | [] => by simp [firstUnsupportedExt]
  | ext :: rest => by
    unfold firstUnsupportedExt
    split
    · rename_i hmem
      rw [firstUnsupportedExt_none_iff]
      constructor
      · intro h e he
        rcases List.mem_cons.mp he with rfl | hrest
        · exact hmem
        · exact h e hrest
      · intro h e he
        exact h e (List.mem_cons_of_mem _ he)
    · rename_i hnot
      simp only [reduceCtorEq, false_iff]
      intro h
      exact hnot (h ext List.mem_cons_self)

theorem firstUnsupportedExt_some {supported : List String} :
    ∀ {exts : List String} {ext : String},
      firstUnsupportedExt supported exts = some ext → ext ∈ exts ∧ ext ∉ supported
  | [], _, h => by cases h
  | e :: rest, ext, h => by
    unfold firstUnsupportedExt at h
    split at h
    · obtain ⟨hmem, hnot⟩ := firstUnsupportedExt_some h
      exact ⟨List.mem_cons_of_mem _ hmem, hnot⟩
    · injection h with heq
      subst heq
      exact ⟨List.mem_cons_self, ‹_›⟩

theorem envelope_dasl_roundtrip {Name : Type} (env : IrEnvelope Name) :
    Shape.envelope.decode? (Shape.envelope.encode env) = some env :=
  Shape.envelope.recovers env

theorem envelope_bdasl_wire_roundtrip {env : IrEnvelope Wire.BdaslCid}
    (valid : Wire.BdaslEncodable (Shape.envelope.encode env)) :
    let bytes := (Wire.canonicalBdaslModel (Shape.envelope.encode env)).encode.toByteArray
    IrEnvelope.wireEncode? Wire.Profile.bdasl env = some bytes ∧
      IrEnvelope.wireDecode? Wire.Profile.bdasl bytes = some env := by
  obtain ⟨hrend, hparse⟩ := Wire.bdasl_roundtrip (Shape.envelope.encode env) valid
  refine ⟨hrend, ?_⟩
  unfold IrEnvelope.wireDecode? Wire.Profile.decode?
  rw [hparse]
  exact envelope_dasl_roundtrip env

theorem dialect_decode_sound {Name Body : Type} {d : DialectSpec Name Body}
    {env : IrEnvelope Name} {body : Body}
    (h : d.decodeEnvelope env = .ok body) :
    env.WF ∧ env.dialect = d.tag ∧ env.profileVersion = d.profileVersion ∧
      (∀ e ∈ env.criticalExts, e ∈ d.supportedCritical) ∧
      d.codec.decode? env.payload = some body ∧ d.WF env.sig env.criticalExts body := by
  unfold DialectSpec.decodeEnvelope at h
  split at h
  · cases h
  · rename_i hwf
    have hwf' : env.WF := by simpa using hwf
    split at h
    · cases h
    · rename_i htag
      have htag' : env.dialect = d.tag := by simpa using htag
      split at h
      · cases h
      · rename_i hver
        have hver' : env.profileVersion = d.profileVersion := by simpa using hver
        cases hcrit : firstUnsupportedExt d.supportedCritical env.criticalExts with
        | some ext => simp [hcrit] at h
        | none =>
          simp only [hcrit] at h
          have hcrits := firstUnsupportedExt_none_iff.mp hcrit
          cases hdec : d.codec.decode? env.payload with
          | none => simp [hdec] at h
          | some b =>
            simp only [hdec] at h
            split at h
            · injection h with heq
              subst heq
              exact ⟨hwf', htag', hver', hcrits, rfl, ‹_›⟩
            · cases h

theorem dialect_roundtrip {Name Body : Type} (d : DialectSpec Name Body) (sig : TypeSig)
    (exts : List String) (body : Body) (anns : List Annotation)
    (htag : d.tag ≠ "") (hver : d.profileVersion ≠ 0)
    (hextsNonEmpty : ∀ e ∈ exts, e ≠ "") (hextsChain : exts.IsChain (· < ·))
    (hextsSup : ∀ e ∈ exts, e ∈ d.supportedCritical)
    (hanns : AnnotationsWF anns) (hwf : d.WF sig exts body) :
    d.decodeEnvelope (d.encodeEnvelope sig exts body anns) = .ok body := by
  have henvWF : (d.encodeEnvelope sig exts body anns).WF :=
    ⟨htag, hver, hextsNonEmpty, hextsChain, hanns⟩
  have hcrit : firstUnsupportedExt d.supportedCritical exts = none :=
    firstUnsupportedExt_none_iff.mpr hextsSup
  unfold DialectSpec.decodeEnvelope
  simp only [henvWF, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp [DialectSpec.encodeEnvelope, hcrit, d.codec.recovers, hwf]

theorem dialect_rejects_unknown_critical {Name Body : Type} (d : DialectSpec Name Body)
    (env : IrEnvelope Name)
    (hwf : env.WF) (htag : env.dialect = d.tag) (hver : env.profileVersion = d.profileVersion)
    (ext : String) (hmem : ext ∈ env.criticalExts) (hnot : ext ∉ d.supportedCritical) :
    ∃ bad, d.decodeEnvelope env = .error (.unsupportedCriticalExt bad) ∧
      bad ∈ env.criticalExts ∧ bad ∉ d.supportedCritical := by
  cases hcrit : firstUnsupportedExt d.supportedCritical env.criticalExts with
  | none =>
    exact absurd (firstUnsupportedExt_none_iff.mp hcrit ext hmem) hnot
  | some bad =>
    obtain ⟨hbmem, hbnot⟩ := firstUnsupportedExt_some hcrit
    refine ⟨bad, ?_, hbmem, hbnot⟩
    simp [DialectSpec.decodeEnvelope, hwf, htag, hver, hcrit]

theorem decodeIr_strict_rejects_opaque {Name : Type} (env : IrEnvelope Name) (hwf : env.WF)
    (htag : env.dialect = opaqueDialectTag) :
    decodeIr .strict env = .error .opaqueRejected := by
  have h1 : opaqueDialectTag ≠ scalarExprDialectTag := by decide
  have h2 : opaqueDialectTag ≠ scalarCfgDialectTag := by decide
  simp [decodeIr, hwf, htag, h1, h2]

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
        env.criticalExts = [] ∧ OpaqueBody.WF env.sig env.criticalExts o := by
  unfold decodeIr at h
  split at h
  · cases h
  · rename_i hwf
    have hwf' : env.WF := by simpa using hwf
    split at h
    · cases hdec : (scalarExprDialect (Name := Name)).decodeEnvelope env with
      | error e => simp [hdec, Except.map] at h
      | ok expr =>
        simp [hdec, Except.map] at h
        subst h
        obtain ⟨_, htag, _, hcrits, _, hewf⟩ := dialect_decode_sound hdec
        exact ⟨hwf', htag, hcrits, hewf⟩
    · split at h
      · cases hdec : (scalarCfgDialect (Name := Name)).decodeEnvelope env with
        | error e => simp [hdec, Except.map] at h
        | ok cfg =>
          simp [hdec, Except.map] at h
          subst h
          obtain ⟨_, htag, _, hcrits, _, hcwf⟩ := dialect_decode_sound hdec
          exact ⟨hwf', htag, hcrits, hcwf⟩
      · split at h
        · cases policy with
          | strict => cases h
          | allowOpaque =>
            cases hdec : (opaqueDialect (Name := Name)).decodeEnvelope env with
            | error e => simp [hdec, Except.map] at h
            | ok op =>
              simp [hdec, Except.map] at h
              subst h
              obtain ⟨_, htag, _, hcrits, _, howf⟩ := dialect_decode_sound hdec
              have hempty : env.criticalExts = [] := by
                cases hce : env.criticalExts with
                | nil => rfl
                | cons x _ =>
                  have := hcrits x (by simp [hce])
                  simp [opaqueDialect] at this
              exact ⟨hwf', rfl, htag, hempty, howf⟩
        · cases h

end Silmaril.Proofs.Formats.Dasl.BasicIr
