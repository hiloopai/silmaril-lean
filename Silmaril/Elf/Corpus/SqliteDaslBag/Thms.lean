module

public import Silmaril.Elf.Corpus.SqliteDaslBag.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteDaslBag.Basic

public section

namespace Silmaril.Elf.Corpus.SqliteDaslBag

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.BasicIr
open Silmaril.Formats.Dasl.FunctionBag
open Silmaril.Elf.Corpus
open Silmaril.X86

theorem threadsafeObj_wf {Name : Type} : (threadsafeObj (Name := Name)).WF :=
  Proofs.Elf.Corpus.SqliteDaslBag.threadsafeObj_wf

theorem get4Obj_wf {Name : Type} : (get4Obj (Name := Name)).WF :=
  Proofs.Elf.Corpus.SqliteDaslBag.get4Obj_wf

theorem ogLeafPairBag_wf {Name : Type} (get4Name tsName : Name) :
    (ogLeafPairBag get4Name tsName).WF :=
  Proofs.Elf.Corpus.SqliteDaslBag.ogLeafPairBag_wf get4Name tsName

theorem validJulianDayObj_wf {Name : Type} : (validJulianDayObj (Name := Name)).WF :=
  Proofs.Elf.Corpus.SqliteDaslBag.validJulianDayObj_wf

theorem computeYMDObj_wf {Name : Type} : (computeYMDObj (Name := Name)).WF :=
  Proofs.Elf.Corpus.SqliteDaslBag.computeYMDObj_wf

theorem julianDayCallBag_wf {Name : Type} (vjName cyName : Name) :
    (julianDayCallBag vjName cyName).WF :=
  Proofs.Elf.Corpus.SqliteDaslBag.julianDayCallBag_wf vjName cyName

theorem threadsafeIr_strict_ok {Name : Type} :
    decodeIr .strict (threadsafeIrEnv (Name := Name)) = .ok (.scalarExpr threadsafeExpr) :=
  Proofs.Elf.Corpus.SqliteDaslBag.threadsafeIr_strict_ok

theorem get4Ir_strict_ok {Name : Type} :
    decodeIr .strict (get4IrEnv (Name := Name)) = .ok (.scalarExpr get4Expr) :=
  Proofs.Elf.Corpus.SqliteDaslBag.get4Ir_strict_ok

theorem validJulianDayIr_strict_ok {Name : Type} :
    decodeIr .strict (validJulianDayIrEnv (Name := Name)) = .ok (.scalarCfg validJulianDayCfg) :=
  Proofs.Elf.Corpus.SqliteDaslBag.validJulianDayIr_strict_ok

theorem computeYMDIr_allowOpaque_ok {Name : Type} :
    decodeIr .allowOpaque (computeYMDIrEnv (Name := Name)) = .ok (.opaque computeYMDOpaque) :=
  Proofs.Elf.Corpus.SqliteDaslBag.computeYMDIr_allowOpaque_ok

theorem ogLeafPairBag_resolves_strict {Name : Type} {store : CasStore Name}
    {rootName get4Name tsName : Name}
    (hroot : store.readObj rootName = .found (ogLeafPairBag get4Name tsName).toDasl)
    (hg4 : store.readObj get4Name = .found (get4Obj (Name := Name)).toDasl)
    (hts : store.readObj tsName = .found (threadsafeObj (Name := Name)).toDasl) :
    ∃ rb, resolveBagRoot (some .strict) store rootName = .ok ⟨ogLeafPairBag get4Name tsName, rb⟩ ∧
      rb.lookup get4Id = some get4Obj ∧ rb.lookup threadsafeId = some threadsafeObj :=
  Proofs.Elf.Corpus.SqliteDaslBag.ogLeafPairBag_resolves_strict hroot hg4 hts

theorem julianDayCallBag_resolves_allowOpaque {Name : Type} {store : CasStore Name}
    {rootName vjName cyName : Name}
    (hroot : store.readObj rootName = .found (julianDayCallBag vjName cyName).toDasl)
    (hvj : store.readObj vjName = .found (validJulianDayObj (Name := Name)).toDasl)
    (hcy : store.readObj cyName = .found (computeYMDObj (Name := Name)).toDasl) :
    ∃ rb, resolveBagRoot (some .allowOpaque) store rootName =
        .ok ⟨julianDayCallBag vjName cyName, rb⟩ ∧
      rb.lookup validJulianDayId = some validJulianDayObj ∧
      rb.lookup computeYMDId = some computeYMDObj :=
  Proofs.Elf.Corpus.SqliteDaslBag.julianDayCallBag_resolves_allowOpaque hroot hvj hcy

theorem julianDayCallBag_rejected_strict {Name : Type} {store : CasStore Name}
    {rootName vjName cyName : Name}
    (hroot : store.readObj rootName = .found (julianDayCallBag vjName cyName).toDasl)
    (hvj : store.readObj vjName = .found (validJulianDayObj (Name := Name)).toDasl)
    (hcy : store.readObj cyName = .found (computeYMDObj (Name := Name)).toDasl) :
    resolveBagRoot (some .strict) store rootName =
      .error (.irValidationFailed computeYMDId .opaqueRejected) :=
  Proofs.Elf.Corpus.SqliteDaslBag.julianDayCallBag_rejected_strict hroot hvj hcy

theorem threadsafe_bytes_match_translationRecord {Name : Type} :
    (threadsafeObj (Name := Name)).impl.bytes? =
      some ⟨SqliteTranslationRecord.threadsafeDecl.sourceBytes.toArray⟩ :=
  Proofs.Elf.Corpus.SqliteDaslBag.threadsafe_bytes_match_translationRecord

theorem get4_bytes_match_translationRecord {Name : Type} :
    (get4Obj (Name := Name)).impl.bytes? =
      some ⟨SqliteTranslationRecord.getDecl.sourceBytes.toArray⟩ :=
  Proofs.Elf.Corpus.SqliteDaslBag.get4_bytes_match_translationRecord

theorem threadsafe_ir_projects_to_pureLeaf :
    scalarExprToPureLeaf? threadsafeExpr = some (.literal 1#32) ∧
      ∀ xs, (PureLeaf.Canonical.Expr.literal 1#32).eval xs = 1#32 :=
  Proofs.Elf.Corpus.SqliteDaslBag.threadsafe_ir_projects_to_pureLeaf

theorem get4_ir_projects_to_bufferLeaf :
    scalarExprToBufferIR? get4Expr = some (BufferLeaf.IR.recipe .get4) ∧
      BufferLeaf.IR.Implements (BufferLeaf.IR.recipe .get4) .get4 :=
  Proofs.Elf.Corpus.SqliteDaslBag.get4_ir_projects_to_bufferLeaf

theorem validJulianDayCfg_eval_eq_result (x : BitVec 64) :
    validJulianDayCfg.evalPure 4 [.v64 x] =
      some (some (.v32 ((SqliteJulianDay.result x).setWidth 32))) :=
  Proofs.Elf.Corpus.SqliteDaslBag.validJulianDayCfg_eval_eq_result x

theorem julianDayBag_shape_matches_flattened {Name : Type} (vjName cyName : Name) (slot : Nat)
    (tailEffects : List Silmaril.X86.MemEvent.Event) :
    let flat := (SqliteJulianDay.Bag.Call.link slot tailEffects).flatten
    (julianDayCallBag vjName cyName).toShape.members.Perm flat.members ∧
    (julianDayCallBag vjName cyName).toShape.wires = flat.wires ∧
    (julianDayCallBag vjName cyName).toShape.imports.map (·.cut.name) = flat.imports.map (·.cut.name) ∧
    (julianDayCallBag vjName cyName).toShape.exports.map (·.cut.name) = flat.exports.map (·.cut.name) :=
  Proofs.Elf.Corpus.SqliteDaslBag.julianDayBag_shape_matches_flattened vjName cyName slot tailEffects

end Silmaril.Elf.Corpus.SqliteDaslBag
