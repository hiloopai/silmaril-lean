module

public import Silmaril.Elf.Corpus.SqliteDaslBag.Seam.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteDaslBag.Seam

public section

namespace Silmaril.Elf.Corpus.SqliteDaslBag.Seam

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType
open Silmaril.Formats.Dasl.BasicIr
open Silmaril.Formats.Dasl.FunctionBag
open Silmaril.Elf.Corpus
open Silmaril.Elf.Corpus.SqliteDaslBag
open Silmaril.Elf.Link
open Silmaril.Machine.Execution (Reaches)
open Silmaril.Process (Memory)
open Silmaril.Process.CLI
open Silmaril.Semantics.FunctionBag
open Silmaril.X86
open Silmaril.X86.Link (Blob)

theorem checkJulianDayCutRoot_eq_of_ok {Name : Type} {store : CasStore Name} {root : Name}
    {manifest : BagManifest Name} {rb : ResolvedBag manifest}
    (hdr : resolveBagRoot (some .allowOpaque) store root = .ok ⟨manifest, rb⟩) :
    checkJulianDayCutRoot store root = checkJulianDayCutBag rb :=
  Proofs.Elf.Corpus.SqliteDaslBag.Seam.checkJulianDayCutRoot_eq_of_ok hdr

theorem checkJulianDayCutRoot_eq_of_error {Name : Type} {store : CasStore Name} {root : Name}
    {err : ResolveError Name}
    (hdr : resolveBagRoot (some .allowOpaque) store root = .error err) :
    checkJulianDayCutRoot store root = .error (.resolveFailed err) :=
  Proofs.Elf.Corpus.SqliteDaslBag.Seam.checkJulianDayCutRoot_eq_of_error hdr

theorem checkOgLeafPairRoot_eq_of_ok {Name : Type} {store : CasStore Name} {root : Name}
    {manifest : BagManifest Name} {rb : ResolvedBag manifest}
    (hdr : resolveBagRoot (some .strict) store root = .ok ⟨manifest, rb⟩) :
    checkOgLeafPairRoot store root = checkOgLeafPairBag rb :=
  Proofs.Elf.Corpus.SqliteDaslBag.Seam.checkOgLeafPairRoot_eq_of_ok hdr

theorem checkOgLeafPairRoot_eq_of_error {Name : Type} {store : CasStore Name} {root : Name}
    {err : ResolveError Name}
    (hdr : resolveBagRoot (some .strict) store root = .error err) :
    checkOgLeafPairRoot store root = .error (.resolveFailed err) :=
  Proofs.Elf.Corpus.SqliteDaslBag.Seam.checkOgLeafPairRoot_eq_of_error hdr

theorem checkStrictPairedMember_eq_ok {Name : Type} {manifest : BagManifest Name}
    {spec : MemberSpec} {rb : ResolvedBag manifest} {entry : MemberEntry Name}
    {fn : FunctionObj Name} {env : IrEnvelope Name}
    (hfind : manifest.findMember? spec.id = some entry)
    (hlook : rb.lookup spec.id = some fn)
    (hty : fn.funcType = spec.expectedType)
    (himpl : fn.impl = .paired .x86_64 spec.expectedBytes false env)
    (hdir : decodeIr .strict env = .ok spec.expectedIr) :
    checkStrictPairedMember spec rb = .ok ⟨entry, fn, env, spec.expectedIr⟩ :=
  Proofs.Elf.Corpus.SqliteDaslBag.Seam.checkStrictPairedMember_eq_ok hfind hlook hty himpl hdir

theorem checkOpaqueCaller_eq_ok {Name : Type} {manifest : BagManifest Name} {id : LogicalId}
    {expectedType : FuncType} {rb : ResolvedBag manifest} {entry : MemberEntry Name}
    {fn : FunctionObj Name} {env : IrEnvelope Name} {ob : OpaqueBody}
    (hfind : manifest.findMember? id = some entry)
    (hlook : rb.lookup id = some fn)
    (hty : fn.funcType = expectedType)
    (himpl : fn.impl = .ir env)
    (hdir : decodeIr .allowOpaque env = .ok (.opaque ob)) :
    checkOpaqueCaller id expectedType rb = .ok ⟨entry, fn, ob⟩ :=
  Proofs.Elf.Corpus.SqliteDaslBag.Seam.checkOpaqueCaller_eq_ok hfind hlook hty himpl hdir

theorem checkStrictPairedMember_sound {Name : Type} {outerPolicy : DecodePolicy}
    {store : CasStore Name} {manifest : BagManifest Name} {rb : ResolvedBag manifest}
    {spec : MemberSpec} {checked : CheckedPairedMember manifest}
    (hres : resolveBag (some outerPolicy) store manifest = .ok rb)
    (hchk : checkStrictPairedMember spec rb = .ok checked) :
    checked.entry ∈ manifest.members ∧
    checked.entry.id = spec.id ∧
    (∃ tree, store.toDaslStore.objects checked.entry.target tree ∧
      FunctionObj.fromDasl? tree = some checked.fn) ∧
    checked.fn.WF ∧
    checked.fn.id = spec.id ∧
    checked.fn.funcType = spec.expectedType ∧
    checked.fn.impl = .paired .x86_64 spec.expectedBytes false checked.env ∧
    decodeIr .strict checked.env = .ok spec.expectedIr ∧
    checked.ir = spec.expectedIr :=
  Proofs.Elf.Corpus.SqliteDaslBag.Seam.checkStrictPairedMember_sound hres hchk

theorem checkOpaqueCaller_sound {Name : Type} {outerPolicy : DecodePolicy}
    {store : CasStore Name} {manifest : BagManifest Name} {rb : ResolvedBag manifest}
    {id : LogicalId} {expectedType : FuncType} {checked : CheckedOpaqueCaller manifest}
    (hres : resolveBag (some outerPolicy) store manifest = .ok rb)
    (hchk : checkOpaqueCaller id expectedType rb = .ok checked) :
    checked.entry ∈ manifest.members ∧
    checked.entry.id = id ∧
    (∃ tree, store.toDaslStore.objects checked.entry.target tree ∧
      FunctionObj.fromDasl? tree = some checked.fn) ∧
    checked.fn.WF ∧
    checked.fn.id = id ∧
    checked.fn.funcType = expectedType ∧
    ∃ env, checked.fn.impl = .ir env ∧ decodeIr .allowOpaque env = .ok (.opaque checked.opaqueBody) :=
  Proofs.Elf.Corpus.SqliteDaslBag.Seam.checkOpaqueCaller_sound hres hchk

theorem checkOpenImport_sound {Name : Type} {portName : String} {caller : LogicalId}
    {site : UInt64} {target : Option LogicalId} {symbol : String} {expectedType : FuncType}
    {kind : CallKind} {manifest : BagManifest Name} {imp : BagImport}
    (h : checkOpenImport portName caller site target symbol expectedType kind manifest = .ok imp) :
    imp ∈ manifest.imports ∧
    imp.portName = portName ∧ imp.caller = caller ∧ imp.site = site ∧
    imp.target = target ∧ imp.symbol = symbol ∧ imp.expectedType = expectedType ∧
    imp.kind = kind ∧
    (∀ w ∈ manifest.wires, ¬ (w.caller = caller ∧ w.site = site)) ∧
    portName ∈ manifest.toShape.imports.map (·.cut.name) :=
  Proofs.Elf.Corpus.SqliteDaslBag.Seam.checkOpenImport_sound h

theorem checkAmbientExport_sound {Name : Type} {portName : String} {target : LogicalId}
    {symbol : String} {expectedType : FuncType} {manifest : BagManifest Name} {exp : BagExport}
    (h : checkAmbientExport portName target symbol expectedType manifest = .ok exp) :
    exp ∈ manifest.exports ∧
    exp.portName = portName ∧ exp.target = target ∧ exp.fromSite = none ∧
    exp.symbol = symbol ∧ exp.exportedType = expectedType ∧
    portName ∈ manifest.toShape.exports.map (·.cut.name) :=
  Proofs.Elf.Corpus.SqliteDaslBag.Seam.checkAmbientExport_sound h

/-- Composed abstract-CAS DASL-bag-to-execution theorem for the pinned SQLite
3.54.1 ET_REL `computeYMD -> validJulianDay` linked cut. -/
theorem julianDay_dasl_cut_exec_sound {Name : Type} {store : CasStore Name} {root : Name}
    {witness : JulianDayCutWitness Name} {raw : Silmaril.Formats.ELF.Bytes} {pre : MState}
    (hcheck : checkJulianDayCutRoot store root = .ok witness)
    (bound : SqliteJulianDay.Bag.Call.Bound raw)
    (ready : SqliteJulianDay.Bag.Call.Ready raw pre)
    (tailEffects : List Silmaril.X86.MemEvent.Event) :
    let slot := SqliteJulianDay.Bag.Call.stackSlot pre
    let w := SqliteJulianDay.Bag.Call.link slot tailEffects
    let trace := [SqliteJulianDay.Bag.Call.store slot, SqliteJulianDay.Bag.Call.load slot]
    store.toDaslStore.Binding ∧
    (∃ rootTree, store.toDaslStore.objects root rootTree ∧
      BagManifest.fromDasl? rootTree = some witness.manifest) ∧
    witness.manifest.WF ∧
    witness.manifest.toShape.Valid ∧
    (∃ calleeTree, store.toDaslStore.objects witness.callee.entry.target calleeTree ∧
      FunctionObj.fromDasl? calleeTree = some witness.callee.fn ∧
      witness.callee.fn.impl =
        .paired .x86_64 (bytesOfX86 SqliteJulianDay.object.body) false witness.callee.env ∧
      witness.callee.fn.funcType = (validJulianDayObj (Name := Unit)).funcType ∧
      witness.calleeCfg = validJulianDayCfg) ∧
    (∃ callerTree callerEnv, store.toDaslStore.objects witness.caller.entry.target callerTree ∧
      FunctionObj.fromDasl? callerTree = some witness.caller.fn ∧
      witness.caller.fn.impl = .ir callerEnv ∧
      decodeIr .allowOpaque callerEnv = .ok (.opaque witness.caller.opaqueBody)) ∧
    witness.manifest.toShape.wires = w.flatten.wires ∧
    "computeYMD+0x12b:datetimeError" ∈ witness.manifest.toShape.imports.map (·.cut.name) ∧
    (∀ bw ∈ witness.manifest.wires, ¬ (bw.caller = computeYMDId ∧ bw.site = 0x12b)) ∧
    "validJulianDay" ∈ witness.manifest.toShape.exports.map (·.cut.name) ∧
    ∃ final,
      Run (Step.Within w.flatten (w.wiredStep (SqliteJulianDay.Bag.Call.assemblyStep raw slot)))
        SqliteJulianDay.Bag.Call.caller pre trace none final ∧
      Run (Step.Within w.flatten (w.wiredStep (SqliteJulianDay.Bag.Call.irStep raw slot)))
        SqliteJulianDay.Bag.Call.caller pre trace none final ∧
      final.core.rip = SqliteJulianDay.Bag.Call.continuation ∧
      final.core.read .rsp = pre.core.read .rsp ∧
      Memory.WritesOnly pre.memory final.memory slot 8 ∧
      witness.calleeCfg.evalPure 4 [.v64 (pre.core.read .rdi)] =
        some (some (.v32 ((final.core.read .rax).setWidth 32))) :=
  Proofs.Elf.Corpus.SqliteDaslBag.Seam.julianDay_dasl_cut_exec_sound hcheck bound ready tailEffects

/-- Composed strict-resolved abstract-CAS DASL-bag-to-loader execution theorem
for pinned SQLite 3.54.1 GCC `-Og` `libsqlite3.so` leaves (`sqlite3_threadsafe`
and `sqlite3Get4byte`). -/
theorem ogLeafPair_dasl_exeLoaded_sound {Name : Type} {store : CasStore Name} {root : Name}
    {witness : OgLeafPairWitness Name} {fs : List Blob} {bs : List Word}
    {ifn : Word → Option Word} {res : Word} {m : MState}
    (hcheck : checkOgLeafPairRoot store root = .ok witness)
    (loaded : Dyn.ExeLoaded (SqliteBufferLeaves.Og.file :: fs) (0#64 :: bs) ifn false res m.memory) :
    store.toDaslStore.Binding ∧
    (∃ rootTree, store.toDaslStore.objects root rootTree ∧
      BagManifest.fromDasl? rootTree = some witness.manifest) ∧
    witness.manifest.WF ∧
    witness.manifest.toShape.Valid ∧
    (∃ tsTree, store.toDaslStore.objects witness.threadsafe.entry.target tsTree ∧
      FunctionObj.fromDasl? tsTree = some witness.threadsafe.fn ∧
      witness.threadsafe.fn.impl =
        .paired .x86_64 (bytesOfX86 SqliteAssembly.returnOne.bytes) false witness.threadsafe.env ∧
      witness.threadsafe.fn.funcType = (threadsafeObj (Name := Unit)).funcType) ∧
    (∃ g4Tree, store.toDaslStore.objects witness.get4.entry.target g4Tree ∧
      FunctionObj.fromDasl? g4Tree = some witness.get4.fn ∧
      witness.get4.fn.impl =
        .paired .x86_64 (bytesOfX86 SqliteBufferLeaves.Og.get4.code) false witness.get4.env ∧
      witness.get4.fn.funcType = (get4Obj (Name := Unit)).funcType) ∧
    (∀ exit : Word,
      m.core.rip = BitVec.ofNat 64 SqliteTranslationRecord.threadsafeDecl.extent.va.toNat →
      PureLeaf.CallReady m exit →
      ∃ final,
        PureLeaf.FirstReturn exit (m.core.read .rsp).toNat 1 m final ∧
        Reaches Open9.step m final ∧
        final.core.rip = exit ∧
        final.memory = m.memory ∧
        (∀ xs, (final.core.read .rax).setWidth 32 = witness.threadsafePureLeaf.eval xs) ∧
        (∀ s : Silmaril.Process.Syscall.State,
          s.exited = none → s.memory = m.memory →
          Proc.Runs Process.CLI.X86Linux.isa Env.linux ⟨m.core, s⟩ [] ⟨final.core, s⟩)) ∧
    (∀ exit : Word,
      BufferLeaf.Entry m (0#64 + BitVec.ofNat 64 SqliteBufferLeaves.Og.get4.address) exit →
      BufferLeaf.Effect .get4 (0#64 + BitVec.ofNat 64 SqliteBufferLeaves.Og.get4.address)
        SqliteBufferLeaves.Og.get4.code m exit ∧
      BufferLeaf.IR.Implements witness.get4BufferIr .get4) :=
  Proofs.Elf.Corpus.SqliteDaslBag.Seam.ogLeafPair_dasl_exeLoaded_sound hcheck loaded

end Silmaril.Elf.Corpus.SqliteDaslBag.Seam
