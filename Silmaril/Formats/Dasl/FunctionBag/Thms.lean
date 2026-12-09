module

public import Silmaril.Formats.Dasl.FunctionBag.Defs
import Silmaril.Proofs.Formats.Dasl.FunctionBag.Basic

public section

namespace Silmaril.Formats.Dasl.FunctionBag

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.BasicIr

theorem casStore_toDaslStore_binding {Name : Type} (store : CasStore Name) :
    store.toDaslStore.Binding :=
  Proofs.Formats.Dasl.FunctionBag.casStore_toDaslStore_binding store

theorem functionObj_check_iff {Name : Type} (fn : FunctionObj Name) : fn.check = true ↔ fn.WF :=
  Proofs.Formats.Dasl.FunctionBag.functionObj_check_iff fn

theorem functionObj_dasl_roundtrip {Name : Type} (fn : FunctionObj Name) :
    FunctionObj.fromDasl? fn.toDasl = some fn :=
  Proofs.Formats.Dasl.FunctionBag.functionObj_dasl_roundtrip fn

theorem bagManifest_check_iff {Name : Type} (m : BagManifest Name) : m.check = true ↔ m.WF :=
  Proofs.Formats.Dasl.FunctionBag.bagManifest_check_iff m

theorem bagManifest_dasl_roundtrip {Name : Type} (m : BagManifest Name) :
    BagManifest.fromDasl? m.toDasl = some m :=
  Proofs.Formats.Dasl.FunctionBag.bagManifest_dasl_roundtrip m

theorem bagManifest_wf_toShape_valid {Name : Type} {m : BagManifest Name} (h : m.WF) :
    m.toShape.Valid :=
  Proofs.Formats.Dasl.FunctionBag.bagManifest_wf_toShape_valid h

theorem resolveMember_sound {Name : Type} {irPolicy : Option DecodePolicy}
    {store : CasStore Name} {entry : MemberEntry Name} {fn : FunctionObj Name}
    (h : resolveMember irPolicy store entry = .ok fn) :
    ∃ tree, store.toDaslStore.objects entry.target tree ∧
      FunctionObj.fromDasl? tree = some fn ∧
      fn.WF ∧ fn.id = entry.id ∧ fn.funcType = entry.declaredType ∧
      (∀ policy env, irPolicy = some policy → fn.impl.envelope? = some env →
        ∃ dec, decodeIr policy env = .ok dec) :=
  Proofs.Formats.Dasl.FunctionBag.resolveMember_sound h

theorem resolveBag_sound {Name : Type} {irPolicy : Option DecodePolicy}
    {store : CasStore Name} {manifest : BagManifest Name} {resolved : ResolvedBag manifest}
    (h : resolveBag irPolicy store manifest = .ok resolved) :
    manifest.WF ∧ manifest.toShape.Valid ∧
    (∀ entry ∈ manifest.members,
      ∃ fn, resolved.lookup entry.id = some fn ∧
        (∀ hmem : entry.id.toFunctionId ∈ manifest.toShape.members,
          resolved.toFunctionBag.body ⟨entry.id.toFunctionId, hmem⟩ = fn) ∧
        ∃ tree, store.toDaslStore.objects entry.target tree ∧
          FunctionObj.fromDasl? tree = some fn ∧
          fn.WF ∧ fn.id = entry.id ∧ fn.funcType = entry.declaredType ∧
          (∀ policy env, irPolicy = some policy → fn.impl.envelope? = some env →
            ∃ dec, decodeIr policy env = .ok dec)) ∧
    (∀ r ∈ manifest.residual, ∀ blobName, r.blobLink = some blobName →
      ∃ bytes, store.toDaslStore.blobs blobName bytes) ∧
    (∀ exp ∈ manifest.exports,
      ∃ fn, resolved.lookup exp.target = some fn ∧ fn.funcType = exp.exportedType) ∧
    (∀ w ∈ manifest.wires,
      (∃ fnCaller, resolved.lookup w.caller = some fnCaller) ∧
      (∃ fnTarget, resolved.lookup w.target = some fnTarget)) :=
  Proofs.Formats.Dasl.FunctionBag.resolveBag_sound h

theorem resolveBagRoot_sound {Name : Type} {irPolicy : Option DecodePolicy}
    {store : CasStore Name} {root : Name} {manifest : BagManifest Name}
    {resolved : ResolvedBag manifest}
    (h : resolveBagRoot irPolicy store root = .ok ⟨manifest, resolved⟩) :
    (∃ rootTree, store.toDaslStore.objects root rootTree ∧
      BagManifest.fromDasl? rootTree = some manifest) ∧
    resolveBag irPolicy store manifest = .ok resolved :=
  Proofs.Formats.Dasl.FunctionBag.resolveBagRoot_sound h

theorem resolveBag_eq_ok_of_members {Name : Type} {irPolicy : Option DecodePolicy}
    {store : CasStore Name} {manifest : BagManifest Name}
    {pairs : List (MemberEntry Name × FunctionObj Name)}
    (hwf : manifest.WF) (hres : resolveMembers irPolicy store manifest.members = .ok pairs)
    (hblobs : resolveResiduals store manifest.residual = .ok ()) :
    resolveBag irPolicy store manifest = .ok ⟨hwf, pairs, resolveMembers_map_fst hres⟩ :=
  Proofs.Formats.Dasl.FunctionBag.resolveBag_eq_ok_of_members hwf hres hblobs

theorem resolveBag_eq_error_of_members {Name : Type} {irPolicy : Option DecodePolicy}
    {store : CasStore Name} {manifest : BagManifest Name} {err : ResolveError Name}
    (hwf : manifest.WF) (hres : resolveMembers irPolicy store manifest.members = .error err) :
    resolveBag irPolicy store manifest = .error err :=
  Proofs.Formats.Dasl.FunctionBag.resolveBag_eq_error_of_members hwf hres

theorem resolveBagRoot_eq_ok {Name : Type} {irPolicy : Option DecodePolicy}
    {store : CasStore Name} {root : Name} {manifest : BagManifest Name}
    {rb : ResolvedBag manifest}
    (hobj : store.readObj root = .found manifest.toDasl)
    (hbag : resolveBag irPolicy store manifest = .ok rb) :
    resolveBagRoot irPolicy store root = .ok ⟨manifest, rb⟩ :=
  Proofs.Formats.Dasl.FunctionBag.resolveBagRoot_eq_ok hobj hbag

theorem mem_directLinks_iff_mem_drisl_links {Name : Type} {link : Link Name} (tree : Shallow Name) :
    link ∈ tree.directLinks ↔ link ∈ Silmaril.Formats.Cbor.Drisl.links (Wire.toOrdered tree) :=
  Proofs.Formats.Dasl.FunctionBag.mem_directLinks_iff_mem_drisl_links tree

theorem depthOne_store_depends_acyclic {Name : Type} {store : Store Name} {manifestName : Name}
    (hleaves : ∀ ⦃c tree⦄, c ≠ manifestName → store.objects c tree →
      ∀ child, Link.obj child ∉ tree.directLinks)
    (hnoSelf : ∀ ⦃tree⦄, store.objects manifestName tree →
      Link.obj manifestName ∉ tree.directLinks) :
    ∀ c, ¬ _root_.Relation.TransGen (fun parent child => Depends store child parent) c c :=
  Proofs.Formats.Dasl.FunctionBag.depthOne_store_depends_acyclic hleaves hnoSelf

end Silmaril.Formats.Dasl.FunctionBag
