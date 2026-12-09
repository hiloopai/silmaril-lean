module

public import Silmaril.Formats.Dasl.FunctionBag.Wire.Defs
import Silmaril.Proofs.Formats.Dasl.FunctionBag.Wire

public section

namespace Silmaril.Formats.Dasl.FunctionBag.Wire

open Silmaril.Formats.Dasl

theorem bdaslCid_val_length (cid : Dasl.Wire.BdaslCid) : cid.val.length = 36 :=
  Proofs.Formats.Dasl.FunctionBag.Wire.bdaslCid_val_length cid

theorem bdasl_obj_blob_disjoint (cid : Dasl.Wire.BdaslCid) :
    ¬ (Dasl.Wire.Profile.bdasl.objectName cid = true ∧ bdaslBlobName cid = true) :=
  Proofs.Formats.Dasl.FunctionBag.Wire.bdasl_obj_blob_disjoint cid

theorem casOfBdasl_disjoint_domains (readBytes : ByteReader Dasl.Wire.BdaslCid) :
    (casOfBdasl readBytes).toDaslStore.DisjointDomains :=
  Proofs.Formats.Dasl.FunctionBag.Wire.casOfBdasl_disjoint_domains readBytes

theorem casOfBdasl_readObj_raw_invalid (readBytes : ByteReader Dasl.Wire.BdaslCid)
    {cid : Dasl.Wire.BdaslCid} (hraw : bdaslBlobName cid = true) :
    (casOfBdasl readBytes).readObj cid = .invalidWire :=
  Proofs.Formats.Dasl.FunctionBag.Wire.casOfBdasl_readObj_raw_invalid readBytes hraw

theorem casOfBdasl_readBlob_obj_invalid (readBytes : ByteReader Dasl.Wire.BdaslCid)
    {cid : Dasl.Wire.BdaslCid} (hobj : Dasl.Wire.Profile.bdasl.objectName cid = true) :
    (casOfBdasl readBytes).readBlob cid = .invalidWire :=
  Proofs.Formats.Dasl.FunctionBag.Wire.casOfBdasl_readBlob_obj_invalid readBytes hobj

theorem bdasl_roundtrip_pair (tree : Shallow Dasl.Wire.BdaslCid)
    (hsmall : smallNoDictB tree = true)
    (hlinks : allBdaslLinksSupportedB tree = true) :
    Dasl.Wire.Profile.bdasl.render? tree = some (bdaslBytes tree) ∧
      Dasl.Wire.Profile.bdasl.parse? (bdaslBytes tree) = some tree :=
  Proofs.Formats.Dasl.FunctionBag.Wire.bdasl_roundtrip_pair tree hsmall hlinks

end Silmaril.Formats.Dasl.FunctionBag.Wire
