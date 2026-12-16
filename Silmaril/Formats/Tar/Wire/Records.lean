module

public import Silmaril.Prelude.ByteStruct.Thms
public import Silmaril.Prelude.CUnion.Defs
public import Silmaril.Prelude.PointerMeta.Bytes
public import Silmaril.Prelude.PointerMeta.Full
import Silmaril.Prelude.ByteStruct.Derive
import Silmaril.Prelude.CUnion.Derive

@[expose] public section

namespace Silmaril.Formats.Tar.Wire

open Blob (FixedBytes)

abbrev RawBlock := FixedBytes 512

@[c_struct]
structure V7 where
  name : FixedBytes 100
  mode : FixedBytes 8
  uid : FixedBytes 8
  gid : FixedBytes 8
  size : FixedBytes 12
  mtime : FixedBytes 12
  chksum : FixedBytes 8
  typeflag : UInt8
  linkname : FixedBytes 100

@[c_struct]
structure Ustar where
  name : FixedBytes 100
  mode : FixedBytes 8
  uid : FixedBytes 8
  gid : FixedBytes 8
  size : FixedBytes 12
  mtime : FixedBytes 12
  chksum : FixedBytes 8
  typeflag : UInt8
  linkname : FixedBytes 100
  magic : FixedBytes 6
  version : FixedBytes 2
  uname : FixedBytes 32
  gname : FixedBytes 32
  devmajor : FixedBytes 8
  devminor : FixedBytes 8
  «prefix» : FixedBytes 155

@[c_struct]
structure Sparse where
  offset : FixedBytes 12
  numbytes : FixedBytes 12

@[c_struct]
structure SparseHeader where
  sp : Vector Sparse 21
  isextended : UInt8

@[c_struct]
structure OldGNU where
  unused_pad1 : FixedBytes 345
  atime : FixedBytes 12
  ctime : FixedBytes 12
  offset : FixedBytes 12
  longnames : FixedBytes 4
  unused_pad2 : UInt8
  sp : Vector Sparse 4
  isextended : UInt8
  realsize : FixedBytes 12

@[c_struct]
structure Star where
  name : FixedBytes 100
  mode : FixedBytes 8
  uid : FixedBytes 8
  gid : FixedBytes 8
  size : FixedBytes 12
  mtime : FixedBytes 12
  chksum : FixedBytes 8
  typeflag : UInt8
  linkname : FixedBytes 100
  magic : FixedBytes 6
  version : FixedBytes 2
  uname : FixedBytes 32
  gname : FixedBytes 32
  devmajor : FixedBytes 8
  devminor : FixedBytes 8
  «prefix» : FixedBytes 131
  atime : FixedBytes 12
  ctime : FixedBytes 12

@[c_struct]
structure StarIn where
  fill : FixedBytes 345
  «prefix» : FixedBytes 1
  fill2 : UInt8
  fill3 : FixedBytes 8
  isextended : UInt8
  sp : Vector Sparse 4
  realsize : FixedBytes 12
  offset : FixedBytes 12
  atime : FixedBytes 12
  ctime : FixedBytes 12
  mfill : FixedBytes 8
  xmagic : FixedBytes 4

abbrev StarExt := SparseHeader

@[c_union]
inductive Block where
  | buffer (bytes : RawBlock)
  | header (value : Ustar)
  | star_header (value : Star)
  | oldgnu_header (value : OldGNU)
  | sparse_header (value : SparseHeader)
  | star_in_header (value : StarIn)
  | star_ext_header (value : StarExt)

set_option synthInstance.maxSize 256 in
instance (priority := low) Block.storedFields : PointerMeta.Children Block := inferInstance

instance star_coherentIn {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar] :
    PointerMeta.FullIn abi Star ScalarABI.CScalar := by
  refine PointerMeta.FullIn.ofAgrees abi Star ScalarABI.CScalar
    ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, .inl rfl, ?_⟩⟩
  repeat' first | exact fun i => Fin.elim0 i | (apply Fin.cases; · rfl)

end Silmaril.Formats.Tar.Wire
