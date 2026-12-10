module

public import Silmaril.Formats.Sqlite.PageTree.Defs
public import Silmaril.Prelude.Bytes.Thms
import Silmaril.Proofs.Formats.Sqlite.PageTree.Store

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree

/-- Packing a list into positive-width little-endian chunks and decoding those chunks recovers the
original list. -/
theorem chunksBytes_packChunksAux {c : Nat} (hc : 0 < c) :
    ∀ fuel bytes, bytes.length ≤ fuel →
      Silmaril.KBytes.chunksBytes c bytes.length (packChunksAux c fuel bytes) = bytes :=
  Silmaril.Proofs.Formats.Sqlite.PageTree.chunksBytes_packChunksAux hc

/-- `packChunks` is observationally equivalent to the byte sequence it packs. -/
theorem chunksBytes_packChunks {c : Nat} (hc : 0 < c) (bytes : List UInt8) :
    Silmaril.KBytes.chunksBytes c bytes.length (packChunks c bytes) = bytes :=
  chunksBytes_packChunksAux hc bytes.length bytes (Nat.le_refl _)

namespace Config

@[simp] theorem pageChunks_eq (cfg : Config) : cfg.pageChunks = 2 ^ cfg.pageExp := rfl

@[simp] theorem pageSize_eq (cfg : Config) : cfg.pageSize = chunkSize * 2 ^ cfg.pageExp := rfl

@[simp] theorem usableSize_eq (cfg : Config) : cfg.usableSize = cfg.pageSize - cfg.reserved := rfl

/-- The stored reserved tail is bounded by the physical page size. -/
theorem reserved_le_pageSize (cfg : Config) : cfg.reserved ≤ cfg.pageSize := cfg.reserved_le

/-- A dense usable-stream offset maps to a physical offset in the same page prefix. -/
theorem usableLogicalToPhysical?_eq_some {cfg : Config} {logicalOffset : Nat}
    (husable : cfg.usableSize ≠ 0) :
    cfg.usableLogicalToPhysical? logicalOffset =
      some ((logicalOffset / cfg.usableSize) * cfg.pageSize + logicalOffset % cfg.usableSize) := by
  simp only [usableLogicalToPhysical?, husable, ↓reduceIte]

end Config

namespace Store

/-- Build canonical 512-byte-chunk kernel storage from a byte list. -/
def ofList (bytes : List UInt8) : Store :=
  let tree := Silmaril.KBytes.ofChunks chunkSize bytes.length (packChunks chunkSize bytes)
  have hwf : tree.wf = true := Silmaril.KBytes.wf_ofChunks chunkSize bytes.length _
  have hto : tree.toList = bytes := by
    rw [Silmaril.KBytes.toList_ofChunks]
    exact chunksBytes_packChunks (by decide : 0 < chunkSize) bytes
  have hlen : tree.len = bytes.length := by
    have hlength := Silmaril.KBytes.length_toList tree hwf
    rw [hto] at hlength
    exact hlength.symm
  ⟨tree, hwf, bytes.length, hlen⟩

/-- Build canonical storage from the project's compact `Bytes` wrapper. -/
def ofBytes (bytes : Silmaril.Formats.Bytes) : Store := ofList bytes.toList

@[simp] theorem toList_ofList (bytes : List UInt8) : (ofList bytes).toList = bytes := by
  change (Silmaril.KBytes.ofChunks chunkSize bytes.length (packChunks chunkSize bytes)).toList = bytes
  rw [Silmaril.KBytes.toList_ofChunks]
  exact chunksBytes_packChunks (by decide : 0 < chunkSize) bytes

@[simp] theorem logicalLen_ofList (bytes : List UInt8) : (ofList bytes).logicalLen = bytes.length := by
  rfl

/-- Store byte lookup is exactly byte-list lookup for any well-formed store. -/
theorem byte?_eq_toList (store : Store) (offset : Nat) :
    store.byte? offset = store.toList[offset]? :=
  Silmaril.Proofs.Formats.Sqlite.PageTree.byte?_eq_toList store offset

@[simp] theorem byte?_ofList (bytes : List UInt8) (offset : Nat) :
    (ofList bytes).byte? offset = bytes[offset]? := by
  rw [byte?_eq_toList]
  simp

/-- Little-endian reads have exact bounds and match `KBytes.leVal` of the requested window. -/
theorem readLE?_eq (store : Store) (offset width : Nat) :
    store.readLE? offset width =
      if offset + width ≤ store.logicalLen then
        some (Silmaril.KBytes.leVal ((store.toList.drop offset).take width))
      else none :=
  Silmaril.Proofs.Formats.Sqlite.PageTree.readLE?_eq store offset width

@[simp] theorem readLE?_ofList (bytes : List UInt8) (offset width : Nat) :
    (ofList bytes).readLE? offset width =
      if offset + width ≤ bytes.length then
        some (Silmaril.KBytes.leVal ((bytes.drop offset).take width))
      else none := by
  rw [readLE?_eq]
  simp

@[simp] theorem toList_ofBytes (bytes : Silmaril.Formats.Bytes) : (ofBytes bytes).toList = bytes.toList :=
  toList_ofList bytes.toList

@[simp] theorem byte?_ofBytes (bytes : Silmaril.Formats.Bytes) (offset : Nat) :
    (ofBytes bytes).byte? offset = bytes.toList[offset]? := by
  simp [ofBytes]

end Store

namespace Image

/-- In-range page byte reads are exactly reads at the corresponding physical file offset. -/
theorem pageByte?_eq_store {image : Image} {pageNumber byteOffset : Nat}
    (hpage0 : pageNumber ≠ 0)
    (hpage : pageNumber ≤ image.logicalPageCount)
    (hoff : byteOffset < image.cfg.pageSize) :
    image.pageByte? pageNumber byteOffset =
      image.store.byte? (image.cfg.physicalOffset pageNumber byteOffset) := by
  simp only [pageByte?, hpage0, Nat.not_lt_of_ge hpage, Nat.not_le_of_gt hoff, or_self, ↓reduceIte]

/-- Usable page reads are physical page reads before the reserved tail. -/
theorem usableByte?_eq_pageByte? {image : Image} {pageNumber usableOffset : Nat}
    (hoff : usableOffset < image.cfg.usableSize) :
    image.usableByte? pageNumber usableOffset = image.pageByte? pageNumber usableOffset := by
  exact ite_eq_right (Nat.not_le_of_gt hoff)

/-- The reserved tail is not reachable through `usableByte?`. -/
theorem usableByte?_reserved_tail {image : Image} {pageNumber usableOffset : Nat}
    (hoff : image.cfg.usableSize ≤ usableOffset) :
    image.usableByte? pageNumber usableOffset = none := by
  exact ite_eq_left hoff

/-- Dense usable-stream reads agree with the corresponding page/usable-offset read. -/
theorem usableLogicalByte?_eq {image : Image} {logicalOffset : Nat}
    (husable : image.cfg.usableSize ≠ 0) :
    image.usableLogicalByte? logicalOffset =
      image.usableByte? (logicalOffset / image.cfg.usableSize + 1)
        (logicalOffset % image.cfg.usableSize) := by
  simp only [usableLogicalByte?, husable, ↓reduceDIte]

/-- In-range little-endian page reads are physical little-endian reads at the mapped offset. -/
theorem pageReadLE?_eq_store {image : Image} {pageNumber byteOffset width : Nat}
    (hpage0 : pageNumber ≠ 0)
    (hpage : pageNumber ≤ image.logicalPageCount)
    (hwidth : byteOffset + width ≤ image.cfg.pageSize) :
    image.pageReadLE? pageNumber byteOffset width =
      image.store.readLE? (image.cfg.physicalOffset pageNumber byteOffset) width := by
  simp only [pageReadLE?, hpage0, Nat.not_lt_of_ge hpage, Nat.not_lt_of_ge hwidth, or_self,
    ↓reduceIte]

/-- In-range big-endian page reads are physical big-endian reads at the mapped offset. -/
theorem pageReadBE?_eq_store {image : Image} {pageNumber byteOffset width : Nat}
    (hpage0 : pageNumber ≠ 0)
    (hpage : pageNumber ≤ image.logicalPageCount)
    (hwidth : byteOffset + width ≤ image.cfg.pageSize) :
    image.pageReadBE? pageNumber byteOffset width =
      image.store.readBE? (image.cfg.physicalOffset pageNumber byteOffset) width := by
  simp only [pageReadBE?, hpage0, Nat.not_lt_of_ge hpage, Nat.not_lt_of_ge hwidth, or_self,
    ↓reduceIte]

end Image

end Silmaril.Formats.Sqlite.PageTree
