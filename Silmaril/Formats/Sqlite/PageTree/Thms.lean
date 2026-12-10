module

public import Silmaril.Formats.Sqlite.PageTree.Defs
public import Silmaril.Prelude.Bytes.Thms
import Init.Omega

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree

/-- Packing a list into positive-width little-endian chunks and decoding those chunks recovers the
original list. -/
theorem chunksBytes_packChunksAux {c : Nat} (hc : 0 < c) :
    ∀ fuel bytes, bytes.length ≤ fuel →
      Silmaril.KBytes.chunksBytes c bytes.length (packChunksAux c fuel bytes) = bytes := by
  intro fuel
  induction fuel with
  | zero =>
      intro bytes hlen
      have hzero : bytes.length = 0 := by omega
      have hnil : bytes = [] := List.eq_nil_of_length_eq_zero hzero
      subst hnil
      rfl
  | succ fuel ih =>
      intro bytes hlen
      by_cases hnil : bytes = []
      · subst hnil
        rfl
      · have hdrop : (bytes.drop c).length ≤ fuel := by
          simp [List.length_drop]
          have hpos : 0 < bytes.length := Nat.pos_of_ne_zero (by
            intro hzero
            exact hnil (List.eq_nil_of_length_eq_zero hzero))
          omega
        have htakeLen : (bytes.take c).length = min c bytes.length := by simp
        have hunpack : Silmaril.KBytes.unpack (min c bytes.length)
              (Silmaril.KBytes.leVal (bytes.take c)) = bytes.take c := by
          rw [← htakeLen]
          exact Silmaril.KBytes.unpack_leVal (bytes.take c)
        have hdropLen : (bytes.drop c).length = bytes.length - c := by simp [List.length_drop]
        have hrec : Silmaril.KBytes.chunksBytes c (bytes.length - c)
              (packChunksAux c fuel (bytes.drop c)) = bytes.drop c := by
          rw [← hdropLen]
          exact ih (bytes.drop c) hdrop
        calc
          Silmaril.KBytes.chunksBytes c bytes.length (packChunksAux c (fuel + 1) bytes)
              = bytes.take c ++ bytes.drop c := by
                simp [packChunksAux, hnil, Silmaril.KBytes.chunksBytes, hunpack, hrec]
          _ = bytes := List.take_append_drop c bytes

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
  unfold usableLogicalToPhysical?
  have husable' : ¬(chunkSize * 2 ^ cfg.pageExp - cfg.reserved = 0) := by
    simpa [Config.usableSize, Config.pageSize, Config.pageChunks] using husable
  simp [husable', Config.usableSize, Config.pageSize, Config.pageChunks]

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
    store.byte? offset = store.toList[offset]? := by
  unfold byte? toList
  by_cases h : offset < store.logicalLen
  · have h' : offset < store.bytes.len := by
      rw [store.len_eq]
      exact h
    simp [h, Silmaril.KBytes.get?_eq store.bytes store.wf offset]
  · have hnone : store.bytes.toList[offset]? = none := by
      rw [List.getElem?_eq_none_iff]
      have hlen := Silmaril.KBytes.length_toList store.bytes store.wf
      rw [store.len_eq] at hlen
      omega
    simp [h, hnone]

@[simp] theorem byte?_ofList (bytes : List UInt8) (offset : Nat) :
    (ofList bytes).byte? offset = bytes[offset]? := by
  rw [byte?_eq_toList]
  simp

/-- Little-endian reads have exact bounds and match `KBytes.leVal` of the requested window. -/
theorem readLE?_eq (store : Store) (offset width : Nat) :
    store.readLE? offset width =
      if offset + width ≤ store.logicalLen then
        some (Silmaril.KBytes.leVal ((store.toList.drop offset).take width))
      else none := by
  unfold readLE? toList
  by_cases h : offset + width ≤ store.logicalLen
  · have hbytes : offset + width ≤ store.bytes.len := by
      rw [store.len_eq]
      exact h
    have hlen := Silmaril.KBytes.length_toList store.bytes store.wf
    have hlen' : store.bytes.toList.length = store.logicalLen := by
      rw [hlen, store.len_eq]
    simp [h, Silmaril.KBytes.readLE_eq store.bytes store.wf offset width, hlen']
  · simp [h]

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
  unfold pageByte?
  have hcond : ¬(pageNumber = 0 ∨ image.logicalPageCount < pageNumber ∨
      chunkSize * 2 ^ image.cfg.pageExp ≤ byteOffset) := by
    simp [hpage0, Nat.not_lt_of_ge hpage]
    simpa [Config.pageSize, Config.pageChunks] using Nat.not_le_of_gt hoff
  simp [hcond, Config.pageSize, Config.pageChunks]

/-- Usable page reads are physical page reads before the reserved tail. -/
theorem usableByte?_eq_pageByte? {image : Image} {pageNumber usableOffset : Nat}
    (hoff : usableOffset < image.cfg.usableSize) :
    image.usableByte? pageNumber usableOffset = image.pageByte? pageNumber usableOffset := by
  unfold usableByte?
  have hcond : ¬(chunkSize * 2 ^ image.cfg.pageExp - image.cfg.reserved ≤ usableOffset) := by
    simpa [Config.usableSize, Config.pageSize, Config.pageChunks] using Nat.not_le_of_gt hoff
  simp [hcond, Config.usableSize, Config.pageSize, Config.pageChunks]

/-- The reserved tail is not reachable through `usableByte?`. -/
theorem usableByte?_reserved_tail {image : Image} {pageNumber usableOffset : Nat}
    (hoff : image.cfg.usableSize ≤ usableOffset) :
    image.usableByte? pageNumber usableOffset = none := by
  unfold usableByte?
  have hcond : chunkSize * 2 ^ image.cfg.pageExp - image.cfg.reserved ≤ usableOffset := by
    simpa [Config.usableSize, Config.pageSize, Config.pageChunks] using hoff
  simp [hcond, Config.usableSize, Config.pageSize, Config.pageChunks]

/-- Dense usable-stream reads agree with the corresponding page/usable-offset read. -/
theorem usableLogicalByte?_eq {image : Image} {logicalOffset : Nat}
    (husable : image.cfg.usableSize ≠ 0) :
    image.usableLogicalByte? logicalOffset =
      image.usableByte? (logicalOffset / image.cfg.usableSize + 1)
        (logicalOffset % image.cfg.usableSize) := by
  unfold usableLogicalByte?
  have husable' : ¬(chunkSize * 2 ^ image.cfg.pageExp - image.cfg.reserved = 0) := by
    simpa [Config.usableSize, Config.pageSize, Config.pageChunks] using husable
  simp [husable', Config.usableSize, Config.pageSize, Config.pageChunks]

/-- In-range little-endian page reads are physical little-endian reads at the mapped offset. -/
theorem pageReadLE?_eq_store {image : Image} {pageNumber byteOffset width : Nat}
    (hpage0 : pageNumber ≠ 0)
    (hpage : pageNumber ≤ image.logicalPageCount)
    (hwidth : byteOffset + width ≤ image.cfg.pageSize) :
    image.pageReadLE? pageNumber byteOffset width =
      image.store.readLE? (image.cfg.physicalOffset pageNumber byteOffset) width := by
  unfold pageReadLE?
  have hcond : ¬(pageNumber = 0 ∨ image.logicalPageCount < pageNumber ∨
      chunkSize * 2 ^ image.cfg.pageExp < byteOffset + width) := by
    simp [hpage0, Nat.not_lt_of_ge hpage]
    have : ¬(image.cfg.pageSize < byteOffset + width) := Nat.not_lt_of_ge hwidth
    simpa [Config.pageSize, Config.pageChunks] using this
  simp [hcond, Config.pageSize, Config.pageChunks]

/-- In-range big-endian page reads are physical big-endian reads at the mapped offset. -/
theorem pageReadBE?_eq_store {image : Image} {pageNumber byteOffset width : Nat}
    (hpage0 : pageNumber ≠ 0)
    (hpage : pageNumber ≤ image.logicalPageCount)
    (hwidth : byteOffset + width ≤ image.cfg.pageSize) :
    image.pageReadBE? pageNumber byteOffset width =
      image.store.readBE? (image.cfg.physicalOffset pageNumber byteOffset) width := by
  unfold pageReadBE?
  have hcond : ¬(pageNumber = 0 ∨ image.logicalPageCount < pageNumber ∨
      chunkSize * 2 ^ image.cfg.pageExp < byteOffset + width) := by
    simp [hpage0, Nat.not_lt_of_ge hpage]
    have : ¬(image.cfg.pageSize < byteOffset + width) := Nat.not_lt_of_ge hwidth
    simpa [Config.pageSize, Config.pageChunks] using this
  simp [hcond, Config.pageSize, Config.pageChunks]

end Image

end Silmaril.Formats.Sqlite.PageTree
