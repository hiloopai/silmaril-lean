module

public import Silmaril.Formats.Sqlite.PageTree.Defs
public import Silmaril.Prelude.Bytes.Thms

/-! Packing and bounded lookup proofs for the SQLite page tree. -/

public section

namespace Silmaril.Proofs.Formats.Sqlite.PageTree

open Silmaril.Formats.Sqlite.PageTree
open Silmaril.Formats.Sqlite.PageTree.Store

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

end Silmaril.Proofs.Formats.Sqlite.PageTree
