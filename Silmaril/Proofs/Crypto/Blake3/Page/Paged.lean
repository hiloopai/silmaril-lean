module

public import Silmaril.Crypto.Blake3.Page.Paged.Defs
import Silmaril.Crypto.Blake3.Page.Swar.Thms
import Silmaril.Prelude.Paged.Thms
import Init.Data.List.TakeDrop
import Init.Omega

/-! Proofs for `Silmaril.Crypto.Blake3.Page.Paged.Thms`. -/

set_option exponentiation.threshold 8192

public section

namespace Silmaril.Proofs.Crypto.Blake3.Page.Paged

open Silmaril Silmaril.Crypto.Blake3

variable {P : Type} {width : Nat} [ByteView P width] [ChunkView P width]

theorem flatMap_blake3Chunks (x : PagedBytes P) : x.blake3Chunks.flatMap Blake3Page.toListLE = x.padded := by
  rw [PagedBytes.blake3Chunks, PagedBytes.padded, List.flatMap_assoc]
  apply List.flatMap_congr
  intro p _
  rw [ChunkView.bytes_eq p, List.flatMap_map, List.flatMap_def]

theorem length_flatMap_toListLE : ∀ pages : List Blake3Page,
    (pages.flatMap Blake3Page.toListLE).length = 1024 * pages.length
  | [] => rfl
  | page :: pages => by
    rw [List.flatMap_cons, List.length_append, Blake3Page.length_toListLE, length_flatMap_toListLE pages,
      List.length_cons]
    omega

theorem flatMap_take : ∀ (pages : List Blake3Page) (m : Nat),
    (pages.take m).flatMap Blake3Page.toListLE = (pages.flatMap Blake3Page.toListLE).take (1024 * m)
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | page :: pages, m + 1 => by
    rw [List.take_succ_cons, List.flatMap_cons, List.flatMap_cons, flatMap_take pages m, List.take_append,
      Blake3Page.length_toListLE, show 1024 * (m + 1) - 1024 = 1024 * m by omega,
      List.take_of_length_le (l := page.toListLE) (by rw [Blake3Page.length_toListLE]; omega)]

theorem length_blake3Chunks (x : PagedBytes P) :
    1024 * x.blake3Chunks.length = width * pageCount width x.size := by
  rw [← length_flatMap_toListLE, flatMap_blake3Chunks, PagedBytes.length_padded]

theorem pageCount_le (x : PagedBytes P) : pageCount 1024 x.size ≤ x.blake3Chunks.length := by
  have cover := le_mul_pageCount (ByteView.width_pos P) x.size
  have count := length_blake3Chunks x
  show (x.size + 1024 - 1) / 1024 ≤ _
  apply (Nat.div_le_iff_le_mul_add_pred (by decide)).mpr
  omega

theorem valid (x : PagedBytes P) : x.blake3Input.Valid := by
  show (x.blake3Chunks.take (pageCount 1024 x.size)).length = (x.size + 1023) / 1024
  rw [List.length_take, Nat.min_eq_left (pageCount_le x)]
  rfl

theorem bytes_blake3Input (x : PagedBytes P) : x.blake3Input.bytes = x.toBytes := by
  show ((x.blake3Chunks.take (pageCount 1024 x.size)).flatMap Blake3Page.toListLE).take x.size = _
  rw [flatMap_take, flatMap_blake3Chunks, List.take_take,
    Nat.min_eq_left (le_mul_pageCount (by decide : 0 < 1024) x.size)]
  rfl

end Silmaril.Proofs.Crypto.Blake3.Page.Paged
