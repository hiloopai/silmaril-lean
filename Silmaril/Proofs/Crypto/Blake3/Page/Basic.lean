module

public import Silmaril.Crypto.Blake3.Page.Defs
import Silmaril.Crypto.Blake3.Fold.Thms
import Silmaril.Prelude.Sector.Page.Thms
import Silmaril.Prelude.Bytes.Digits.Thms
import Silmaril.Prelude.BinTree.Thms
import Init.Data.List.TakeDrop
import Init.Omega

/-! Proofs for `Silmaril.Crypto.Blake3.Page.Thms`. -/

set_option exponentiation.threshold 8192

public section

namespace Silmaril.Proofs.Crypto.Blake3.Page

open Silmaril Silmaril.KBytes Silmaril.Crypto.Blake3

/-! ## Base-256 digits -/

theorem getElem_unpack : ∀ (k v i : Nat) (h : i < (unpack k v).length),
    (unpack k v)[i] = UInt8.ofNat (v / 256 ^ i)
  | 0, _, _, h => by simp [unpack] at h
  | k + 1, v, 0, _ => by simp [unpack]
  | k + 1, v, i + 1, h => by
    simp only [unpack, List.getElem_cons_succ]
    rw [getElem_unpack k (v / 256) i, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem unpack_add : ∀ (a b v : Nat), unpack (a + b) v = unpack a v ++ unpack b (v / 256 ^ a)
  | 0, b, v => by simp [unpack]
  | a + 1, b, v => by
    rw [Nat.add_right_comm, unpack, unpack, unpack_add a b (v / 256), Nat.div_div_eq_div_mul,
      Nat.pow_succ, Nat.mul_comm (256 ^ a)]
    rfl

theorem take_unpack {a k : Nat} (le : a ≤ k) (v : Nat) : (unpack k v).take a = unpack a v := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [unpack_add, List.take_left' (length_unpack a v)]

theorem drop_unpack (a b v : Nat) : (unpack (a + b) v).drop a = unpack b (v / 256 ^ a) := by
  rw [unpack_add, List.drop_left' (length_unpack a v)]

/-- Base-`B` digits `[i, i + k)` of `m` are unchanged by reducing `m` modulo `B ^ n`, `i + k ≤ n`. -/
theorem div_mod_of_mod {B : Nat} (m : Nat) {i k n : Nat} (le : i + k ≤ n) :
    m % B ^ n / B ^ i % B ^ k = m / B ^ i % B ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_assoc, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.pow_add,
    Nat.mod_mul_right_mod]

theorem unpack_mod {k n : Nat} (le : k ≤ n) (v : Nat) : unpack k (v % 256 ^ n) = unpack k v := by
  apply List.ext_getElem (by simp [length_unpack])
  intro i h1 _
  rw [getElem_unpack, getElem_unpack]
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat']
  rw [length_unpack] at h1
  rw [show (2 : Nat) ^ 8 = 256 ^ 1 from rfl, div_mod_of_mod v (by omega)]

theorem getD_unpack (len m pos : Nat) :
    ((unpack len m)[pos]?).getD 0 = UInt8.ofNat (m % 256 ^ len / 256 ^ pos) := by
  by_cases lt : pos < len
  · rw [List.getElem?_eq_getElem (by rw [length_unpack]; exact lt), Option.getD_some,
      getElem_unpack]
    apply UInt8.toNat.inj
    simp only [UInt8.toNat_ofNat']
    have := div_mod_of_mod (B := 256) m (i := pos) (k := 1) (n := len) (by omega)
    rw [show (2 : Nat) ^ 8 = 256 ^ 1 from rfl, this]
  · rw [List.getElem?_eq_none (by rw [length_unpack]; omega), Option.getD_none,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

/-! ## Words and blocks -/

theorem pack_digits (x : Nat) :
    packWord (UInt8.ofNat x) (UInt8.ofNat (x / 256)) (UInt8.ofNat (x / 256 ^ 2))
      (UInt8.ofNat (x / 256 ^ 3)) = UInt32.ofNat x := by
  apply UInt32.toNat.inj
  simp only [packWord, Crypto.Word.pack32LE, Crypto.ofBytesLE32, UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  have h2 : (256 : Nat) ^ 2 = 65536 := rfl
  have h3 : (256 : Nat) ^ 3 = 16777216 := rfl
  have h32 : (2 : Nat) ^ 32 = 4294967296 := rfl
  rw [h2, h3, h32]
  omega

theorem wordAt_eq (m j : Nat) : wordAt m j = UInt32.ofNat (m / 256 ^ (4 * j)) := by
  rw [wordAt, Nat.shiftRight_eq_div_pow, Nat.pow_mul, Nat.pow_mul,
    show (2 : Nat) ^ 32 = 256 ^ 4 from rfl]

theorem getElem_blockWords (m j : Nat) (h : j < 16) : (blockWords m)[j] = wordAt m j := by
  match j, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => omega

theorem wordAt_mod (m j : Nat) (h : j < 16) : wordAt (m % 256 ^ 64) j = wordAt m j := by
  rw [wordAt_eq, wordAt_eq]
  apply UInt32.toNat.inj
  simp only [UInt32.toNat_ofNat']
  have h32 : (2 : Nat) ^ 32 = 256 ^ 4 := rfl
  rw [h32, div_mod_of_mod m (by omega)]

theorem getElem_blockOfNat (m j : Nat) (h : j < 16) : (blockOfNat m)[j] = wordAt m j := by
  rw [blockOfNat, getElem_blockWords _ _ h, show (2 : Nat) ^ 512 = 256 ^ 64 from rfl, wordAt_mod m j h]

/-- `paddedBlock` of the low `len` bytes of `m` is the block of `m` masked to those bytes. -/
theorem paddedBlock_unpack (len m : Nat) : paddedBlock (unpack len m) = blockOfNat (m % 256 ^ len) := by
  apply Vector.ext
  intro j hj
  rw [getElem_blockOfNat _ _ hj, wordAt_eq]
  simp only [paddedBlock, loadWords, Vector.getElem_ofFn, getD_unpack]
  rw [← pack_digits]
  simp only [Nat.div_div_eq_div_mul, ← Nat.pow_succ, ← Nat.pow_add]

/-- `blockOfNat` reads only the low 512 bits. -/
theorem blockOfNat_mod (m : Nat) : blockOfNat (m % 256 ^ 64) = blockOfNat m := by
  apply Vector.ext
  intro j hj
  rw [getElem_blockOfNat _ _ hj, getElem_blockOfNat _ _ hj, wordAt_mod m j hj]

theorem chunkInput_eq (root first last : Bool) (chunk : Nat) (cv : CV) (bytes : Bytes) :
    chunkInput root first last chunk cv bytes =
      wordsInput root first last chunk cv (paddedBlock bytes) bytes.length := rfl

theorem shiftRight_512 (m : Nat) : m >>> 512 = m / 256 ^ 64 := by
  rw [Nat.shiftRight_eq_div_pow]; rfl

/-! ## Chains -/

section Compress

variable (compress : Input → CV)

theorem chunkChain_unpack (root : Bool) (chunk : Nat) : ∀ (more : Nat) (first : Bool) (cv : CV)
    (len m : Nat), 64 * more ≤ len →
    chunkChain compress root chunk more first cv (unpack len m) =
      numChain compress root chunk more first cv len m
  | 0, first, cv, len, m, _ => by
    rw [chunkChain, numChain, chunkInput_eq, paddedBlock_unpack, length_unpack]
  | more + 1, first, cv, len, m, bound => by
    obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le (show 64 ≤ len by omega)
    rw [chunkChain, numChain, take_unpack (by omega), drop_unpack, chunkInput_eq,
      paddedBlock_unpack, length_unpack, blockOfNat_mod, Nat.add_sub_cancel_left, shiftRight_512]
    exact chunkChain_unpack root chunk more false _ rest _ (by omega)

theorem chunkOutput_unpack (root : Bool) (chunk len m : Nat) :
    chunkOutput compress root ⟨chunk, unpack len m⟩ = numChunkOutput compress root chunk len m := by
  rw [chunkOutput, numChunkOutput]
  simp only [length_unpack]
  exact chunkChain_unpack compress root chunk _ true iv len m
    (Nat.le_trans (Nat.mul_div_le _ _) (Nat.sub_le _ _))

/-- `k + 1` non-final blocks from the number `a`, followed by any bytes. -/
theorem chunkChain_steps (root : Bool) (chunk more : Nat) (rest : Bytes) : ∀ (k : Nat) (first : Bool)
    (cv : CV) (a : Nat),
    chunkChain compress root chunk (k + 1 + more) first cv (unpack (64 * (k + 1)) a ++ rest) =
      chunkChain compress root chunk more false (numSteps compress chunk (k + 1) first cv a) rest
  | 0, first, cv, a => by
    rw [Nat.zero_add, Nat.add_comm 1 more, chunkChain, List.take_left' (length_unpack _ _),
      List.drop_left' (length_unpack _ _), chunkInput_eq, paddedBlock_unpack, length_unpack,
      blockOfNat_mod]
    rfl
  | k + 1, first, cv, a => by
    have split : unpack (64 * (k + 1 + 1)) a = unpack 64 a ++ unpack (64 * (k + 1)) (a / 256 ^ 64) := by
      rw [show 64 * (k + 1 + 1) = 64 + 64 * (k + 1) by omega, unpack_add]
    rw [show k + 1 + 1 + more = (k + 1 + more) + 1 by omega, chunkChain, split, List.append_assoc,
      List.take_left' (length_unpack _ _), List.drop_left' (length_unpack _ _), chunkInput_eq,
      paddedBlock_unpack, length_unpack, blockOfNat_mod,
      chunkChain_steps root chunk more rest k false _ (a / 256 ^ 64)]
    simp only [numSteps, shiftRight_512]

theorem pageOutput_eq (root : Bool) (chunk : Nat) (page : Blake3Page) :
    pageOutput compress root chunk page = chunkOutput compress root ⟨chunk, page.toListLE⟩ := by
  rw [chunkOutput]
  simp only [Blake3Page.length_toListLE]
  rw [Blake3Page.toListLE_eq, Sector.toListLE, Sector.toListLE,
    show (1024 - 1) / 64 = 7 + 1 + 7 from rfl, show 512 = 64 * (7 + 1) from rfl,
    chunkChain_steps compress root chunk 7 _ 7, chunkChain_unpack compress root chunk 7 false _ _ _
      (by decide)]
  rfl

/-! ## Partial pages and page chunks -/

theorem take_toListLE {len : Nat} (le : len ≤ 1024) (page : Blake3Page) :
    page.toListLE.take len = unpack len page.toNat := by
  rw [Blake3Page.toListLE_eq_unpack, take_unpack le]

theorem prefixOutput_eq (root : Bool) (chunk : Nat) {len : Nat} (le : len ≤ 1024) (page : Blake3Page) :
    numChunkOutput compress root chunk len page.toNat =
      chunkOutput compress root ⟨chunk, page.toListLE.take len⟩ := by
  rw [take_toListLE le, chunkOutput_unpack]

theorem output_eq (root : Bool) (c : PageChunk) :
    c.output compress root = chunkOutput compress root c.toChunk := by
  unfold PageChunk.output PageChunk.toChunk PageChunk.bytes
  split
  · rw [pageOutput_eq, List.take_of_length_le (by rwa [Blake3Page.length_toListLE])]
  · exact prefixOutput_eq compress root c.index (by omega) c.page

theorem cv_eq (c : PageChunk) : c.cv compress = chunkCV compress c.toChunk := by
  rw [PageChunk.cv, output_eq]; rfl

/-! ## Trees -/

theorem foldRoot_map {α β γ δ : Type} (g : α → β) (leafRoot : β → δ) (nodeRoot : γ → γ → δ)
    (leaf : β → γ) (node : γ → γ → γ) (tree : BinTree α) :
    (tree.map g).foldRoot leafRoot nodeRoot leaf node = tree.foldRoot (leafRoot ∘ g) nodeRoot (leaf ∘ g) node := by
  cases tree <;> simp [BinTree.map, BinTree.foldRoot, BinTree.fold_map]

theorem pageTreeRoot_eq (tree : BinTree PageChunk) :
    pageTreeRoot compress tree = rootOutput compress (tree.map PageChunk.toChunk) := by
  have leafRoot : PageChunk.output compress true = chunkOutput compress true ∘ PageChunk.toChunk :=
    funext (output_eq compress true)
  have leaf : PageChunk.cv compress = chunkCV compress ∘ PageChunk.toChunk := funext (cv_eq compress)
  rw [pageTreeRoot, rootOutput, foldRoot_map, leafRoot, leaf]

theorem pageTreeCV_eq (tree : BinTree PageChunk) :
    pageTreeCV compress tree = (tree.map PageChunk.toChunk).fold (chunkCV compress) (parentCV compress) := by
  have leaf : PageChunk.cv compress = chunkCV compress ∘ PageChunk.toChunk := funext (cv_eq compress)
  rw [pageTreeCV, BinTree.fold_map, leaf]

end Compress

/-! ## Lists of pages -/

theorem length_flatMap_toListLE : ∀ pages : List Blake3Page,
    (pages.flatMap Blake3Page.toListLE).length = 1024 * pages.length
  | [] => rfl
  | page :: pages => by
    rw [List.flatMap_cons, List.length_append, Blake3Page.length_toListLE, length_flatMap_toListLE pages,
      List.length_cons]
    omega

theorem drop_flatMap_toListLE : ∀ (pages : List Blake3Page) (i : Nat),
    (pages.flatMap Blake3Page.toListLE).drop (1024 * i) = (pages.drop i).flatMap Blake3Page.toListLE
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | page :: pages, i + 1 => by
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop,
      List.drop_left' (Blake3Page.length_toListLE page), drop_flatMap_toListLE pages i]
    rfl

theorem length_bytes {x : PagedInput} (valid : x.Valid) : x.bytes.length = x.size := by
  rw [PagedInput.bytes, List.length_take, length_flatMap_toListLE, valid]
  omega

theorem chunk_bytes {x : PagedInput} (valid : x.Valid) (i : Nat) :
    (x.chunkAt i).bytes = (x.bytes.drop (1024 * i)).take 1024 := by
  rw [PagedInput.bytes, List.drop_take, List.take_take, drop_flatMap_toListLE, PagedInput.chunkAt,
    PageChunk.bytes]
  dsimp only
  by_cases lt : i < x.pages.length
  · rw [List.drop_eq_getElem_cons lt, List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some,
      List.take_append_of_le_length (by rw [Blake3Page.length_toListLE]; omega), Nat.min_comm]
  · have none : 1024 * x.pages.length ≤ 1024 * i := Nat.mul_le_mul_left _ (by omega)
    unfold PagedInput.Valid at valid
    rw [List.drop_eq_nil_of_le (by omega)]
    have : x.size - 1024 * i = 0 := by omega
    simp [this]

theorem tree_map_toChunk {x : PagedInput} (valid : x.Valid) :
    x.tree.map PageChunk.toChunk = chunkTree 1024 x.first x.bytes := by
  rw [PagedInput.tree, BinTree.map_balanced, chunkTree, length_bytes valid]
  apply BinTree.balanced_congr _ (Nat.succ_pos _)
  intro i _
  simp only [Function.comp, Nat.zero_add, PageChunk.toChunk, chunkAt, chunk_bytes valid]
  rfl

/-! ## Explicit short tails -/

theorem tail_bytes {tail : Bytes} (short : tail.length ≤ 1024) :
    (PagedInput.tailPage tail).toListLE.take tail.length = tail := by
  have mod : KBytes.leVal tail % 2 ^ 8192 = KBytes.leVal tail % 256 ^ 1024 := rfl
  rw [take_toListLE short, PagedInput.tailPage, Blake3Page.toNat_ofNatWrap, mod, unpack_mod short,
    unpack_leVal]

theorem bytes_ofPagesTail (first : Nat) (pages : List Blake3Page) {tail : Bytes} (short : tail.length ≤ 1024) :
    (PagedInput.ofPagesTail first pages tail).bytes = pages.flatMap Blake3Page.toListLE ++ tail := by
  unfold PagedInput.ofPagesTail PagedInput.bytes
  dsimp only
  split
  · rename_i empty
    subst empty
    rw [List.length_nil, Nat.add_zero, List.append_nil, List.take_of_length_le (by rw [length_flatMap_toListLE])]
  · rw [List.flatMap_append, List.take_append, length_flatMap_toListLE,
      List.take_of_length_le (by rw [length_flatMap_toListLE]; omega), Nat.add_sub_cancel_left,
      List.flatMap_singleton, tail_bytes short]

theorem valid_ofPagesTail (first : Nat) (pages : List Blake3Page) {tail : Bytes} (short : tail.length ≤ 1024) :
    (PagedInput.ofPagesTail first pages tail).Valid := by
  unfold PagedInput.ofPagesTail PagedInput.Valid
  dsimp only
  split
  · rename_i empty
    subst empty
    simp only [List.length_nil, Nat.add_zero]
    omega
  · rename_i nonempty
    have : 0 < tail.length := List.length_pos_iff.mpr nonempty
    simp only [List.length_append, List.length_singleton]
    omega

theorem leVal_lt (bs : Bytes) : leVal bs < 256 ^ bs.length := by
  have h := leVal_unpack bs.length (leVal bs)
  rw [unpack_leVal] at h
  rw [h]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem unpack_zero : ∀ k : Nat, unpack k 0 = List.replicate k 0
  | 0 => rfl
  | k + 1 => by rw [unpack, unpack_zero k]; rfl

/-- The tail page read as a whole page: the tail, then zero bytes. -/
theorem toListLE_tailPage {tail : Bytes} (short : tail.length ≤ 1024) :
    (PagedInput.tailPage tail).toListLE = tail ++ List.replicate (1024 - tail.length) 0 := by
  have mod : KBytes.leVal tail % 2 ^ 8192 = KBytes.leVal tail % 256 ^ 1024 := rfl
  obtain ⟨r, eq⟩ := Nat.exists_eq_add_of_le short
  rw [Blake3Page.toListLE_eq_unpack, PagedInput.tailPage, Blake3Page.toNat_ofNatWrap, mod,
    unpack_mod (Nat.le_refl _), eq, unpack_add, unpack_leVal,
    Nat.div_eq_of_lt (leVal_lt tail),
    unpack_zero, Nat.add_sub_cancel_left]

end Silmaril.Proofs.Crypto.Blake3.Page
