module

public import Init

@[expose] public section

/-! # The iteration order of the reference's string hash tables

The reference compiler emits two lists by folding an OCaml `Hashtbl` keyed by names
(`src/lib-conversion/to_wasm.ml`, `module_`): the declarative element segment
(`elem_declare`, over `func_refs_in_func`) and the synthesized types (`extra_types`).
Their order in the output is the table's traversal order, so the lowering reproduces it.

The model follows OCaml 5.4's `stdlib/hashtbl.ml` and `runtime/hash.c`:
* `Hashtbl.create 16` starts with 16 buckets, and the hash is not randomized (seed 0);
* a key's bucket is `caml_hash(10, 100, 0, key) land (buckets - 1)`, where a string is
  hashed by `caml_hash_mix_string` (MurmurHash3 mixing of little-endian 32-bit blocks,
  then the length) and `FINAL_MIX`, truncated to 30 bits;
* `add` and `replace` of a new key put it at the head of its bucket, and the table
  doubles when it holds more than twice as many keys as buckets; resizing keeps each
  bucket's relative order;
* `fold f h init` visits buckets `0, 1, …` and each bucket from head to tail, so
  `fold (fun k _ acc -> k :: acc)` lists the last visited key first.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.HashOrder

def rotl32 (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- `MIX(h, d)`. -/
def mix (h d : UInt32) : UInt32 :=
  let d := d * 0xcc9e2d51
  let d := rotl32 d 15
  let d := d * 0x1b873593
  let h := h ^^^ d
  let h := rotl32 h 13
  h * 5 + 0xe6546b64

/-- `FINAL_MIX(h)`. -/
def finalMix (h : UInt32) : UInt32 :=
  let h := h ^^^ (h >>> 16)
  let h := h * 0x85ebca6b
  let h := h ^^^ (h >>> 13)
  let h := h * 0xc2b2ae35
  h ^^^ (h >>> 16)

/-- `caml_hash_mix_string`. -/
def mixString (h : UInt32) (s : ByteArray) : UInt32 := Id.run do
  let len := s.size
  let mut h := h
  let mut i := 0
  while i + 4 ≤ len do
    let w := s[i]!.toUInt32 ||| (s[i+1]!.toUInt32 <<< 8) ||| (s[i+2]!.toUInt32 <<< 16) |||
      (s[i+3]!.toUInt32 <<< 24)
    h := mix h w
    i := i + 4
  let rest := len % 4
  if rest > 0 then
    let mut w : UInt32 := 0
    if rest == 3 then w := s[i+2]!.toUInt32 <<< 16
    if rest ≥ 2 then w := w ||| (s[i+1]!.toUInt32 <<< 8)
    w := w ||| s[i]!.toUInt32
    h := mix h w
  return h ^^^ len.toUInt32

/-- `Hashtbl.hash` of a string. -/
def hash (s : String) : Nat :=
  ((finalMix (mixString 0 s.toUTF8)) &&& 0x3FFFFFFF).toNat

/-- The buckets after inserting distinct keys in order, each bucket head first. -/
def buckets (keys : List String) : Array (List String) := Id.run do
  let mut b : Array (List String) := Array.replicate 16 []
  let mut size := 0
  for k in keys do
    let i := hash k % b.size
    b := b.set! i (k :: b[i]!)
    size := size + 1
    if size > 2 * b.size then
      -- `resize`: rehash every bucket in order, appending to the new buckets' tails.
      let n := 2 * b.size
      let mut nb : Array (List String) := Array.replicate n []
      for bucket in b do
        for k' in bucket do
          let j := hash k' % n
          nb := nb.set! j (nb[j]! ++ [k'])
      b := nb
  return b

/-- `Hashtbl.fold (fun k _ acc -> k :: acc) h []` for the table built by adding `keys`
(duplicates ignored, as `replace` of a present key and the reference's `mem` guard do). -/
def foldOrder (keys : List String) : List String :=
  (buckets keys.eraseDups).foldl (fun acc bucket => bucket.foldl (fun acc k => k :: acc) acc) []

end Silmaril.Wasm.Wax.Full.Lower.HashOrder
