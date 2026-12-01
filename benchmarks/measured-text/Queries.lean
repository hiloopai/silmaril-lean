module

public import Silmaril.Prelude.KWBytes.Thms
public import Silmaril.Prelude.Tokens.Thms

/-! # Measured-text benchmark: representations and paired queries

Every representation below holds the same bytes, and every query returns a value of the same
type with the same meaning, so a benchmark case is `query rep = expected` with one expected
value for all representations. `bench.py` prepends this file (up to `END DEFINITIONS`) to each
generated case. The examples after that marker check, in the kernel, that all
representations agree on a small corpus with a split word, an empty line, CR and a trailing LF.

A *logical line* keeps its terminating LF (`Silmaril.ByteText.lines`), so a text with `n` LF
bytes has `n + 1` logical lines and the last one may be empty. `Counts` is
`(bytes, LF bytes, words)`, as `wc -c`, `wc -l` and `wc -w` in the C locale report them.
Queries take in-range arguments only; out-of-range behaviour is not compared.
-/

@[expose] public section

namespace MeasuredText

open Silmaril Silmaril.ChunkSeq.Balanced

abbrev Bytes := List UInt8

/-- Byte count, LF count, word count. -/
abbrev Counts := Nat × Nat × Nat

/-! ## A streaming counter shared by every representation that scans bytes -/

/-- Running counts. `inWord` says whether the last byte fed was a word byte. -/
structure Acc where
  bytes : Nat
  lfs : Nat
  words : Nat
  inWord : Bool

def Acc.init : Acc := ⟨0, 0, 0, false⟩

def Acc.step (a : Acc) (b : UInt8) : Acc where
  bytes := a.bytes + 1
  lfs := if b == 10 then a.lfs + 1 else a.lfs
  words := if ByteText.isSpace b || a.inWord then a.words else a.words + 1
  inWord := ByteText.isWordByte b

/-- Feed one piece. Pieces may split words anywhere; `inWord` carries across them. -/
def Acc.feed (a : Acc) (piece : Bytes) : Acc := piece.foldl Acc.step a

def Acc.counts (a : Acc) : Counts := (a.bytes, a.lfs, a.words)

/-! ## Byte-list helpers -/

/-- Insert `ins` before position `col`. -/
def insertAt (col : Nat) (ins bs : Bytes) : Bytes := bs.take col ++ ins ++ bs.drop col

/-- Apply `f` to element `k`. -/
def modifyAt {α : Type} (f : α → α) : Nat → List α → List α
  | _, [] => []
  | 0, x :: xs => f x :: xs
  | k + 1, x :: xs => x :: modifyAt f k xs

/-- The bytes after the first `k` LFs, if there are that many. -/
def dropLines : Nat → Bytes → Option Bytes
  | 0, bs => some bs
  | _ + 1, [] => none
  | k + 1, b :: bs => dropLines (if b == 10 then k else k + 1) bs

/-- The bytes up to and including the first LF. -/
def takeLine : Bytes → Bytes
  | [] => []
  | b :: bs => if b == 10 then [b] else b :: takeLine bs

/-- Logical line `k` of flat bytes, keeping its LF. -/
def flatLine? (bs : Bytes) (k : Nat) : Option Bytes := (dropLines k bs).map takeLine

/-- The offset of logical line `k` of flat bytes. -/
def flatLineStart? (bs : Bytes) (k : Nat) : Option Nat :=
  (dropLines k bs).map (fun rest => bs.length - rest.length)

/-- Fixed-width chunks, `fuel` at most; the last chunk may be short. Chunks split words. -/
def chunkAux (width : Nat) : Nat → Bytes → List Bytes
  | 0, _ => []
  | fuel + 1, bs => if bs.isEmpty then [] else bs.take width :: chunkAux width fuel (bs.drop width)

/-- The chunk width of the line/chunk representation. -/
def chunkWidth : Nat := 8

def chunk (bs : Bytes) : List Bytes := chunkAux chunkWidth bs.length bs

/-- Join two lists of logical lines: the last line of `xs` continues with the first of `ys`. -/
def joinWith {α : Type} (glue : α → α → α) (xs ys : List α) : List α :=
  match xs.getLast?, ys with
  | some l, y :: ys' => xs.dropLast ++ glue l y :: ys'
  | _, _ => xs ++ ys

/-- Replace token `k` through the stable `KTokens` API (slice and append; no in-place update). -/
def KTokens.setAt {α : Type} (t : KTokens α) (k : Nat) (x : α) : KTokens α :=
  t.slice 0 k ++ KTokens.ofList [x] ++ t.slice (k + 1) t.size

/-- Join two token sequences of logical lines, as `joinWith`. -/
def KTokens.joinWith {α : Type} (glue : α → α → α) (xs ys : KTokens α) : KTokens α :=
  match xs.get? (xs.size - 1), ys.get? 0 with
  | some l, some y => xs.slice 0 (xs.size - 1) ++ KTokens.ofList [glue l y] ++ ys.slice 1 ys.size
  | _, _ => xs ++ ys

/-- Bytes as a single leaf, for edit payloads. -/
def leafOf (bs : Bytes) : KBytes := .leaf bs.length (KBytes.leVal bs)

/-! ## Representations

`ofBytes` builds from the shared well-formed `KBytes` source; prebuilt cases skip it. -/

structure Rep (σ : Type) where
  ofBytes : (src : KBytes) → src.wf = true → σ
  counts : σ → Counts
  line? : σ → Nat → Option Bytes
  /-- Insert bytes (no LF) before column `col` of logical line `k`. -/
  edit : σ → Nat → Nat → Bytes → σ
  /-- Concatenate in byte order. -/
  join : σ → σ → σ

/-- Flat `List UInt8`. -/
def flat : Rep Bytes where
  ofBytes src _ := src.toList
  counts bs := (Acc.init.feed bs).counts
  line? := flatLine?
  edit bs k col ins := match flatLineStart? bs k with
    | some off => insertAt (off + col) ins bs
    | none => bs
  join := (· ++ ·)

/-- Lossless logical lines, `List (List UInt8)`; each line keeps its LF. -/
def lines : Rep (List Bytes) where
  ofBytes src _ := ByteText.lines src.toList
  counts ls := (ls.foldl Acc.feed Acc.init).counts
  line? ls k := ls[k]?
  edit ls k col ins := modifyAt (insertAt col ins) k ls
  join := joinWith (· ++ ·)

/-- Logical lines of fixed-width chunks, `List (List (List UInt8))`; chunks split words. -/
def chunks : Rep (List (List Bytes)) where
  ofBytes src _ := (ByteText.lines src.toList).map chunk
  counts ls := (ls.foldl (fun a cs => cs.foldl Acc.feed a) Acc.init).counts
  line? ls k := ls[k]?.map List.flatten
  edit ls k col ins := modifyAt (fun cs => chunk (insertAt col ins cs.flatten)) k ls
  join := joinWith (· ++ ·)

/-- A balanced `KTokens` tree of logical lines, `KTokens (List UInt8)`. -/
def ktokLines : Rep (KTokens Bytes) where
  ofBytes src _ := KTokens.ofList (ByteText.lines src.toList)
  counts t := (t.toList.foldl Acc.feed Acc.init).counts
  line? t k := t.get? k
  edit t k col ins := match t.get? k with
    | some l => KTokens.setAt t k (insertAt col ins l)
    | none => t
  join := KTokens.joinWith (· ++ ·)

/-- A list of `KTokens` lines, `List (KTokens UInt8)`. -/
def listKtok : Rep (List (KTokens UInt8)) where
  ofBytes src _ := (ByteText.lines src.toList).map KTokens.ofList
  counts ls := (ls.foldl (fun a l => a.feed l.toList) Acc.init).counts
  line? ls k := ls[k]?.map KTokens.toList
  edit ls k col ins := modifyAt (fun l => KTokens.ofList (insertAt col ins l.toList)) k ls
  join := joinWith (· ++ ·)

/-- A balanced tree of balanced trees, `KTokens (KTokens UInt8)`. -/
def ktokKtok : Rep (KTokens (KTokens UInt8)) where
  ofBytes src _ := KTokens.ofList ((ByteText.lines src.toList).map KTokens.ofList)
  counts t := (t.toList.foldl (fun a l => a.feed l.toList) Acc.init).counts
  line? t k := (t.get? k).map KTokens.toList
  edit t k col ins := match t.get? k with
    | some l => KTokens.setAt t k (KTokens.ofList (insertAt col ins l.toList))
    | none => t
  join := KTokens.joinWith (· ++ ·)

/-- Logical line `k` of measured text, as a slice between two line starts. -/
def klLine? (t : KLBytes) (k : Nat) : Option Bytes :=
  match t.lineStart? k with
  | none => none
  | some s =>
    let e := (t.lineStart? (k + 1)).getD t.byteCount
    if h : s + (e - s) ≤ t.byteCount then some (t.slice s (e - s) h).toBytes.toList else none

/-- `KLBytes`: cached byte and LF counts; words are scanned. -/
def klbytes : Rep KLBytes where
  ofBytes := KLBytes.ofBytes
  counts t := (t.byteCount, t.lfCount, ByteText.wordCount t.toBytes.toList)
  line? := klLine?
  edit t k col ins := match t.lineStart? k with
    | some off =>
      if h : off + col + 0 ≤ t.byteCount then
        t.replace (off + col) 0 h (.ofBytes (leafOf ins) rfl)
      else t
    | none => t
  join := (· ++ ·)

/-- `KWBytes`: cached byte, LF and word counts. -/
def kwbytes : Rep KWBytes where
  ofBytes := KWBytes.ofBytes
  counts t := (t.byteCount, t.lfCount, t.wordCount)
  line? t k := klLine? t.toText k
  edit t k col ins := match t.lineStart? k with
    | some off =>
      if h : off + col + 0 ≤ t.byteCount then
        t.replace (off + col) 0 h (.ofBytes (leafOf ins) rfl)
      else t
    | none => t
  join := (· ++ ·)

/-! ## Paired queries -/

/-- Edit, then report the new counts and the edited line. -/
def Rep.editQuery {σ : Type} (R : Rep σ) (s : σ) (k col : Nat) (ins : Bytes) :
    Counts × Option Bytes :=
  let s' := R.edit s k col ins
  (R.counts s', R.line? s' k)

/-- Join two halves split inside a word, then report the counts and the line holding the join. -/
def Rep.joinQuery {σ : Type} (R : Rep σ) (a b : σ) (k : Nat) : Counts × Option Bytes :=
  let s := R.join a b
  (R.counts s, R.line? s k)

-- END DEFINITIONS

/-! ## Kernel agreement on a small corpus

`sample` has a CR, an empty line, a trailing LF and a high byte. `left ++ right = sample`, split
inside the word `beta`. -/

private def sampleBytes : Bytes :=
  "{\"a\": 1, \"m\": \"alpha beta\"}\r\n\n{\"b\": [2, 3]} éx\n".toUTF8.toList

private def sample : KBytes := leafOf sampleBytes
private def left : KBytes := leafOf (sampleBytes.take 19)
private def right : KBytes := leafOf (sampleBytes.drop 19)

example : sampleBytes.take 19 = "{\"a\": 1, \"m\": \"alph".toUTF8.toList := by decide +kernel

-- Every nested representation is lossless.
example : (ByteText.lines sampleBytes).flatten = sampleBytes ∧
    ((ByteText.lines sampleBytes).map chunk).flatten.flatten = sampleBytes := by decide +kernel

private def expectCounts : Counts := (48, 3, 9)
private def expectLine2 : Option Bytes := some "{\"b\": [2, 3]} éx\n".toUTF8.toList
private def expectEdit : Counts × Option Bytes :=
  ((51, 3, 11), some "{\"b\": [2, 3]} é Q x\n".toUTF8.toList)
private def expectJoin : Counts × Option Bytes :=
  (expectCounts, some "{\"a\": 1, \"m\": \"alpha beta\"}\r\n".toUTF8.toList)

-- `wc` agrees with `expectCounts` on these bytes; `wc -l` reports the 3 LFs, not 4 lines.
example : (Acc.init.feed sampleBytes).counts = expectCounts ∧
    ByteText.wordCount sampleBytes = 9 ∧ (ByteText.lines sampleBytes).length = 4 := by
  decide +kernel

/-- One representation answers every query on the sample as expected. -/
private def agrees {σ : Type} (R : Rep σ) : Bool :=
  let s := R.ofBytes sample rfl
  R.counts s == expectCounts && R.line? s 2 == expectLine2 && R.line? s 3 == some [] &&
    R.editQuery s 2 16 " Q ".toUTF8.toList == expectEdit &&
    R.joinQuery (R.ofBytes left rfl) (R.ofBytes right rfl) 0 == expectJoin

example : agrees flat := by decide +kernel
example : agrees lines := by decide +kernel
example : agrees chunks := by decide +kernel
example : agrees ktokLines := by decide +kernel
example : agrees listKtok := by decide +kernel
example : agrees ktokKtok := by decide +kernel
example : agrees klbytes := by decide +kernel
example : agrees kwbytes := by decide +kernel

end MeasuredText
