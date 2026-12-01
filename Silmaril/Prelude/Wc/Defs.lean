module

public import Silmaril.Prelude.KWBytes.Defs

/-! # Checked `wc -l`, `wc -w` and `wc -c` over raw bytes

The byte, word and newline counts that POSIX `wc` reports for one input in the POSIX (C)
locale, as a pure function of the input bytes. This is a counting workload, not a command
line tool: there is no option parsing, file access, output formatting, totals line or error
handling.

* `spec` is the independent reference: a plain list function that does not use
  `Silmaril.ByteText` or the `KWBytes` caches.
* `ofText` reads the result from the cached measures of a `KWBytes`. The byte and newline
  counts are the `KLBytes` caches, and the word count is the `KWBytes` cache.
* `Thms` proves `ofText t = spec t.toBytes.toList` for every `t`, and how the counts of a
  concatenation follow from the counts of its parts.

## What is counted

* **Bytes, not characters (`-c`).** Input is an arbitrary byte list. NUL, DEL, bytes
  ≥ 0x80 and invalid UTF-8 are ordinary bytes. Multibyte decoding and `wc -m` are out of
  scope. In the POSIX locale every character is one byte, so `-m` would agree with `-c`.
* **Newlines, not lines (`-l`).** `newlines` is the number of LF (0x0A) bytes, which is
  what `wc -l` reports. A final line without a terminating LF adds nothing, so `"a"` has
  zero newlines and `"a\n\n"` has two. `KWBytes.lineCount = lfCount + 1` instead counts
  logical lines; `wc -l` is never `lineCount`. CR (0x0D) is not a line terminator: a CRLF
  file has one newline per CRLF, and a lone CR is just whitespace.
* **Words (`-w`).** A word is a maximal non-empty run of bytes that are not `blank`. The
  `blank` bytes are exactly the C-locale `isspace` set: HT, LF, VT, FF, CR (bytes 9–13) and
  SP (32). Every other byte, including NUL, other control bytes, 0x85 (NEL) and 0xA0 (NBSP),
  is a word byte.

## Divergences from implementations

This is a statement about one locale and three counts, not a model of POSIX `wc` as a whole.

* **GNU coreutils** (observed with 9.7 on glibc 2.41): with `LC_ALL=C`, `wc -w` also treats
  the byte 0xA0 as a word separator, a GNU extension for non-breaking spaces that it turns
  off when `POSIXLY_CORRECT` is set. This module follows `POSIXLY_CORRECT=1 LC_ALL=C wc`.
  In other locales GNU `wc` decodes multibyte characters and uses `iswspace`, which is not
  modelled.
* **Other implementations** (BSD, BusyBox, older GNU releases) were not compared, and no
  agreement with them is claimed.
-/

@[expose] public section

namespace Silmaril.Wc

/-- The three counts, in `wc`'s output order: newlines, words, bytes. -/
structure Counts where
  /-- LF bytes (`wc -l`). -/
  newlines : Nat
  /-- Maximal runs of non-`blank` bytes (`wc -w`). -/
  words : Nat
  /-- Bytes (`wc -c`). -/
  bytes : Nat
  deriving DecidableEq, Repr

/-! ## Reference specification -/

/-- C/POSIX-locale `isspace`, listed byte by byte: HT, LF, VT, FF, CR and SP. -/
def blank (b : UInt8) : Bool := [9, 10, 11, 12, 13, 32].contains b

/-- A word starts at `b` when `b` is not blank and the previous byte, if any, is blank. -/
def wordStart (prev : Option UInt8) (b : UInt8) : Bool := !blank b && prev.all blank

/-- Each byte paired with the byte before it (`none` for the first byte). -/
def withPrev (bs : List UInt8) : List (Option UInt8 × UInt8) := (none :: bs.map some).zip bs

/-- The reference counts: LF bytes, word starts and bytes. -/
def spec (bs : List UInt8) : Counts where
  newlines := bs.count 0x0A
  words := (withPrev bs).countP fun p => wordStart p.1 p.2
  bytes := bs.length

/-! ## Result from cached measures -/

/-- The counts of measured text, read from its caches without scanning bytes. -/
def ofText (t : KWBytes) : Counts := ⟨t.lfCount, t.wordCount, t.byteCount⟩

/-! ## Combining counts -/

/-- The counts of a concatenation from the counts of its parts. `glue` says whether the left
part ends and the right part starts with a word byte, in which case those two words are one. -/
def join (a b : Counts) (glue : Bool) : Counts where
  newlines := a.newlines + b.newlines
  words := a.words + b.words - (if glue then 1 else 0)
  bytes := a.bytes + b.bytes

/-! ## Reported fields -/

/-- Which of `-l`, `-w` and `-c` were given. -/
structure Select where
  /-- `-l` -/
  newlines : Bool := false
  /-- `-w` -/
  words : Bool := false
  /-- `-c` -/
  bytes : Bool := false
  deriving DecidableEq, Repr

/-- The numbers `wc` prints for one input: the selected counts in the fixed order newlines,
words, bytes, whatever the option order. With no option, all three. -/
def Counts.report (c : Counts) (s : Select) : List Nat :=
  if !s.newlines && !s.words && !s.bytes then [c.newlines, c.words, c.bytes]
  else (if s.newlines then [c.newlines] else []) ++ (if s.words then [c.words] else []) ++
    (if s.bytes then [c.bytes] else [])

end Silmaril.Wc
