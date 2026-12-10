# Lem words

The public entry point is `Silmaril.Logic.Lem.Library.Word.Thms`. Run
`lake build --wfail +Silmaril.Logic.Lem.Library.Word.Tests` for the equations and
counterexamples. The equations below are Lean proofs about the specified
interpretations of the foreign operations. There is no import of proof objects
from an external prover.

## Carriers

[Machine_word](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem)
declares the unary **type** operators `mword` and `itself`. Its fixed sizes
are 312 nullary type names. No numeric parameter, implicit Size dictionary or
zero-bit machine word is introduced. `Profile.types` extends a base table with
these carriers and the scalar and [Num](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem)
carriers. `Profile.word_width` gives `BitVec n` for each successfully looked up
index name. `dimindex` gives finite cardinality on an inhabited finite type and
1 on infinite types. Isabelle's length class requires a positive length but
doesn't in general prescribe cardinality. A `Profile` chooses one length per
pointed carrier, with the correct lengths on admitted nominal indices. The
executable `fixed` profile specializes all parameters to one width. For HOL4
use it only at instances of that dimension.

## Numerical and bit equations

* `Arithmetic.correct` gives unbounded arithmetic followed by conversion
  modulo the word size. `signed_value`, `from_integer` and `Compare.correct`
  distinguish the two readings of the same bits.
* `quotient_agreement` equates the four sign branches of HOL4's
  `word_quot` with signed integer division toward zero followed by wrapping.
  No hypothesis excludes minimum divided by minus one. The pinned HOL4
  `DIV_0` and `MOD_0` determine the zero cases. `division_zero` gives zero
  for both quotients and the dividend for unsigned remainder.
* `LogicOp.bit`, `Shift.bit`, `concat_bit`, `ofBl_bit`, `ofBl_toBl` and
  `setBit_outside` describe bit numbering, sign fill and the MSB-first list.
  [Word](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem)
  uses a separate LSB-first sequence with an optional length and sign.
* HOL4 extraction uses both inclusive endpoints. Isabelle drops the high
  endpoint. `extract_same` needs ordered endpoints and result width
  `hi-lo+1`. `vector_extract` relates both to the existing
  [numeric vector primitive](lem-numeric.md) when the field is in bounds.
* `update_same` requires ordered, in-bounds endpoints and replacement width
  `hi-lo+1`. HOL4 `bit_field_insert` uses FCP indexing without the guard
  of `word_bit`. `HolIndex` parameterizes the coordinate selected out of
  range for each finite width. Isabelle splices whole bit lists. The tests
  exhibit both a disagreement and dependence on the HOL4 choice.

## Reference equations

* [HOL4 words](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/wordsScript.sml),
  [FCP](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/fcpScript.sml),
  [bitstrings](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/n-bit/bitstringScript.sml) and
  [natural arithmetic](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/num/theories/arithmeticScript.sml).
* [Isabelle2026](https://isabelle.in.tum.de/dist/Isabelle2026.tar.gz),
  `src/HOL/Library/{Type_Length,Word,Signed_Division}.thy` and
  [Lem.word_update](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/Lem.thy#L104).
* [AFP Word_Lib](https://www.isa-afp.org/entries/Word_Lib.html),
  `sdiv_word_def`, `bit_of_bl_iff` and `bit_set_bit_word_iff`. The SHA-256
  hashes of the inspected theory files are below.

| Theory | SHA-256 |
|---|---|
| Signed_Division_Word | `c47ced80038f2eac554b9cbc3b3c88b17772d8483ac76e1eed19637905a9cb21` |
| Reversed_Bit_Lists | `07e1d8f340c0412af59f46e571cc197fca33260ba83222d8f326025e6370863e` |
| Generic_set_bit | `4f2c52b3f1fa603dce23f5e2450e0daa8cd0e49f81553e8a40fc9ece115d199a` |
