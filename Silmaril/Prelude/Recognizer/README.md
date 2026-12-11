# Partial recognizer profiles

Choose an input domain `D` and an envelope `E` of allowed input/output pairs.
Prove `FunctionalOn D E` to obtain uniqueness in every `Profile E` on that
same domain. Use `project` for canonical outputs, including quotient classes.
The unprojected witnesses may be nonunique.

`Profile E` uses Mathlib's complete lattice on the interval `Set.Iic E`.
Order is pointwise inclusion. Indexed joins are existential unions, and meets
require the envelope and every indexed predicate. This includes the empty
family. Two arbitrary functional relations can disagree on a common input.
Without a functional common upper bound, there is no functional join.

* `SoundOn D R p` includes the restricted executable graph in the spec.
  `CompleteOn D R p` gives the reverse inclusion on the domain. Together
  they also characterize rejection there. A guard can implement restriction.
* `Profile.cast` widens the envelope given inclusion. It preserves the pairs
  and their order. The wider envelope needs its own functionality proof.
* `pull` changes the input by precomposition. Equality after the input map
  suffices for transport. An implementation that also reads hidden metadata
  needs a separate proof that it respects that equality.
* `Profile.project` changes the output and the envelope together. Projection
  preserves arbitrary joins. To reflect membership back to a particular
  witness, use injectivity or show the witness belongs to the same functional
  envelope at that input on the stated domain.

The byte-list `Recognizer.Functional` and `ofParse` remain available.
[Application checks](../../Formats/Sqlite/File/PageRead/RecognizerChecks.lean)
cover the [SQLite header](https://www.sqlite.org/fileformat.html#the_database_header)
and equivalent page sources. These are pure observations. They establish no
semantic admission or host guarantees.

```sh
lake build --wfail +Silmaril.Prelude.Recognizer.Checks +Silmaril.Formats.Sqlite.File.PageRead.RecognizerChecks
```
