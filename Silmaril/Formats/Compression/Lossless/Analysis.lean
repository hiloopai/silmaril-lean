module

public import Silmaril.Formats.Compression.Lossless.Analysis.Ratio.Thms
public import Silmaril.Formats.Compression.Lossless.Analysis.Count.Thms
public import Silmaril.Formats.Compression.Lossless.Analysis.Law.Thms
public import Silmaril.Formats.Compression.Lossless.Analysis.Text.Thms
public import Silmaril.Formats.Compression.Lossless.Analysis.Length.Thms
public import Silmaril.Formats.Compression.Lossless.Analysis.Compare.Thms
public import Silmaril.Formats.Compression.Lossless.Analysis.Aggregate.Thms

/-! # Analysis of lossless codes

Separate from the foundational root, and Mathlib-free:

- `Ratio`: per-encoding ratios `stored.length / measure x` as `Option Rat`
  (`none` exactly at measure zero), the `Size` default measure, and
  cross-multiplied bounds that keep "every encoding" (`AllWithin`) apart from
  "some encoding" (`SomeWithin`);
- `Count`: finite counting. Lawfulness makes encodings of distinct plaintexts
  distinct, so length-bounded coverage of `N` plaintexts needs
  `N ≤ Σ_{k ≤ m} 256 ^ k`, and no lawful code shortens every length-`n` string;
- `Law`: the finite discrete ratio distribution of a deterministic encoder
  under a weighted plaintext law, with failure and zero measure as separate
  outcomes;
- `Text`: UTF-8 bytes (the default `Size String`), UTF-16 code units and
  UTF-16 bytes without a byte order mark, with their laws;
- `Length`: the stored lengths a code induces and the minimum stored length
  (`none` when there is no stored form), through composites by intermediate
  bytes;
- `Compare`: which of two codes compresses better, either realized (an
  explicit joint law over the two encodings of the same plaintext) or
  intrinsic (best lengths under a plaintext law), with an explicit policy for
  missing encodings;
- `Aggregate`: the aggregate ratio of expectations `Σ w·|enc x| / Σ w·size x`
  under a finite law and a deterministic partial encoder, with
  cross-multiplied bounds over a positive denominator, coverage on
  positive-weight entries only, pushforward/restriction naturality, and
  partial/total packages (not the mean of pointwise ratios). -/
