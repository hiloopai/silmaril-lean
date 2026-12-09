module

public import Silmaril.Formats.Compression.Lossless.Core.Thms

/-! # `Compression.Lossless` minimal core

The Mathlib-free public core: the bundled type `Lossless α` over a generic
plaintext with the fixed `Bytes` stored representation, the unbundled
relations `Rel α` (`Lawful`, `Compatible`, `Covers`, `andThen`, `Total`,
`push`), building blocks (`identity`, `andThen`, `push`), and relational
implementation validity (`Run`, `Impl`, `DecodeSound`, `EncodeSound`, …). The
full root `Silmaril.Formats.Compression.Lossless` adds the lattice, order,
category, PER and parser layers. -/
