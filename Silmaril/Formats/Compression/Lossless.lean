module

public import Silmaril.Formats.Compression.Lossless.Core
public import Silmaril.Formats.Compression.Lossless.Rel.Thms
public import Silmaril.Formats.Compression.Lossless.Bundled.Thms
public import Silmaril.Formats.Compression.Lossless.Thms
public import Silmaril.Formats.Compression.Lossless.Morphism.Thms
public import Silmaril.Formats.Compression.Lossless.Order.Thms
public import Silmaril.Formats.Compression.Lossless.Category.Thms
public import Silmaril.Formats.Compression.Lossless.Lawful.Thms
public import Silmaril.Formats.Compression.Lossless.Reindex.Thms
public import Silmaril.Formats.Compression.Lossless.Carrier.Thms
public import Silmaril.Formats.Compression.Lossless.Parser.Thms
public import Silmaril.Formats.Compression.Lossless.Compose.Thms
public import Silmaril.Formats.Compression.Lossless.Total.Thms
public import Silmaril.Formats.Compression.Lossless.Per.Thms

/-! # Lossless compression: the generic relational foundation

This root only re-exports the format-independent layer in
`Silmaril.Formats.Compression.Lossless`:

- `Rel`: lossless relations `Rel α` from the fixed byte representation `Bytes`
  to a generic plaintext `α`; lawfulness (right uniqueness), compatibility,
  coverage (`Covers`, `EncodableWithin`, `EncodableUpTo`), and their behaviour
  under meets and joins;
- `Bundled`: the public type `Lossless α` of lawful codes (a relation with
  its lawfulness), with lawfulness-preserving operations and its order;
- `Defs`/`Thms`: byte codec extensions (`Extension := Rel Bytes`), finite
  codec tables from ids to extensions, their order, joins and meets;
- `Morphism`: table homomorphisms and renamings;
- `Order`: the extension, family and partial-registry lattices, and the
  bottom-fill adjunctions;
- `Category`: the named-family category and its exact (renaming) subcategory;
- `Reindex`: pushforward and pullback of relations along plaintext maps;
  pushforward keeps lawfulness, pullback only along injective maps;
- `Carrier`: the **raw** carrier-varying category `Coded` of `⟨α, R⟩` (relations may be ambiguous; lawful codes are `LawfulCoded`) with
  byte-preserving plaintext maps, its forgetful functor, and the fibre
  embedding of each fixed-carrier inclusion poset;
- `Parser`: lawful codes as a category (`LawfulCoded`, the full subcategory
  of lawful `Coded` objects), isomorphic on the nose to unambiguous
  relational whole-input byte parsers (`WholeParser`);
- `Compose`: sequential composition `L.andThen C` with a byte codec, the
  identity byte codec, and the monoid of byte endocodecs acting on codes;
- `Total`: `TotalLossless α` (every plaintext has a stored form), closed under
  composition, and the full subcategory `TotalCoded` of lawful codes;
- `Per`: the byte PER `SamePlain` induced by a code (the existing
  `EncRel.same`, as a `Formats.PER Bytes`), its transport along morphisms,
  and its identity with the same-result PER of whole-input parsers;
- `Lawful`: relational validity of encoder and decoder implementations
  (`Run ε I O`, generic in the plaintext), and table lawfulness.

It deliberately does not import concrete codecs or format-specific adapters.
The collection `Lossless.Codecs` (thin adapters to the existing DEFLATE, GZIP,
legacy LZ4, LZ4_RAW, Snappy and scoped one-frame Zstandard wire relations) sits
in the same area, below the Parquet/Feather/HTTP consumers, and is imported on
its own. Parquet, Feather and
HTTP tables live in their own format modules. The existing `Compression.Format`
and per-codec modules stay where they are.
-/
