# Silmaril Conventions

Practical engineering and formalization conventions for **how to do standard things in Silmaril**:
which representation or interface to pick by default, when a justified alternative is better, which
canonical relationships and laws connect them on `main`, and where explicit gaps remain.

## What belongs here (and what does not)

Silmaril keeps three kinds of documentation separate so each stays small and auditable:

| Kind | Question answered | Where it lives |
| --- | --- | --- |
| **Conventions** (this folder) | *How should I represent or specify X in new work, what is the default, when do I pick an alternative, and what laws or traps govern the boundary?* | `docs/conventions/` |
| **API reference & project guides** | *What definitions, theorems, build targets, and assumptions does topic Y ship?* | `Silmaril/<Region>/<Topic>/{Defs,Thms}.lean`, [`docs/projects/`](../projects/README.md), [`docs/design.md`](../design.md) |
| **Standards & feature coverage** | *Which clauses of RFC/ISO/IEEE/ISA standard Z are formalized, decided, or staged?* | [`docs/formats/languages.md`](../formats/languages.md), [`docs/projects/formats/format-languages.md`](../projects/formats/format-languages.md), topic coverage matrices |

Conventions never invent hypothetical equivalences, never bless an unmerged or unsupported API as a
default, and never duplicate full symbol tables that already live in `Defs.lean` / `Thms.lean`
headers.

## Convention guides

| Topic | Decisions covered | Entry point |
| --- | --- | --- |
| **Bytes & text boundaries** | Raw `List UInt8`, `ByteArray` / `Formats.Bytes`, kernel `KBytes` (`KLBytes` / `KWBytes`), `BytesLike` views, spans/bounds/writes, and byte vs. Unicode scalar offsets and UTF-8 boundaries | [Bytes, byte arrays, slices, and text boundaries](bytes.md) |
| **Parsers, grammars & tokenizers** | Recognizers & byte languages, relational syntax specs, token families & prefix consumers, `ByteParse` binary cursor parsers, staged full-input readers, dictionary scanners, and table-driven push parsers — with proved adapters, preconditions, and counterexamples | [Parsers, grammars, tokenizers, and canonical relationships](parsers.md) |
| **Numbers & floating point** | Source spelling/CST vs. exact value, bounded integer overflow/conversion policies, IEEE 754 `Std` vs. `F32`/`F64` vs. `Float.Profile` vs. `Scalar`, signed zero, NaN lattices, chaos variants, and binary/decimal round-trips | [Numbers, integers, and floating point](numbers-and-floats.md) |

Related repository-wide rules live in:

- [`AGENTS.md`](../../AGENTS.md) — strict `main` policy, header/proof layout, axiom rules, PR workflow.
- [`docs/design.md`](../design.md) — regions, views, proof obligations, citations and claims.

## Provenance and honesty rules

Every convention page must make the provenance of its claims explicit:

1. **Ground defaults and adapters in merged `main`.** Cite repository-relative paths to actual
   headers (`Defs.lean`, `Thms.lean`) and name the exact declarations and theorems that establish
   each law or counterexample.
2. **Distinguish kernel-checked theorems from executable checks and untested prose.** Following
   [`docs/design.md`](../design.md#citations-and-claims), a tested fixture or TestFloat differential
   check is not a general correctness theorem, and an illustrative snippet is marked as either
   derived from a compiled `Examples`/`Tests`/`Checks` module or checked via a named
   `lake build --wfail +Module` command.
3. **Never bless an unsupported API.** Missing adapters, unproved bridges, and desirable future
   interfaces go in the page's **Gaps and open proposals** section, clearly labeled as **Gap** or
   **Proposal**. When citing gaps, verify against current `main` (or explicitly name a baseline
   commit in prose if describing an older snapshot).
4. **Refuse to collapse genuinely different contracts.** When Silmaril deliberately maintains
   multiple styles (for example, declarative grammars vs. prefix binary cursors vs. full-input text
   readers, or `Std` IEEE 754 with flags/NaN lattices vs. value-only `F32`/`F64`), state the exact
   conditions under which they relate and name counterexamples where an equivalence fails.

## Adding a new convention page

To extend `docs/conventions/` with a new topic (for example, datetimes, spans and footprints,
error reporting, or institution bridges):

1. Create `docs/conventions/<topic>.md` using the six-section template below.
2. Ground every recommended import, symbol, law, and counterexample in merged `main`.
3. Add one row to the **Convention guides** table in this `README.md`.
4. Verify all relative links, cited declarations, and `lake build --wfail +Module` check commands
   before marking the PR ready.

### Repeatable entry format

Every page in `docs/conventions/` follows this compact structure:

```markdown
# <Topic Title>

## 1. Scope and status
- What decisions this convention governs and what stays in API docs / coverage matrices.
- Provenance summary: which guarantees are kernel-proved on `main` vs. executable checks.

## 2. Recommended default
- The single default choice for new work, exact header imports, and why.

## 3. Decision matrix (alternatives and when to choose which)
| Need / workload | Choice | Header import | Key guarantee / trade-off |
| --- | --- | --- | --- |

## 4. Canonical relationships, invariants, and laws
- Proved adapters and equivalences (with exact preconditions).
- Explicit invariants, ownership/bounds rules, and proved counterexamples / non-inclusions.

## 5. Worked patterns and verification
- Short grounded usage patterns citing real `Examples` / `Tests` modules.
- Reproducible `lake build --wfail +Silmaril.…` check commands for the cited headers and examples.

## 6. Gaps and open proposals
- **Gap:** unsupported capability or unproved bridge on `main`.
- **Proposal:** candidate convention or interface not yet merged (never blessed as default).
```
