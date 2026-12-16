# Neel Krishnaswami’s commutative state monad over heaps

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) wrote
*A commutative state monad over heaps*, `notes/heap-monad.md` in *ssa-v2*,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`. The constructions and
Lean proofs here extend that work. The original heap, finite permutations,
support and restriction quotient remain those of the pinned development.
The [heap slice](../../../Silmaril/SSA/HeapSlice/Defs.lean) supplies the
objects, footprint-preserving equivariant maps and separating tensor.

## Computations on separate footprints

Import [`Silmaril.SSA.HeapLocal.Thms`](../../../Silmaril/SSA/HeapLocal/Thms.lean).
Names below are relative to `Silmaril.SSA.HeapLocal`. Atoms form an infinite
type with decidable equality. Heaps store numbers or names. Freshness for
a heap concerns its whole support, including names stored in cells.

| Source | API and meaning |
| --- | --- |
| §§3, 4.1 | `Out.bind_ok` computes strict substitution using **any** representative fresh for **any** finite support of the continuation. `Out.bind_smul`, `Out.bind_hide` and `Out.bind_assoc` justify changing representatives and nesting substitutions. |
| §4.1 | `domain_eq` and `success_iff` show that the public part of the output domain is independent of the representative and must lie in the input domain. `local_support` computes support of the heap and its restricted result together. |
| §4.2 | `T false X` is the total local family. `unit_extend`, `extend_unit` and `extend_comp` give the Kleisli laws. `triple` uses the library’s [Kleisli triple](../../../Silmaril/Semantics/Calco2019/KleisliTriple.lean) to construct `monad`. |
| §4.3 | `strength_natural`, `strength_unitor`, `strength_assoc`, `strength_unit` and `strength_extend` prove naturality and (S1)–(S4). `strongMonad` packages them in Krishnaswami’s `SSA.StrongMonad`. |
| §4.4 | `parallel_ok` gives both evaluation orders on mutually fresh representatives. `apart_runs` supplies such representatives outside any additional finite set. `commutative` and `symmetric` are equalities of morphisms. |
| §4.5 | `T true X` admits one `bottom X h` in each fibre. All the preceding laws hold in this mode too. `parallel_fail` proves strictness of both orders in both inputs. This completes the partial case left open in the note. |

The low-level `Out.bind` returns failure outside the finitely supported
fragment. Its evaluation and associativity theorems require support.
All local morphisms are equivariant, so their continuations meet this
requirement. The helper `attach` fails on overlaps. `fresh_sep` proves
the successful representatives used by strength never overlap.

## Global state and frames

[Global](../../../Silmaril/SSA/HeapLocal/Global/Defs.lean) implements §5.1
as finitely supported partial functions from heaps to restricted heap–value
pairs. A `StateK` continuation takes both a new heap and a returned value.
Support is joint in those two arguments. `StateK.ret_comp`, `comp_ret`,
`comp_assoc` and the corresponding `Global` laws prove substitution in
state-passing form.

* **§5.2.** [`frame_ok`](../../../Silmaril/SSA/HeapLocal/Frame/Defs.lean)
  evaluates using any binder fresh for the frame. `Realises` requires the
  same outcome for all frames. [`unframe`, `realises_unique`, `wp_iff`
  and `realises_realise`](../../../Silmaril/SSA/HeapLocal/Frame/Thms.lean)
  show that a global function local at a given heap determines exactly
  one outcome, and that every local computation has a global realiser.
* **§5.3.** [`seq_ok`, `separate` and `separate_total`](../../../Silmaril/SSA/HeapLocal/Sequence/Thms.lean)
  identify the two global orders on **all extensions** of the combined
  footprint. `framePair` explicitly projects the local separating pair to
  the ordinary result pair used by global state. Total inputs also give
  definedness.
* **§6.** `realises_pure` and `realises_extend` prove the relational
  unit and substitution laws. The global continuation must realise the
  local Kleisli arrow at each argument. With canonical realisers,
  `realise_bind` and `realiseK_comp` give equality everywhere.
  `realiseK_injective` shows no local arrow is lost. The canonical
  identity checks that the input heap extends the argument’s footprint.
  Global return accepts every heap. The unit claim therefore concerns
  realisation on the prescribed extensions.

## Background and checks

Krishnaswami credits Pitts, *Nominal Sets* (2013), O’Hearn and Pym on
bunched implications (1999), Day on convolution (1970), Calcagno, O’Hearn
and Yang on local action (2007), Kock on monads on symmetric monoidal
closed categories (1970), and Stark on local names (1996).
The partial case and the formal proofs here are new.

```sh
lake build --wfail +Silmaril.SSA.HeapLocal.Thms
lake env leanchecker --fresh Silmaril.SSA.HeapLocal.Thms
make check-source
```
