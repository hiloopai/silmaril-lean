# Do-notation with sums in Neel Krishnaswami’s SSA v2

**Neel Krishnaswami** wrote *SSA v2*. In `notes/proofs.md` §0.4 he
uses the soundness of Moggi’s computational metalanguage in §1. In
§10(3) and §11.2 he distinguishes the laws already used and proved
individually from the general theorem. This extension supplies a
first-order equational calculus and proves soundness for every derivation.

The source revision is `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [attribution and third-party notice](../../../../NOTICES/KrishnaswamiSSA/README.md)
and Eugenio Moggi, [*Notions of computation and monads*](https://doi.org/10.1016/0890-5401%2891%2990052-4),
*Information and Computation* 93 (1991), 55–92. The syntax, induction,
derived conversions and examples here are new. The operations and
categorical proofs they use are from the unchanged
[Krishnaswami library](../../Krishnaswami/Cat/MonadFreyd/Thms.lean).

## Using the theorem

Import [`Silmaril.SSA.ModelPurity.Metalanguage.Thms`](Thms.lean).
Names below are relative to `Silmaril.SSA.ModelPurity.Metalanguage`.
Use the following steps to prove that two expressions denote the same map.

1. Specify base types and typed primitive operations in a `Sig`. Form a
   derivation `d : Eqv f g` using the constructors of
   [`Derives`](Defs.lean) and the derived rules in [`Thms`](Thms.lean).
2. Choose a cartesian distributive category `V`, a strong monad
   `T : SSA.StrongMonad V`, and an `I : Interp S T` giving the
   objects and maps for the signature.
3. Apply `I.sound d` to obtain `I.eval f = I.eval g`. For equations
   on the primitives, use `Derives H` and `I.sound_of_validates`.
   Only the extra equations in `H` need proofs in the interpretation.

### Reading terms

A context is one type. Use `unit` for the empty context and
`prod Γ A` to add a variable. The result of `Tm S Γ A` is always
an expression in the base category, even if `A` contains `comp`.

| Notation | Term | Interpretation |
| --- | --- | --- |
| Whole context, old context, last variable | `id`, `fst`, `snd` | identity and projections |
| Simultaneous substitution | `seq u f` | precompose with `u` |
| Substitution under a binder | `u.keep A` | product of `u` with the identity on `A` |
| Return a value | `ret v` | postcompose with the monad unit |
| `do x ← f; g` | `bind f g` | pair the context with `f`, apply the strength, then Kleisli-extend `g` |
| Case on the last variable | `branches l r` | copair in the shared context |
| Case on a sum expression | `split s l r` | substitute the context and `s` into `branches l r` |
| Run a computation of sum type and inspect the result | `bind p (branches l r)` | sequence `p` once before choosing a branch |

A variable of type `comp A` denotes a computation as data.
Substitution can copy such an expression. To use its result at type
`A`, bind it. The laws do not allow arbitrary computations to be
discarded or reordered. `comp` can occur under products, sums and
itself.

## Source correspondence

| Source in *SSA v2* | New result or dependency |
| --- | --- |
| §§0.4, 10(3), 11.2 | `Interp.sound` and `sound_of_validates` by [induction on derivations](../../../Proofs/SSA/ModelPurity/Metalanguage/Sound.lean). |
| §§1.1–1.2, `lean/SSA/Cat/Distributive.lean` and `IndexedFreyd.lean` | Product, sum and empty-type β/η, substitution and the bind laws. `Derives.seq_split`, `split_inl`, `split_inr`, `sum_ext`, `zero_ext` and the case/bind conversions are [syntactic consequences](../../../Proofs/SSA/ModelPurity/Metalanguage/Derived.lean). |
| §§1.5, 1.7, `lean/SSA/Cat/FreydToIndexed.lean` | `Interp.eval_kleisli` and `eval_carry` identify do-terms for composition and the action via `Freyd.comp_eq_bind` and `act_eq_bind`. |
| §§1.8–1.9, `lean/SSA/Cat/ElgotMonad.lean` and `MonadFreyd.lean` | `Interp.eval_unit`, `eval_map`, `eval_join` and `eval_strength` recover the operations of the given monad. Soundness uses `StrongMonad.toIndexedFreyd`, whose laws follow from the monad and strength axioms. |

In `Derives.branches_bind` the continuation can refer to the original
sum variable. Each branch reconstructs its injection before the
continuation runs. In `branches_bind_wk` and `split_bind` the
continuation only uses the old context and the result. Each branch
drops its extra payload variable from the continuation’s context.

## Scope and checks

The source states the theorem for distributive categories. Such a
category need not have exponentials. This calculus has no function
types and assumes neither cartesian closure, iteration nor a commutative
monad. It proves soundness, with no completeness claim. Recursion
equations in §1 use the separate Elgot assumptions. The proof here does
not supply those equations or construct a monad from an EEC model.

The [checked examples](Checks.lean) combine associativity with case
distribution, use a hypothesis under a binder, and flatten a nested
computation. Krishnaswami’s `lean/SSA/Model/RelMonad.lean` supplies
the powerset model for two negative tests. Returned left and right
injections are distinguishable. An empty computation still has no result
when its continuation ignores the bound value.

```sh
lake build --wfail +Silmaril.SSA.ModelPurity.Metalanguage.Checks
```
