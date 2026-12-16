# Transporting typed Hoare judgments

Use `Silmaril.Logic.Hoare.Transport.Thms` to compose correctness guarantees
over the [typed Hoare interface](typed-hoare.md). The namespace is
`Silmaril.Logic.Hoare.Transport`. This is a new Silmaril development.
[Neel Krishnaswami](../../NOTICES/KrishnaswamiSSA/README.md) wrote the SSA
calculus, nominal machine and concurrent separation logic that motivate the
frame and progress conditions.

## Which way does a proof travel?

Let `S` specify a program and `T` implement it. A
[`Translation S T`](../../Silmaril/Logic/Hoare/Transport/Defs.lean)
maps both type indices, code, preconditions and input-dependent postconditions
forwards. The assertion maps preserve entailment. For concrete states the
projection goes **backwards**. A concrete state satisfies the translated
predicate when its projection satisfies the original one.

A `Refinement S T` transports validity of both partial and total triples.
Use `f.mapPartial h`, `f.mapTotal h` or `(f.comp g).mapTotal h`.
`Translation.refine` separates preservation of safety from the obligation to
prove target progress on source total triples. It makes no claim about
transporting derivations. `Exact f` additionally reflects each judgment.

The [transformer rules](../../Silmaril/Logic/Hoare/Transport/Rules.lean)
explain how to construct and use these arrows.

* `partial_conseq` and `total_conseq` strengthen the translated precondition
  and weaken the translated postcondition when the target has the relevant
  weakest precondition and permits postcondition weakening.
* With representable weakest preconditions, preservation for **every**
  precondition is equivalent to
  `f.pre (wp S c q) ≤ wp T (f.code c) (f.post q)` for total correctness.
  The partial rule uses `wlp`. Use `Translation.ofWP` to combine the two.
* For [inverse image](../../Silmaril/Logic/Hoare/Transport/Pullback.lean)
  along `π`, `total_pullback_iff` identifies exactness at fixed code and
  postcondition with the source WP being `Set.kernImage π` of the target WP.
  This tests **all** concrete states above each abstract state, including
  empty fibers. `partial_pullback_iff` gives the liberal version.

## How to discharge the obligations

For maximal operational runs, [`ofRuns`](../../Silmaril/Logic/Hoare/Transport/Runs.lean)
checks concrete entry existence whenever the specification has an entry,
reflection of reachable undefined behavior, and coverage of each concrete
run by the specification's completed observations. The common view keeps
projected returns and traps. A single nonreturn tag covers blocking, stuck
runs and divergence. This suffices for the two judgments, which ignore the
trace. Matching finite returns alone cannot establish total correctness.

For [separation assertions](../../Silmaril/Logic/Hoare/Transport/Separation.lean),
`preservesSep_iff` requires mapping joins and lifting every split of the
projection of a **given whole**. `preservesWand_iff` requires mapping joins
and lifting every extension of a **given part**. Both properties compose.
`assertion_preimage` also checks atoms and the exact preimage of the unit.
`PreservesSep.framed` transfers an already framed contract. A frame rule
for the underlying program still requires a semantic argument.

## An institution of implementations

[Systems](../../Silmaril/Logic/Hoare/Transport/Category.lean) bundle a program
family and logic. Their arrows are refinements. Exact arrows form Mathlib's
`WideSubcategory exactArrows`.

In the [institution](../../Silmaril/Logic/Hoare/Transport/Institution.lean),
a signature is a system `S`, a sentence is a typed triple with its mode,
and a model is an implementation `h : S ⟶ M`. Model morphisms are
commuting triangles in `Under S`. The reduct of `h` along `f : R ⟶ S`
is `f ≫ h`. Satisfaction in the reduced model and satisfaction of the
translated sentence in `h` test the same triple in `M`.

`institution` is the functor into rooms. Use `bundled` for the
single-universe `Inst` and `(corridor f).entails_map` for semantic
consequence. `model_map` proves preservation along model morphisms.
`valid_iff_all` tests validity using the identity implementation.
Comparing the base logics directly gives an iff for all sentences
precisely for exact arrows (`exact_iff_base`).

## A composable typed example

Store extra metadata beside the value and keep it unchanged during execution.
The forward guarantee works for any metadata type. To reflect judgments,
the proof below supplies a value so every source state has a representative.

```lean
import Silmaril.Logic.Hoare.Transport.Thms

open Silmaril.Logic.Hoare.Typed Silmaril.Logic.Hoare.Transport CategoryTheory

namespace Client

-- An extra register can hold metadata of arbitrary type. The user
-- function reads and returns a value in the specified finite range.
abbrev programs (K : Type) :=
  Program.of (fun n m : Nat => (Fin n × K) → (Fin m × K))

abbrev model (K : Type) : Pointwise (programs K) where
  State n := Fin n × K
  Post _ m := Set (Fin m × K)
  valid c q x := c x ∈ q
  ends _ _ := True

def extend (K D : Type) : Refinement (model K).logic (model (K × D)).logic where
  input n := n
  output m := m
  code f x := let y := f (x.1, x.2.1); (y.1, y.2, x.2.2)
  pre p := (fun x => (x.1, x.2.1)) ⁻¹' p
  post q := (fun x => (x.1, x.2.1)) ⁻¹' q
  pre_mono := fun h => Set.preimage_mono h
  post_mono := fun h => Set.preimage_mono h
  mapPartial h _ hx := h _ hx
  mapTotal h := ⟨fun _ hx => h.1 _ hx, fun _ _ => trivial⟩

theorem extend_exact (K D : Type) (d : D) : Exact (extend K D) where
  reflectPartial h x hx := h (x.1, x.2, d) hx
  reflectTotal h := ⟨fun x hx => h.1 (x.1, x.2, d) hx, fun _ _ => trivial⟩

example : Exact ((extend Unit Bool).comp (extend (Unit × Bool) Nat)) :=
  (extend_exact Unit Bool false).comp (extend_exact (Unit × Bool) Nat 0)

example {A B C : System} (f : A ⟶ B) (g : B ⟶ C) (s : Sentence A) :
    (room B).Sat (Under.mk g) (s.map f) ↔ (room A).Sat (Under.mk (f ≫ g)) s :=
  satisfaction f (Under.mk g) s

end Client
```

## Reproduce

Save the Lean block as `Client.lean` and run from the repository root.

```sh
make check CHECK_TARGETS=+Silmaril.Logic.Hoare.Transport.Thms
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh Silmaril.Logic.Hoare.Transport.Thms
```
