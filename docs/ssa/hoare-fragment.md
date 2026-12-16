# Sequencing open fragments

Use [`Silmaril.Logic.Hoare.Fragment.Thms`][api] for typed code that
can fall through to another fragment. A jump to a different block and
an early return both bypass the next fragment. A postcondition must
cover those exits too.

This is a new Silmaril library built on [typed Hoare logic](typed-hoare.md).
[**Neel Krishnaswami**][notice] wrote the original SSA calculi and their
proofs. The interfaces and the results below are independent extensions.
They use no SSA dialect, machine backend or calling convention.

## The entry, the exit and the caller

* A **fragment** of assembly, IR or other code starts at a specified
  entry. Its postcondition describes the local states at fallthrough
  and any nonlocal transfers, including the destination and its arguments.
* A **function** has a caller-facing contract on arguments, results and
  resources. A lowering must establish the fragment precondition at
  function entry and recover the function postcondition on every
  permitted exit. Register preservation, stack restoration and the
  encoding of the return address belong to the calling convention.
  Sequencing alone proves none of these facts.
* An open basic block can jump out of a region. Closing that region
  requires reconnecting the right labels and establishing any loop
  invariants and termination obligations. A jump can be a successful
  exit from a fragment without terminating the enclosing function.

## Use an existing syntax

The namespace is `Silmaril.Logic.Hoare.Fragment`. The
[interfaces][defs] are separate capabilities.

| Capability | Meaning |
| --- | --- |
| `Algebra P` | For `P : Typed.Program`, `out j` is the output matching entry `j`. `skip i` is the identity fragment. `seq` consumes `P.Code i (out j)` and `P.Code j o` in that order. |
| `Lawful P` | A setoid on each code type, two identities, associativity and congruence for `seq`. |
| `Respects L` | Partial validity and must-progress are invariant under the selected equivalence. |
| `IdentityRules L` | `idPost` describes the identity, which satisfies both judgments. |
| `Rules L` | `Compatible q r s t` justifies going from intermediate post `q` to sequel pre `r`, sequel post `s` and final post `t`. |

The [sequencing rules][rules] include `Rules.partial_seq`,
`Rules.must_seq` and `Rules.total_seq`. The must rule uses the first
partial judgment to justify entering the sequel. It requires progress
from both fragments on their respective preconditions. For consequence,
use `Typed.PartialCorrectness.conseq` or `Typed.TotalCorrectness.conseq`
with a stronger precondition and a weaker postcondition. These require
`Typed.PostMono` and the corresponding transformer. The general
`le_wlp_seq` and `le_wp_seq` give sufficient preconditions.
No completeness of a proof system or representability of a weakest
precondition follows from `Algebra` alone.

[The category][category] uses `Boundary P` as objects. Its arrows from
`i` to `j` are classes of code with output `out j`. The more general
`Hom i o` and `comp` also allow a final output outside the image of
`out`. With `Respects L`, `quotientLogic` interprets those classes.
`partial_ofCode` and `total_ofCode` reflect and preserve judgments.
No category on the raw input type or setoid on raw code is installed.

[Classes of code][classes] support `Algebra.seq` and `skip` with the
laws holding by equality. `quotientLogic L` inherits `IdentityRules`,
`Rules` and `Typed.PostMono` whenever `L` has them. The intermediate
assertions and their compatibility test are unchanged.

If a transformer exists for `L`, `Respects.wlp_equiv` or
`Respects.wp_equiv` gives mutual entailment of its results for
equivalent code. With antisymmetric precondition entailment, the
results are equal. In this case the quotient inherits each available
transformer, with computation rules `wlp_ofCode` and `wp_ofCode`.
These constructions use no choice of a representative.

## Prove the rules from observations

An [`Interpretation P`][model] chooses a state space for each output,
an escape type and an evaluator. Prove the two `Compositional M`
equations for `skip` and `seq`. Then use `M.logic` or
`Typed.logicFor P M`. The [semantic theorems][semantics] provide the
rules, postcondition monotonicity, WLP and WP. To choose equality of
evaluations as the code equivalence, install `M.lawful` and
`M.respects` locally. Multiple evaluators can use the same syntax.

[`Behavior`][behavior] reuses the [nonempty powerset][powerset] and
[operational outcomes][outcomes]. Each successful exit is either
`Sum.inl state` or `Sum.inr escape`. Every observed successful exit
must satisfy the post. Partial correctness excludes `some .trap`.
Must-progress excludes `none`, which can represent divergence,
blocking or getting stuck. The two obligations together imply at
least one successful exit for each admitted input (`total_has_exit`).
An implementation must justify its observation coverage and treatment
of undefined behavior and missing entries. This model carries no traces,
fairness assumptions or frame rule.

The postcondition may refer to the original state `x`. At a normal
intermediate state `y`, `Interpretation.Compatible.enter` establishes
the sequel precondition. `finish` combines the first post at `x`
with the second post at `y`. At an escape, `escape` establishes the
final post at `x` directly. [`Kernel.wrong_exit`][wrong] proves why
the last requirement matters. Both fragments are totally correct and
the sequel accepts every input and always falls through. If the first
fragment returns early, the composite violates the normal-only post.

With all predicates available, `Interpretation.wlp_seq` and `wp_seq`
are equalities. `M.before b False True Q` checks liberal validity of
the sequel at each fallthrough, holding the original input in `Q`
fixed. `M.before b False False Q` requires total validity there.
Both leave `Q` unchanged on escapes. `must_seq_iff` requires progress
of the sequel only on reachable normal outputs. `wlp_skip` and
`wp_skip` both test the post at the unchanged state.

For a dependent exit family, use `Escape := Sigma Args`.
[`Behavior.bindExit`][routing] takes one normal continuation and
one continuation per label with its own argument type.
`exitPost` and `all_bindExit` give the corresponding backward rule.
Ordinary sequencing propagates all of these named exits unchanged.

### Connect labels to blocks

Use [`Kernel.link dest a b h`][link] when exits carry block arguments.
Here `dest` maps each label to an entry index. The left fragment
`a` can fall through to `b` or transfer a payload of type
`State (dest l)` to the handler `h l`. All these continuations have
the same output interface and may export a new family of exits.
This operation connects one layer of blocks. It does not recursively
resolve labels reached in the handlers.

* `link_forward` recovers ordinary sequencing by passing each exit
  and its arguments through unchanged. `link_assoc` permits connecting
  the next layer either after the first dispatch or separately to
  every first-layer continuation.
* [`wlp_link`, `wp_link`][linkrules] hold the original input fixed
  and propagate the final post backwards through the selected handler.
  `partial_link_iff` and `total_link_iff` state the judgment forms.
  `must_link_iff` restricts the progress obligation to reached
  fallthroughs and reached label–argument pairs.

## Transport triples and evaluate classes

The [typed Hoare institution](hoare-transport.md) uses systems of
programs and logics as signatures. A triple can ask for partial or
total correctness. Three [refinements][evaluation] translate such
triples while keeping the assertions.

| Arrow | Effect on code | Required evidence |
| --- | --- | --- |
| `quotientRefinement L` | Take the semantic class with `ofCode`. | `Lawful P` and `Respects L`. |
| `M.refinement` | Use `M.eval` as a kernel. Entry `i` goes to `out i`. | An interpretation `M` of the fragment algebra. |
| `M.classRefinement agrees` | Evaluate a class with `M.denoteClass`. | `Lawful P`, invariance of evaluation under its equivalence, and `Respects M.logic`, obtainable from `M.respects_of_eval agrees`. |

All three preserve and reflect partial and total validity on translated
triples. [`M.refinement_factor`][factor] identifies the composite
through classes with direct evaluation. `must_denoteClass` compares
progress independently of safety. `wlp_denoteClass` and
`wp_denoteClass` give equalities since the preconditions are sets.

If `M` is compositional, `M.functor agrees` also preserves identity
and composition in the categories of fragment boundaries.
`M.faithful_iff agrees` says exactly when it distinguishes arrows.
For code from `i` to `out j`, equal evaluations must imply equivalent
code. This holds for `M.lawful`. The theorem allows distinct entries
to share an output. It requires no reflection at final outputs
outside the image of `out`. It does not assert fullness, recovery
of raw syntax or equivalence of all implementation models.

When source and target have matching universe levels for their
indices, code and assertions, a refinement is a morphism of
`Transport.System`. Along this morphism, a model reduces by
precomposition and model arrows keep their implementation maps.
`Transport.satisfaction` relates the translated sentence at the model
to the original sentence at its reduct. `Transport.exact_iff_base`
separately compares validity in the two chosen logics.

## Example

[`Kernel`][kernel] represents a fragment by its evaluator. Here the
intermediate state is a Boolean. The jump carries a Boolean and the
return carries a natural number. The dispatch example connects the jump
to a handler and forwards the return. The fallback loops, but the
jump never enters it.

```lean
module
import Silmaril.Logic.Hoare.Fragment.Thms

open Silmaril.Logic.Hoare.Typed Silmaril.Logic.Hoare.Fragment

namespace Example

inductive Port where | entry | block
inductive Label where | jump | ret

abbrev State : Port → Type
  | .entry => Nat
  | .block => Bool

abbrev dest : Label → Port
  | .jump => .block
  | .ret => .entry

abbrev Args (l : Label) := State (dest l)

abbrev E := Sigma Args
abbrev P := Kernel.program State E
abbrev M := Kernel.semantics State E

def checkZero : P.Code .entry .block := Kernel.next (fun n => decide (n = 0))
def jump : P.Code .block .entry := Kernel.leave (fun b => ⟨.jump, b⟩)
def ret : P.Code .entry .block := Kernel.leave (fun n => ⟨.ret, n⟩)

def mid : M.Post .entry .block := fun (n : Nat) => {Sum.inl (decide (n = 0))}
def sent : M.Post .block .entry := fun (b : Bool) => {Sum.inr ⟨.jump, b⟩}
def post : M.Post .entry .entry := fun (n : Nat) => {Sum.inr ⟨.jump, decide (n = 0)⟩}

example : TotalCorrectness M.logic Set.univ (Algebra.seq checkZero jump) post := by
  have ha : TotalCorrectness M.logic Set.univ checkZero mid :=
    (Kernel.total_next _ _ _).2 (fun _ _ => rfl)
  have hb : TotalCorrectness M.logic Set.univ jump sent :=
    (Kernel.total_leave _ _ _).2 (fun _ _ => rfl)
  refine Rules.total_seq ha hb ?_
  refine ⟨fun _ => Set.mem_univ _, ?_, ?_⟩
  · intro x y z h h'
    cases Sum.inl.inj h
    exact h'
  · intro x e h
    cases h

example : TotalCorrectness M.logic Set.univ (Algebra.seq ret jump)
    (fun n => {Sum.inr ⟨.ret, n⟩}) :=
  (Kernel.total_leave_seq _ _ _ _).2 (fun _ _ => rfl)

def handlers : (l : Label) → Kernel State E (dest l) .entry
  | .jump => Kernel.next (fun b => if b then 1 else 0)
  | .ret => Kernel.forward dest .ret

def fallback : P.Code .entry .entry := ⟨fun _ => .spin⟩

example : TotalCorrectness M.logic Set.univ (Kernel.link dest jump fallback handlers)
    (fun (b : Bool) => {Sum.inl (if b then (1 : Nat) else 0)}) := by
  apply (Kernel.total_link_iff dest jump fallback handlers _ _).2
  apply (Kernel.total_leave _ _ _).2
  intro b _
  exact (Behavior.all_done _ _ _ _).2 rfl

open Silmaril.Logic.Hoare.Transport CategoryTheory

abbrev Raw := System.of M.logic
abbrev Classes := System.of (quotientLogic M.logic)

def classify : Raw ⟶ Classes := quotientRefinement M.logic

example (s : Sentence Raw) : (s.map classify).Valid ↔ s.Valid :=
  (exact_iff_base classify).1 (quotientRefinement_exact M.logic) s

example (N : Under Classes) (s : Sentence Raw) :
    (room Classes).Sat N (s.map classify) ↔
      (room Raw).Sat ((Under.map classify).obj N) s :=
  satisfaction classify N s

example : wp (quotientLogic M.logic) (comp (ofCode checkZero) (ofCode jump)) post =
    wp M.logic checkZero (M.before jump False False post) :=
  M.wp_seq checkZero jump post

end Example
```

The [regressions][tests] also cover an unreachable loop, a reachable
loop, a trap, mixed successful and diverging paths, exit dispatch,
quotient judgments and consequence. The annotated syntax there has
two entries sharing one state interface and a final output outside
the image of `out`. Two different source positions give distinct raw
terms in the same class. Evaluation on classes is still faithful.

```sh
api=Silmaril.Logic.Hoare.Fragment.Thms
tests=Silmaril.Proofs.Logic.Hoare.Fragment.Regression
lake build --wfail "+$api" "+$tests"
make check CHECK_TARGETS="+$api +$tests"
lake env leanchecker --fresh "$tests"
```

[api]: ../../Silmaril/Logic/Hoare/Fragment/Thms.lean
[defs]: ../../Silmaril/Logic/Hoare/Fragment/Defs.lean
[rules]: ../../Silmaril/Logic/Hoare/Fragment/Rules.lean
[category]: ../../Silmaril/Logic/Hoare/Fragment/Category.lean
[classes]: ../../Silmaril/Logic/Hoare/Fragment/Classes.lean
[evaluation]: ../../Silmaril/Logic/Hoare/Fragment/Evaluation.lean
[factor]: ../../Silmaril/Logic/Hoare/Fragment/Factor.lean
[model]: ../../Silmaril/Logic/Hoare/Fragment/Interpretation.lean
[semantics]: ../../Silmaril/Logic/Hoare/Fragment/Semantics.lean
[behavior]: ../../Silmaril/Logic/Hoare/Fragment/Behavior.lean
[powerset]: ../../Silmaril/Semantics/Calco2019/Examples/SetModels/Nonempty/Thms.lean
[outcomes]: ../../Silmaril/Semantics/Operational/Policy/Defs.lean
[kernel]: ../../Silmaril/Logic/Hoare/Fragment/Kernel.lean
[routing]: ../../Silmaril/Logic/Hoare/Fragment/Routing.lean
[wrong]: ../../Silmaril/Logic/Hoare/Fragment/Exits.lean
[tests]: ../../Silmaril/Proofs/Logic/Hoare/Fragment/Regression.lean
[notice]: ../../NOTICES/KrishnaswamiSSA/README.md
[link]: ../../Silmaril/Logic/Hoare/Fragment/Handlers.lean
[linkrules]: ../../Silmaril/Logic/Hoare/Fragment/Link.lean
