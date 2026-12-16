# Determinism when either of two cells can be freed

Neel Krishnaswami’s *ssa-v2*, `notes/concurrent/refinement.md` §4.5(ii)
at `e12336bd2bf1086fc0c25a4b0fdf748215ba19a5`, gives the following
example on two distinct owned heap keys. The example and semantics are
[Krishnaswami’s][credit]. The proofs in [DivergentChoice][api] are
independent.

| Standard SC tree | Can the observer occupy `a`? | `b`? | Both together? |
| --- | --- | --- | --- |
| `eitherCell a b` = `(free a; ⊥) ⊕ (free b; ⊥)` | Yes | Yes | No |
| `bothCells a b` = `free a; free b; ⊥` | Yes | Yes | Yes |

**The claimed strict order holds. The claim of no deterministic
representative is false for `Ψ_det`.** Both trees satisfy it. The
choice is already a base tree, since `⊕` uses the designated `flip`.
Its own lift gives the required equality.

## Why the tests differ

[OneOut][one] counts divergence as one outcome. A finite exit also
records a reply and a heap, up to renaming. With both cells owned,
each free is enabled in every compatible frame. The choice reaches
different heaps in two steps (`branches`) but never faults or returns
(`outcomes`). Hence [`psiDet`][det] holds. The bare `flip` would
return two distinct replies ([`Sched.not_det`][flip]).

* `detU` gives the released [four-observation predicate][unit].
  `representative` uses [five-observation equality][runs] including
  joint deadlock. Both work for arbitrary token holdings, formula
  interpretations and stop posts when the two owned keys are known.
* `strict` gives `eitherCell ≤ bothCells` on runs. Even the four
  observations fail in reverse. Start with no tokens, an empty stop
  post, known names covering the heap support and an equivariant
  formula interpretation. The proof releases both cells first and
  [replays the observer’s moves][along], including infinitely many
  marked moves. [Base progress](base-progress.md) rules out joint
  deadlock. The [reversal theorem](deterministic-pools.md) requires
  termination of the upper program.
* `demand_iff` tests whether an autonomous prefix makes room for a
  proposed frame. By `vacancies`, **every** base tree agreeing along
  named frames must visit a heap missing `a` and one missing `b`.
  It can never visit one missing both. Thus a representative whose
  visited heap domains form a chain under inclusion is impossible.
  `Ψ_det` imposes no such chain condition.

These are statements about trees in the [designated standard machine](../krishnaswami-designations.md).
They assign no syntactic effect grade to the choice and require no
syntactic equation axioms. Whether some *other* tree below a
divergent deterministic bound has no deterministic representative
is a separate question.

## Reproduce

Save this example as `Client.lean`. It uses the standard thread
interpretation and reserves exactly the support of the heap.

```lean
module
import Silmaril.SSA.Refinement.DivergentChoice.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms

open SSA SSA.Designated.SC.Std SSA.Refinement.DivergentChoice Nom
open scoped ProdAlg

-- The cells may even point to one another.
example {A : Type} [DecidableEq A] [Infinite A] (a b : A) (hne : a ≠ b) :
    let w := (Heap.single a (.name b)).set b (.name a)
    let D := supp (𝔸 := A) w
    let p : Part A (Heap A) (thr A).Fml := (w, SepAlg.emp)
    let l := Tree.thrF (𝔸 := A) (Fml := (thr A).Fml) (eitherCell a b)
    let u := Tree.thrF (𝔸 := A) (Fml := (thr A).Fml) (bothCells a b)
    Pool.DetU (model A).Mt (thr A).sem (fun _ => ∅) D l p ∧
      Pool.LeR (model A).Mt (thr A).sem (fun _ => ∅) D l u p ∧
      ¬ Pool.LeR (model A).Mt (thr A).sem (fun _ => ∅) D u l p := by
  intro w D p l u
  have ha : a ∈ w.dom := by simp [w]
  have hb : b ∈ w.dom := by simp [w]
  obtain ⟨le, no⟩ := strict ha hb hne (D := D) (fun _ h => h) (thr A).sem_smul
  exact ⟨detU (p := p) ha hb (Heap.dom_subset_supp w ha) (Heap.dom_subset_supp w hb),
    le, fun rev => no rev.shows⟩

#print axioms SSA.Refinement.DivergentChoice.strict
#print axioms SSA.Refinement.DivergentChoice.representative
#print axioms SSA.Refinement.DivergentChoice.vacancies
```

```sh
m=Silmaril.SSA.Refinement.DivergentChoice.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms"
lake env lean -DwarningAsError=true -DautoImplicit=false Client.lean
lake env leanchecker --fresh "$m"
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/Refinement/DivergentChoice/Thms.lean
[one]: ../../../../Silmaril/SSA/Krishnaswami/Run/Behave/Defs.lean
[det]: ../../../../Silmaril/SSA/Krishnaswami/Thread/PsiDet/Defs.lean
[flip]: ../../../../Silmaril/SSA/KrishnaswamiDec16/Par/Flip/Thms.lean
[unit]: ../../../../Silmaril/SSA/Krishnaswami9BA/Thread/UnitPred/Defs.lean
[runs]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[along]: ../../../../Silmaril/Proofs/SSA/Refinement/DivergentChoice/Along.lean
