module

public import Silmaril.Logic.SetTheory.Trace.Defs
public import Silmaril.Logic.SetTheory.Coding.Defs

@[expose] public section

/-!
# Object-level finite traces as graphs indexed by an element of ω

`graphTrace I R F` is one closed membership sentence. Its trace length `k` and its finite trace
`f` are quantified inside the sentence:

* `w` is ω, `k ∈ w`, and `s = k ∪ {k}`;
* `f` is total and single-valued on every `i ∈ s` (`f` may have other entries outside `s`);
* every value of `f` at `∅` satisfies `I`, every value at `k` satisfies `F`;
* for every `i ∈ k`, `R` holds between values of `f` at `i` and at `i ∪ {i}`.

`I`, `R` and `F` are arbitrary supplied formulas, with the conventions of `Trace.Defs`: `R`'s
index `1` is the current state and index `0` the next. The `ZFSet` meaning of the sentence is
the existence of some `Trace.Run` of some finite length (`Trace.Graph.Thms`).
-/

namespace Silmaril.Logic.SetTheory.Inductive.Trace.Graph

open Coding

/-- Instantiate a one-state formula at the context variable `v`. -/
def at1 {n : Nat} (I : Formula 1) (v : Fin n) : Formula n := I.subst fun _ => v

/-- Instantiate a transition formula at current state `c` and next state `d`. -/
def at2 {n : Nat} (R : Formula 2) (c d : Fin n) : Formula n := R.subst (Fin.cons d fun _ => c)

/-- For every `i ∈ s`, `f` has exactly one entry `(i, v)`. -/
def totalAt {n : Nat} (f s : Fin n) : Formula n :=
  .all (.imp (.mem 0 s.succ)
    (.ex (.conj (isEntryAt f.succ.succ (Fin.succ 0) 0)
      (.all (.imp (isEntryAt f.succ.succ.succ (Fin.succ (Fin.succ 0)) 0) (.eq 0 (Fin.succ 0)))))))

/-- Every entry of `f` at `∅` satisfies `I`. -/
def initAt {n : Nat} (I : Formula 1) (f : Fin n) : Formula n :=
  .all (.imp (isEmptyAt 0) (.all (.imp (isEntryAt f.succ.succ (Fin.succ 0) 0) (at1 I 0))))

/-- Every entry of `f` at `k` satisfies `F`. -/
def finalAt {n : Nat} (F : Formula 1) (f k : Fin n) : Formula n :=
  .all (.imp (isEntryAt f.succ k.succ 0) (at1 F 0))

/-- For `i ∈ k` and `j = i ∪ {i}`, entries `(i, a)` and `(j, b)` of `f` satisfy `R a b`. -/
def stepAt {n : Nat} (R : Formula 2) (f k : Fin n) : Formula n :=
  .all (.imp (.mem 0 k.succ) (.all (.imp (isSuccAt 0 (Fin.succ 0))
    (.all (.imp (isEntryAt f.succ.succ.succ (Fin.succ (Fin.succ 0)) 0)
      (.all (.imp (isEntryAt f.succ.succ.succ.succ (Fin.succ (Fin.succ 0)) 0)
        (at2 R (Fin.succ 0) 0))))))))

/-- The closed sentence: some finite `R`-trace indexed by `0, …, k` with `k ∈ ω` starts in `I`
and ends in `F`. -/
def graphTrace (I : Formula 1) (R : Formula 2) (F : Formula 1) : Sentence :=
  .ex (.conj (isOmegaAt 0) (.ex (.conj (.mem 0 (Fin.succ 0)) (.ex (.ex
    (.conj (isSuccAt 0 (Fin.succ (Fin.succ 0)))
      (.conj (totalAt (Fin.succ 0) 0)
        (.conj (initAt I (Fin.succ 0))
          (.conj (finalAt F (Fin.succ 0) (Fin.succ (Fin.succ 0)))
            (stepAt R (Fin.succ 0) (Fin.succ (Fin.succ 0))))))))))))

end Silmaril.Logic.SetTheory.Inductive.Trace.Graph
