module

public import Silmaril.SSA.Krishnaswami.Par.AlongIter.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongCov.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/RelNom.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Agreement along frames, with related ends (notes/concurrent/model.md 5.8, 5.9)

`AgreeNom s c c' h` of `Par/AlongNom.lean` says that two trees show the same beside every
environment with names: the ends, the states that a run comes to, the states at which a run
diverges, and the infinite runs.  Here the results of the two trees, which may be of two types, are
asked to be in a relation in place of being equal.  This is what `≈_T` of model 5.9 asks of the
first segments of two thread trees: their ends are related, and need not be the same.  The other
three clauses do not speak of a result, and they are those of `AgreeNom`.

An outcome of a run is `νB. (x, h')`.  Two outcomes with related results are `νB. (x, h')` and
`νB'. (x', h')`: the part `h'` is the same, and so are the names that the environment made and its
state.  The names `B` and `B'` that the two runs made need not be the same sets: a name of `B` that
is not a name of `h'` is private to the result `x`, and the other tree may have made another, or
none.  On the names of `h'` the two sets agree, for trees whose names are known, because a name of
`h'` is known or made.  So nothing is asked of `B'`, but that it can be taken apart from any finite
set, outside `B`: that is what an outcome, a class of representatives, gives, and it is what
sequencing uses.  The relation on results is told the names known at the two ends,
`D ∪ N ∪ (B ∪ B')`, and is not asked to be equivariant.

* `RelHalf ρ s c c' h`: four clauses, as `RefNom`.  `exits`: every run of `c` beside an environment
  that exits has a run of `c'`, beside the same environment to the same state and the same part,
  with a result related by `ρ`.  `covers`, `divAt`, `infs`: a state that a run of `c` comes to, a
  state at which a run of `c` diverges, an infinite run of `c`: `c'` has them.  With equality for
  `ρ` it is `RefNom`: `RefNom.relHalf`, `RelHalf.refNom`.
* `RelNom ρ s c c' h`: `RelHalf` both ways.  With equality for `ρ` it is `AgreeNom`:
  `agreeNom_iff_relNom`.
* `RelNom.refl`, `RelNom.symm`, `RelNom.trans`: on a relation that holds of each exit with itself;
  for the converse relation; for the composite `relComp`, which knows the names of the middle.
* `RelNom.ret`: two `ret`s.  A `ret` has the moves of the environment and nothing else, whatever
  its result is.
* `RelNom.bind`: (A3) (b) for related ends.  The continuations are asked to be related at each
  pair of related exits, knowing the names known there.
* `ends_sub_left`, `ends_sub_right`: the names known at the end of each of two runs are among
  those known at the two ends, `D ∪ N ∪ (B ∪ B')`.
* `RelNom.of_bind_ret`: two trees whose results, after a function of each, are related, agree
  with results that the functions take to related ones.

The theorems on runs are those of `Par/AlongNom.lean`, `Par/AlongSeq.lean` and
`Par/AlongCov.lean`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X X' X'' Y Y' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 X'']
  [Nominal 𝔸 Y] [Nominal 𝔸 Y']

/-- One half of agreement with related ends.  Beside every environment with names, from a state
whose frame fits `h`, knowing `D ⊇ s`: a run of `c` that exits has a run of `c'` that exits, with
the same names made by the environment, at the same state of it and with the same part, and the
two results are related by `ρ`, which is told the names known at the two ends; the names that the
run of `c'` made and the run of `c` did not can be taken apart from any finite set.  And what
else `c` shows, `c'` shows: the states that a run comes to, the states at which a run diverges,
and the infinite runs. -/
structure RelHalf (ρ : Finset 𝔸 → X → X' → W → Prop) (s : Finset 𝔸) (c : Tree S.R X)
    (c' : Tree S.R X') (h : W) : Prop where
  /-- `E`, with related results -/
  exits : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
    E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
    ∀ (B N : Finset 𝔸) (x : X) (h' : W) (q'' : E.Q), M.AExits E D c h q B N x h' q'' →
      ∀ F : Finset 𝔸, ∃ (B' : Finset 𝔸) (x' : X'), M.AExits E D c' h q B' N x' h' q'' ∧
        Disjoint (B' \ B) F ∧ ρ (D ∪ N ∪ (B ∪ B')) x x' h'
  /-- `A`, for a finite trace -/
  covers : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
    E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q → ∀ q' : E.Q,
      M.ACovers E D c h q q' → M.ACovers E D c' h q q'
  /-- `D` -/
  divAt : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
    E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q → ∀ q' : E.Q,
      M.ADivAt E D c h q q' → M.ADivAt E D c' h q q'
  /-- `A`, for an infinite trace -/
  infs : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
    E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q → M.AInfs E D c h q → M.AInfs E D c' h q

/-- Agreement along frames with related ends: `c` and `c'` agree on `{h}`, beside the environments
with names, when the names `s` are known, up to the relation `ρ` on their results. -/
structure RelNom (ρ : Finset 𝔸 → X → X' → W → Prop) (s : Finset 𝔸) (c : Tree S.R X)
    (c' : Tree S.R X') (h : W) : Prop where
  left : M.RelHalf ρ s c c' h
  right : M.RelHalf (fun G x' x h' => ρ G x x' h') s c' c h

/-- The composite of two relations on results.  The middle result has names of its own, so the
two relations are told sets of names that together have those of the composite. -/
def relComp (ρ₁ : Finset 𝔸 → X → X' → W → Prop) (ρ₂ : Finset 𝔸 → X' → X'' → W → Prop) :
    Finset 𝔸 → X → X'' → W → Prop :=
  fun G x x'' h => ∃ (G₁ G₂ : Finset 𝔸) (x' : X'), G ⊆ G₁ ∪ G₂ ∧ ρ₁ G₁ x x' h ∧ ρ₂ G₂ x' x'' h

end Machine

end SSA
