module

public import Silmaril.SSA.Krishnaswami.Par.RelNom.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/RelNomIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Agreement along frames with related ends, and loops

(A3) (c) for related ends: `RelNom` of `Par/RelNom.lean` is a congruence for loops.  The two loops
may have states of two types and results of two types.  A relation `ι` on the states of the two
loops is an invariant: at two related states the bodies agree up to `sumRel ρ ι`, which asks `ρ` of
two results that leave the loop and `ι` of two that go round again.  Then the loops agree up to
`ρ`.

This is what `≈_T` needs of the first segment of a loop of thread trees (`Tree.cut_dagger`): its
rounds end at related ends, which need not be the same.

The four clauses are had as `AgreeNom.dagger` of `Par/AlongIter.lean` has them, from the rounds of
the loop.

* `sumRel ρ ι`: the relation on the results of two rounds.
* `ARExits.rel`: a run of rounds of `b` that exits gives a run of `b'†` that exits, to the same
  state with the same part, with a related result.  The names of the run are finitely many, and
  the names that a round of `b'` makes are taken apart from those of the rounds that follow.
* `AExits.rel`: an exit of a tree gives an exit of a tree related to it, with other names known,
  after a permutation.  `AInfs.ret_change`: the infinite runs of a tree that has ended.
* `HPair G₀ ι E Db x D' x' h q`: a state of `b` and a state of `b'` in `ι`, at one part and one
  state of the environment, each with the names known on its side.  For the three clauses that
  have runs without end the names cannot be chosen once: each round of `b` is renamed apart
  from the names known beside `b'`, and the two sides do not know the same names after it.
* `HPair.exits`, `HPair.round`, `HPair.covers`, `HPair.divAt`, `HPair.div`, `HPair.infs`: what
  the body of `b` shows from a pair, the body of `b'` shows, carried by a permutation.
* `ALoopDiv.rel`, `HPair.loop_div`: rounds of `b` that do not end give rounds of `b'` that do
  not end.
* `HKnown`, `ARRuns.head`: a run of rounds to a configuration is a run of the system of rounds
  to the head of a round, and a run of the body.
* `HRel G₀ ι E u v`: the heads of a round of `b` and of a round of `b'`: a pair, after a
  permutation that fixes `G₀`.  `rsys_rel`: the rounds of `b`, as a system, are simulated by
  the rounds of `b'`.
* `HRel.covers`, `HRel.divAt`, `HRel.term`: the three clauses at related heads; the state
  covered is carried by a permutation, which `ACovers.back` and `ADivAt.back` undo at the end.
* `RelHalf.dagger_aux`, `RelHalf.dagger`, `RelNom.dagger`: the congruence.

The lemmas here open the runs along frames, by the lemmas of `Par/AlongNom.lean`,
`Par/AlongSeq.lean` and `Par/AlongIter.lean`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y]
  [Nominal 𝔸 Y']

/-- The relation on the results of two rounds: two results that leave the loop are in `ρ`, and
two that go round again are in `ι`. -/
def sumRel (ρ : Finset 𝔸 → Y → Y' → W → Prop) (ι : Finset 𝔸 → X → X' → W → Prop) :
    Finset 𝔸 → Y ⊕ X → Y' ⊕ X' → W → Prop := fun G z z' h =>
  match z, z' with
  | .inl y, .inl y' => ρ G y y' h
  | .inr x, .inr x' => ι G x x' h
  | _, _ => False

variable {b : X → Tree S.R (Y ⊕ X)} {b' : X' → Tree S.R (Y' ⊕ X')}
  {ρ : Finset 𝔸 → Y → Y' → W → Prop} {ι : Finset 𝔸 → X → X' → W → Prop} {s₀ G₀ : Finset 𝔸}

/-! ## One round, with other names known -/

section Round

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

/-- A state `x` of the loop `b` with the names `Db` known, and a state `x'` of the loop `b'`
with the names `D'` known, at one part and one state of the environment: the two states are in
`ι`; the names of the part and of the state of the environment are known on both sides, in
`Kc`, with `G₀`; the names of each state of a loop are known on its side. -/
def HPair (G₀ : Finset 𝔸) (ι : Finset 𝔸 → X → X' → W → Prop) (E : Env 𝔸 W)
    [MulAction (FinPerm 𝔸) E.Q] (Db : Finset 𝔸) (x : X) (D' : Finset 𝔸) (x' : X') (h : W)
    (q : E.Q) : Prop :=
  ∃ G Kc : Finset 𝔸, ι G x x' h ∧ E.Fits h q ∧ G₀ ⊆ Kc ∧ supp h ⊆ Kc ∧
    Supports (↑Kc : Set 𝔸) q ∧ Kc ⊆ Db ∧ Kc ⊆ D' ∧ supp x ⊆ Db ∧ supp x' ⊆ D'

end Round

/-! ## The rounds of the two loops, as systems -/

section Heads

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

/-- The names of the head of a round are known. -/
def HKnown (s₀ : Finset 𝔸) (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q]
    (u : Finset 𝔸 × X × W × E.Q) : Prop :=
  s₀ ∪ supp u.2.1 ⊆ u.1 ∧ supp u.2.2.1 ⊆ u.1 ∧ E.Named u.1 ∧ Supports (↑u.1 : Set 𝔸) u.2.2.2

/-- The heads of a round of `b` and of a round of `b'`: the second is at the part and the state
of the first, carried by a permutation that fixes `G₀`, and the two are a pair after it. -/
def HRel (G₀ : Finset 𝔸) (ι : Finset 𝔸 → X → X' → W → Prop) (E : Env 𝔸 W)
    [MulAction (FinPerm 𝔸) E.Q] (u : Finset 𝔸 × X × W × E.Q) (v : Finset 𝔸 × X' × W × E.Q) :
    Prop :=
  ∃ π : FinPerm 𝔸, (∀ a ∈ G₀, π a = a) ∧ v.2.2.1 = π • u.2.2.1 ∧ v.2.2.2 = π • u.2.2.2 ∧
    HPair G₀ ι E (u.1.map π.toEmbedding) (π • u.2.1) v.1 v.2.1 v.2.2.1 v.2.2.2

end Heads

end Machine

end SSA
