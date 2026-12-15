module

public import Silmaril.SSA.Krishnaswami.Nom.Restriction.Thms
public import Silmaril.SSA.Krishnaswami.Seg.BaseCodiag.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/Names.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Segments with names: the unit and the sequencing (model 5.8, "Segments with names"; (G1))

Beside an environment with names an element of `Seg` gives, at each position `p`, an `Obs` whose
ends are classes `νB. (x, p')`, a result and a position under the names made on the way, and whose
dead ends are classes `νB. d` too.  This file has these families, their unit and their sequencing,
and the laws of a monad.  The positions `P` and the dead ends `L` are any nominal sets.

* `NObs 𝔸 P L X`: what is shown from one position.  `nuO B`: under the names `B`.
* `NSupp s f`: the finite set `s` supports the Kleisli map `f`.  A permutation that fixes `s`
  commutes with `f`, and what `f x p` shows has its names in `s`, `x` and `p`: the *uniform
  support*, "no guessing".
* `ext f`: the extension of `f` to the classes: `ext f (νB. (x, p))` is `f x p` under `B`, for a
  representative whose `B` is apart from a support of `f`.  `ext_mk`: the choice of the
  representative does not matter (`nuO_rep_le` is the argument).
* `nret`, `nbind`; `nret_nbind`, `nbind_nret`, `nbind_assoc`.  `NSupp.nbind`: sequencing keeps the
  supports.

## Why the uniform support, and why the dead ends are classes

Both conditions are needed for associativity.

*No uniform support.*  Let `A` show the one end `ν{a}. a`, let `f` forget its argument and return
`()`, and let `g ()` show every name `b` as an end; `g` commutes with every permutation.  In
`(A >>= f) >>= g` the end of `A >>= f` is `()`, with no name bound, so the ends are the names `b`.
In `A >>= (f >>= g)` the ends of `g ()` are under the binder of a representative `ν{a'}. a'`: they
are the names `b ≠ a'` and the class `ν{a'}. a'`, a bound name, which the first side does not
show.  `g` guesses the name that was hidden from it.  `NSupp.supp_ex` forbids it: the names of an
end of `g x p` are in the support of `g`, in `x` and in `p`.

*Dead ends as raw sets.*  Let the states covered be a set of states `q'`, not of classes.  A state
covered after a name `b` was made mentions `b`.  In `(s >>= f) >>= g` the representative of the end
of `s` avoids the names of `f` only, in `s >>= (f >>= g)` it avoids those of `g` too; so the state
`q'(b)` with `b` a name of `g` is covered on one side and not on the other.  As a class `ν{b}. q'(b)`
it is the same on both sides.
-/

@[expose] public section

universe a

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## Restriction: what the file needs beyond `SSA/Nom/Restriction.lean` -/

section Res

variable {A : Type*} [Nominal 𝔸 A]

theorem nu_empty (o : Res 𝔸 A) : Res.nu ∅ o = o := by
  induction o using Res.ind with
  | h B x => simp [Res.nu_mk]

theorem nu_union (B C : Finset 𝔸) (o : Res 𝔸 A) : Res.nu (B ∪ C) o = Res.nu B (Res.nu C o) := by
  induction o using Res.ind with
  | h D x => simp [Res.nu_mk, Finset.union_assoc]

theorem smul_nu (π : FinPerm 𝔸) (B : Finset 𝔸) (o : Res 𝔸 A) :
    π • Res.nu B o = Res.nu (B.map π.toEmbedding) (π • o) := by
  induction o using Res.ind with
  | h D x => rw [Res.nu_mk, Res.smul_mk, Res.smul_mk, Res.nu_mk, Finset.map_union]

end Res

/-! ## What is shown from a position, and the binder on it -/

variable {P : Type*} [Nominal 𝔸 P] {L : Type*} [Nominal 𝔸 L]
  {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y] {Z : Type*} [Nominal 𝔸 Z]

/-- What an element shows from one position: the ends are classes of a result and a position, the
dead ends are classes. -/
abbrev NObs (𝔸 : Type a) [DecidableEq 𝔸] [Infinite 𝔸] (P : Type*) [Nominal 𝔸 P] (L : Type*)
    [Nominal 𝔸 L] (X : Type*) [Nominal 𝔸 X] :=
  Obs (Res 𝔸 L) (Res 𝔸 (X × P))

/-- Under the names `B`. -/
def nuO {A : Type*} [Nominal 𝔸 A] (B : Finset 𝔸) (O : Obs (Res 𝔸 L) (Res 𝔸 A)) :
    Obs (Res 𝔸 L) (Res 𝔸 A) where
  ex := {e | ∃ o, (e.1, o) ∈ O.ex ∧ Res.nu B o = e.2}
  dead := {d | ∃ d₀, d₀ ∈ O.dead ∧ Res.nu B d₀ = d}
  inf := O.inf

/-! ## The Kleisli maps -/

/-- `s` supports the Kleisli map `f`: a permutation that fixes `s` commutes with `f`, and what
`f x p` shows has its names in `s`, in `x` and in `p` (the uniform support: `f` guesses no
name).  See the head of the file for why associativity needs the second. -/
structure NSupp (s : Finset 𝔸) (f : X → P → NObs 𝔸 P L Y) : Prop where
  /-- the ends commute with the permutations that fix `s` -/
  ex : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ x p m o, (m, o) ∈ (f x p).ex →
    (m, π • o) ∈ (f (π • x) (π • p)).ex
  /-- the dead ends commute with the permutations that fix `s` -/
  dead : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ x p d, d ∈ (f x p).dead →
    π • d ∈ (f (π • x) (π • p)).dead
  /-- "infinite" commutes with the permutations that fix `s` -/
  inf : ∀ π : FinPerm 𝔸, (∀ a ∈ s, π a = a) → ∀ x p, (f x p).inf → (f (π • x) (π • p)).inf
  /-- an end has its names in `s`, `x` and `p` -/
  supp_ex : ∀ x p m o, (m, o) ∈ (f x p).ex → supp o ⊆ s ∪ (supp x ∪ supp p)
  /-- a dead end has its names in `s`, `x` and `p` -/
  supp_dead : ∀ x p d, d ∈ (f x p).dead → supp d ⊆ s ∪ (supp x ∪ supp p)

/-- The extension of a Kleisli map to the classes: at `νB. (x, p)` it is `f x p` under `B`, for the
representatives whose `B` is apart from a support of `f`. -/
def ext (f : X → P → NObs 𝔸 P L Y) (k : Res 𝔸 (X × P)) : NObs 𝔸 P L Y where
  ex := {e | ∃ s B x p, NSupp s f ∧ Disjoint B s ∧ k = Res.mk B (x, p) ∧ e ∈ (nuO B (f x p)).ex}
  dead := {d | ∃ s B x p, NSupp s f ∧ Disjoint B s ∧ k = Res.mk B (x, p) ∧
    d ∈ (nuO B (f x p)).dead}
  inf := ∃ s B x p, NSupp s f ∧ Disjoint B s ∧ k = Res.mk B (x, p) ∧ (f x p).inf

/-! ## The unit and the sequencing -/

/-- The unit: the one end `(x, p)`, with no name bound and no move. -/
def nret (x : X) (p : P) : NObs 𝔸 P L X := Obs.ret (Res.mk ∅ (x, p))

/-- Sequencing: an end `νB. (x, p')` of `s`, with `B` apart from the names of `f`, and then
`f x p'` under `B`. -/
def nbind (s : P → NObs 𝔸 P L X) (f : X → P → NObs 𝔸 P L Y) (p : P) : NObs 𝔸 P L Y :=
  Obs.bind (s p) (ext f)

end SSA.Seg
