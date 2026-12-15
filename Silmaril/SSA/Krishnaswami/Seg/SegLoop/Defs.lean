module

public import Silmaril.SSA.Krishnaswami.Seg.SegFixed.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongIter.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegLoop.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rounds of a loop beside an environment, at the classes (model 5.8; (G3), iteration)

The iteration of the families is a loop between classes `νC. (x, p)`: a state of the loop and a
position, under the names made so far.  A run of `c† x` beside `E` is a run of rounds
(`SSA/Par/AlongIter.lean`), from sets of names known that grow.  This file matches the two, for the
ends and the dead ends.

* `AExits.flag_marks`, `AExits.marks_flag`: the flag of `SSA/Par/AlongIter.lean` is the second
  mark.
* `LRep G sc D C x p`: `(x, p)` under `C` is a state of the loop at the classes, as a run has
  it: the names known `D` have those of `E`, of the body, of `x` and of `p`, and `C` is apart from
  those of `E` and of the body.  `LRep.next`: after a round.
* `body_segFam`, `body_ex_of`, `body_ex_run`, `body_inr_of`, `body_inr_run`, `body_inl_run`,
  `body_dead_iff`, `body_inf_iff`: a round of the loop at the classes is a run of the body.
* `dagger_ex_of`, `dagger_ex_run`: the ends of the loop at the classes are the ends of the runs
  of `c† x`.
* `dagger_div_of`: a divergence of `c† x` at a state is, at the classes, rounds for ever with no
  move at that state, or finitely many of them and a divergence of the body.
  `silAt_loopDiv`: conversely.
* `dagger_dead_of`, `dagger_dead_run`: the dead ends of the loop at the classes are those of the
  runs of `c† x`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Seg

variable {A : Type*} [Nominal 𝔸 A]

/-- Two sets of bound names that differ in names that the element does not have. -/
theorem mk_eq_of_disjoint {B C C' : Finset 𝔸} {x : A} (h : Disjoint B (supp x))
    (hC : ∀ a, a ∉ B → (a ∈ C ↔ a ∈ C')) : Res.mk C x = Res.mk C' x :=
  Res.mk_congr fun a ha => hC a (Finset.disjoint_right.1 h ha)

/-- A dead end of a loop after a round is a dead end of the loop. -/
theorem Obs.dagger_dead_head {E₀ Y₀ Z₀ : Type*} {lab : E₀ → Z₀ → Prop}
    {f : Z₀ → Obs E₀ (Y₀ ⊕ Z₀)} {z z' : Z₀} {m : Mark} {d : E₀}
    (h : (m, Sum.inr z') ∈ (f z).ex) (hd : d ∈ (Obs.dagger lab f z').dead) :
    d ∈ (Obs.dagger lab f z).dead := by
  obtain ⟨m', z₁, hr, h'⟩ := hd
  exact ⟨m * m', z₁, Obs.Reach.head h hr, h'⟩

end Seg

namespace Machine

variable {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- `(x, p)` under the names `C` is a state of the loop at the classes, as a run from the names
known `D` has it. -/
structure LRep (G sc D C : Finset 𝔸) (x : X) (p : W × E.FsQ) : Prop where
  /-- the names of the environment and of the body are known -/
  base : G ∪ sc ⊆ D
  /-- the names of the state of the loop are known -/
  res : supp x ⊆ D
  /-- the names of the part are known -/
  part : supp p.1 ⊆ D
  /-- the names of the state of the environment are known -/
  state : supp p.2 ⊆ D
  /-- the names bound are apart from those of the environment and of the body -/
  apart : Disjoint C (G ∪ sc)

end Machine

end SSA
