module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlong.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongComm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Two actions in either order, along frames (notes/concurrent/theorems.md (A5))

`two a b f` is `let x = a; let y = b; ret (f x y)`.  A run of it beside an environment takes the
two steps in two frames, with moves of the environment between them, beside the part that `a`
leaves.  It is compared with a run that takes both steps in one frame:

* `refNom_two_delay`: if the part after `a` has no more room than the part before, the moves
  between the steps are moves before both, and both steps are taken in the frame of the
  second (the room shrinks: `inhale`, `new`).
* `refNom_two_advance`: if the part after `b` has no less room than the part after `a`, and `b`
  can be done where `a` was, both steps are taken in the frame of the first, and the moves
  between them are moves after both (the room grows: `exhale`, `new`).

In one frame the two orders are compared by `CommAt`, which is what the proof in one frame
uses (`exitsTo_two_comm`).  The actions are asked to keep the frame (`PersAct`) and not to fault
from the part alone.

The laws of `equations.md` 4.8 that are instances: `agreeNom_inhale_inhale`,
`agreeNom_exhale_exhale`, `agreeNom_new_comm` and its five forms.

Both are proved on what the trees show (`AShow`): beside what the runs that take the two steps
show, there is what the environment shows alone, before the first step and between the two
(`AShow.of_two`), which the other order shows beside a part with no less room.

`exhale-exhale` is stated from a part that has both of what is exhaled, which the proof in one
frame gets from the validity of the two sides.  Along frames it is false without it.  Let the
part be `q · h₀` with `q` in `𝓠` and nothing of `𝓟` in it, and let the environment have two
states, the first with the empty frame, the second with the frame `q`, and a move from the first
to the second.  The frame `q` is beside `h₀` and not beside `q · h₀`.  With `exhale 𝓠` first, the
thread gives `q` up, the environment moves, and the run covers the second state.  With
`exhale 𝓟` first, the thread has no step and the environment has no move: only the first state
is covered.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

/-- A part has room where a part that contains it has. -/
theorem room_of_join {W : Type*} [SepAlg W] {h p h' : W} (hj : Join h p h') (g : W) :
    (∃ w, Join h' g w) → ∃ w, Join h g w := by
  rintro ⟨w, hw⟩
  obtain ⟨hg, h1, -⟩ := join_assoc (join_comm hj) hw
  exact ⟨hg, h1⟩

/-- The part after a step that adds `p` to the state is the part before with `p`. -/
theorem join_part_of_add {W : Type*} [SepAlg W] {h g w p w' h' : W} (hj : Join h g w)
    (hp : Join w p w') (hj' : Join h' g w') : Join h p h' := by
  obtain ⟨hp', h1, h2⟩ := join_assoc (join_comm hj) hp
  rwa [join_cancel hj' (join_comm h2)]

/-- A name is a name of a pair that begins with it. -/
theorem singleton_subset_supp_pair {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type*}
    [Nominal 𝔸 W] (x : 𝔸) (w : W) : ({x} : Finset 𝔸) ⊆ supp (𝔸 := 𝔸) (x, w) := by
  rw [supp_prod, supp_name]
  exact Finset.subset_union_left

/-- A set apart from a name is apart from its support. -/
theorem disjoint_supp_name {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {B : Finset 𝔸} {x : 𝔸}
    (h : Disjoint {x} B) : Disjoint B (supp (𝔸 := 𝔸) x) := by
  rw [supp_name]
  exact h.symm

/-- Goals about sets of names that are apart, or within one another. -/
macro "fin_names" : tactic =>
  `(tactic| (simp only [Finset.disjoint_left, Finset.subset_iff, Finset.mem_union,
    Finset.notMem_empty] at *; grind))

namespace Machine

section General

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Z : Type u} [Nominal 𝔸 Z]

variable (M) in
/-- In the state `w`, a step of `a` and then a step of `b`, with names apart from `D`, are a step
of `b` and then a step of `a`, with the same names, the same results and the same last state. -/
def CommAt (a b : S.Act) (D : Finset 𝔸) (w : W) : Prop :=
  ∀ B x w' B' y w₂ Oa Ob, M.step a w = some Oa → Res.mk B (x, w') ∈ Oa → B ⊆ supp (x, w') →
    Disjoint B (D ∪ supp w ∪ supp a) → M.step b w' = some Ob → Res.mk B' (y, w₂) ∈ Ob →
    B' ⊆ supp (y, w₂) → Disjoint B' (D ∪ B ∪ supp x ∪ supp w ∪ supp w' ∪ supp b) →
    ∃ v Ob' Oa', M.step b w = some Ob' ∧ Res.mk B' (y, v) ∈ Ob' ∧ M.step a v = some Oa' ∧
      Res.mk B (x, w₂) ∈ Oa' ∧ Disjoint B (supp y) ∧ B ⊆ supp (x, w₂) ∧ B' ⊆ supp (y, v)

end General

end Machine

end SSA
