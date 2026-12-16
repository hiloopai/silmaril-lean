module

public import Silmaril.SSA.Krishnaswami.Par.Along.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/AlongNom.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Environments with names (lab-assertions-par.md 7.1, with the names)

`AgreeAlong` of `Par/Along.lean` compares two trees beside every environment and for every set of
known names.  That relation is not a congruence for `;`.  Two things go wrong, and both are
about names.

* The set of known names may miss a name of the tree.  Then `c ; d` may make that name anew
  where `c` may not.
* The names of the moves of an environment are fixed.  A tree that makes one name more than
  another, and forgets it, cannot go on beside moves that make that name.

So here an environment has names: the permutations act on its states, and a permutation that
fixes the known names commutes with its frames and its moves.  A thread of a pool is such an
environment (`threadEnv_named`).

* `Env.Named E G`: `E` has names, and those it has for good are in `G`.
* `AKnown E G c h q`: `G` has the names of the configuration `(c, h, q)` beside `E`.
* `AExits.smul`, `ARuns.smul`, `ADiv.smul`, `ACovers.smul`, `ADivAt.smul`, `AInfs.smul`: what a tree
  shows beside `E` is carried by a permutation that fixes `G`.
* `AExits.change`, `ARuns.change`, `ADiv.change`, `AInfs.change`, `AExits.rename`, `ARuns.rename`: a
  run does not depend on the names that are known and are not names of its first configuration.
* `AExitsTo.exact`: an outcome of a run beside `E` has a run to each of its representatives,
  with the names that the result forgets apart from any finite set.
* `AgreeNom s c c' h`: `c ≈_∥ c'` on `{h}`, beside the environments with names, from the states
  whose frame fits `h` (`Env.Fits`), when the names `s` are known.  `AgreeAlong` implies it
  (`AgreeAlong.agreeNom`).
* `AgreeAlong.refl`, `AgreeAlong.trans`: with `AgreeAlong.symm`, an equivalence.
* `AExit s c h x h'`: `(x, h')` is an exit of `c` from `h` beside some such environment.
* `par_congr_nom`: (A3) (a) for `AgreeNom`.

The names that are known, and the names of the trees:

* `AExits.transport`, `ARuns.transport`, `ADiv.transport`, `asys_transport`: a run is carried by a
  permutation to a run beside another environment, whose frames and moves are those of the first,
  carried.
* `Env.triv`: the environment that does nothing.  A run beside it is a run in one frame
  (`AExits.exits_triv`, `ExitsAv.along_triv`).
* `Env.twist E π`: `E` with its names seen through `π`.  It is an environment with names
  (`Env.Named.twist`).
* `Env.still E`: `E` standing still, with no move.  To diverge at a state is to diverge beside
  it (`aDiv_still_iff`, `ADivAt.of_still`); `ARuns.div`: steps and then a divergence.
* `RefNom s c c' h`: `c ⊑_∥ c'`, one half of `AgreeNom` (`agreeNom_iff`).
* `AgreeNom.forget`: the set of names known can be any that has the names of the two trees and of
  the part.  `AgreeNom.smul`: `≈_∥` is carried by every permutation.
* `AgreeNom.supp_ret`, `AgreeNom.exit_ret`, `AgreeNom.not_exit`, `AgreeNom.exits_ret`,
  `AgreeNom.not_exits`, `AgreeNom.exitsAv_ret`: a tree that agrees with `ret r` exits only at `r`,
  with its part, and the names of `r` are its names; a tree that agrees with `⊥` does not exit.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-- An environment with names.  The permutations act on its states; one that fixes `G`
commutes with the frame and the moves; and a move invents no name: the state after
it has the names of the state before and those the move makes. -/
structure Env.Named (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) : Prop where
  frame : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, E.frame (π • q) = π • E.frame q
  move : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q N acc q', E.move q N acc q' →
    E.move (π • q) (N.map π.toEmbedding) acc (π • q')
  made : ∀ (s : Finset 𝔸) q N acc q', G ⊆ s → Supports (↑s : Set 𝔸) q → E.move q N acc q' →
    Supports (↑(s ∪ N) : Set 𝔸) q'

namespace Env.Named

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G G' : Finset 𝔸}

omit [Infinite 𝔸] in
theorem mono (hN : E.Named G) (hG : G ⊆ G') : E.Named G' where
  frame := fun π hπ => hN.frame π fun a ha => hπ a (hG ha)
  move := fun π hπ => hN.move π fun a ha => hπ a (hG ha)
  made := fun s q N acc q' hs => hN.made s q N acc q' (hG.trans hs)

/-- The names of the frame of a state are names of the state. -/
theorem supp_frame (hN : E.Named G) {q : E.Q} (hq : Supports (↑G : Set 𝔸) q) :
    supp (E.frame q) ⊆ G :=
  supp_subset fun π hπ => by
    rw [← hN.frame π (fun a ha => hπ a (Finset.mem_coe.2 ha)), hq π hπ]

end Env.Named

/-- The names of a configuration beside `E` are in `G`: those that `E` has for good, those of
the tree, of the part and of the state of `E`. -/
structure AKnown {X : Type u} [Nominal 𝔸 X] (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q]
    (G : Finset 𝔸) (c : Tree S.R X) (h : W) (q : E.Q) : Prop where
  env : E.Named G
  tree : Supports (↑G : Set 𝔸) c
  part : supp h ⊆ G
  state : Supports (↑G : Set 𝔸) q

namespace AKnown

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}
  [MulAction (FinPerm 𝔸) E.Q] {G G' : Finset 𝔸} {c c' : Tree S.R X} {h h' w w' : W} {q q' : E.Q}
  {B N : Finset 𝔸}

theorem mono (k : AKnown E G c h q) (hG : G ⊆ G') : AKnown E G' c h q :=
  ⟨k.env.mono hG, k.tree.mono (Finset.coe_subset.2 hG), k.part.trans hG,
    k.state.mono (Finset.coe_subset.2 hG)⟩

end AKnown

/-! ## The environment that does nothing -/

variable (𝔸 W) in
/-- The environment that does nothing: one state, with the frame `emp`, and no move.  A run
beside it is a run in one frame. -/
def Env.triv : Env 𝔸 W where
  Q := PUnit
  frame _ := emp
  move _ _ _ _ := False

instance Env.trivAction : MulAction (FinPerm 𝔸) (Env.triv 𝔸 W).Q where
  smul _ q := q
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-! ## An environment seen through a permutation -/

/-- The environment `E` with its names seen through `π`: the frame is that of `E` carried back
by `π`, and a move that makes `N` is a move of `E` that makes the image of `N`.  A run of
`π • c` beside `E` is a run of `c` beside it. -/
def Env.twist (E : Env 𝔸 W) (π : FinPerm 𝔸) : Env 𝔸 W where
  Q := E.Q
  frame q := π⁻¹ • E.frame q
  move q N acc q' := E.move q (N.map π.toEmbedding) acc q'

/-- The action on the states of `E.twist π`: that of `E`, conjugated by `π`. -/
instance Env.twistAction (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (π : FinPerm 𝔸) :
    MulAction (FinPerm 𝔸) (E.twist π).Q where
  smul σ q := (π * σ * π⁻¹) • (show E.Q from q)
  one_smul q := by
    change (π * 1 * π⁻¹) • (show E.Q from q) = q
    rw [mul_one, mul_inv_cancel, one_smul]
  mul_smul σ τ q := by
    let z : E.Q := q
    change (π * (σ * τ) * π⁻¹) • z = (π * σ * π⁻¹) • ((π * τ * π⁻¹) • z)
    simp [← mul_smul, mul_assoc]

namespace Env

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {π : FinPerm 𝔸}

/-! ## An environment that stands still -/

/-- The environment `E`, standing still: its states and its frames, and no move. -/
def still (E : Env 𝔸 W) : Env 𝔸 W where
  Q := E.Q
  frame := E.frame
  move := fun _ _ _ _ => False

instance stillAction (E : Env 𝔸 W) [inst : MulAction (FinPerm 𝔸) E.Q] :
    MulAction (FinPerm 𝔸) E.still.Q := inst

end Env

namespace Machine

variable {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-! ## Agreement beside the environments with names -/

variable (M)

/-- `c ≈_∥ c'` on `{h}`, beside the environments with names, when the names `s` are known.  The
runs start at a state whose frame fits `h`.  The two trees show the same: the ends, the states
that a run comes to, the states at which a run diverges, and the infinite runs. -/
structure AgreeNom (s : Finset 𝔸) (c c' : Tree S.R X) (h : W) : Prop where
  /-- `E` -/
  exits : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
    E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
    ∀ (N : Finset 𝔸) (q'' : E.Q) (o : Res 𝔸 (X × W)),
      M.AExitsTo E D c h q N q'' o ↔ M.AExitsTo E D c' h q N q'' o
  /-- `A`, for a finite trace -/
  covers : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
    E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q → ∀ q' : E.Q,
      (M.ACovers E D c h q q' ↔ M.ACovers E D c' h q q')
  /-- `D` -/
  divAt : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
    E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q → ∀ q' : E.Q,
      (M.ADivAt E D c h q q' ↔ M.ADivAt E D c' h q q')
  /-- `A`, for an infinite trace -/
  infs : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
    E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
    (M.AInfs E D c h q ↔ M.AInfs E D c' h q)

/-- `(x, h')` is an exit of `c` from `h`, beside some environment with names, from a state
whose frame fits `h`, when the names `s` are known. -/
def AExit (s : Finset 𝔸) (c : Tree S.R X) (h : W) (x : X) (h' : W) : Prop :=
  ∃ (E : Env 𝔸 W) (_ : MulAction (FinPerm 𝔸) E.Q) (D : Finset 𝔸) (q : E.Q) (B N : Finset 𝔸)
    (q' : E.Q), s ⊆ D ∧ E.Named D ∧ Supports (↑D : Set 𝔸) q ∧ E.Fits h q ∧
      M.AExits E D c h q B N x h' q'

variable {M}

/-! ## Refinement, and the names that are known -/

variable (M) in
/-- `c ⊑_∥ c'` on `{h}`, beside the environments with names, when the names `s` are known: what
`c` shows, `c'` shows. -/
structure RefNom (s : Finset 𝔸) (c c' : Tree S.R X) (h : W) : Prop where
  /-- `E` -/
  exits : ∀ (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q), s ⊆ D →
    E.Named D → Supports (↑D : Set 𝔸) q → E.Fits h q →
    ∀ (N : Finset 𝔸) (q'' : E.Q) (o : Res 𝔸 (X × W)),
      M.AExitsTo E D c h q N q'' o → M.AExitsTo E D c' h q N q'' o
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

end Machine

end SSA
