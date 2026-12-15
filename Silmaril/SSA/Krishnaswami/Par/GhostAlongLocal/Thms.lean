module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongComm.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.GhostAlongLocal

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongLocal.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `commute` for two local actions, along frames (notes/concurrent/theorems.md (A5))

Two actions that are local (`LocalAct`, (I9)), from a part that has two separate parts from
which they do not fault, in either order.

* `commAt_local`: in one frame.  Each action is moved to the frame that the other leaves.
* `agreeNom_commute_local`: along frames, by `refNom_two_advance`, for actions that do not
  block.

A local action leaves a part that has room beside every frame that the part before it was
beside and that does not have the names it makes; so the second action is taken where the
first was, and the moves between them are moves after both.

Neither action may block.  If `b` has no step after `a`, the left side does `a` and waits beside
the part that `a` leaves; the right side waits beside the first part, and the environment has
less room there if `a` gives a part up.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Z : Type u} [Nominal 𝔸 Z] {a b : S.Act}

/-- The part after a step of a local action, in a frame, of a part that has a part from which
the action does not fault: the rest is kept. -/
theorem LocalAct.part_after (ha : M.LocalAct a) {h_a k h g w w' h' : W} {B : Finset 𝔸}
    {x : S.R a} (h0 : M.step a h_a ≠ none) (hk : Join h_a k h) (hj : Join h g w)
    (hs : M.Step (Tree.op a) w B (Tree.ret x) w') (hj' : Join h' g w') :
    ∃ h_a', Join h_a' k h' :=
  LocalAct.proof_part_after ha h0 hk hj hs hj'

/-- Two local actions on separate parts, in one state, in either order. -/
theorem commAt_local (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (ha : M.LocalAct a)
    (hb : M.LocalAct b) {h_a h_b hab R w : W} (h0a : M.step a h_a ≠ none)
    (h0b : M.step b h_b ≠ none) (jab : Join h_a h_b hab) (jR : Join hab R w) {D : Finset 𝔸}
    (hbD : supp b ⊆ D) : M.CommAt a b D w :=
  proof_commAt_local hI hW ha hb h0a h0b jab jR hbD

variable {f : S.R a → S.R b → Z}

/-- Two local actions on separate parts, that do not block: one order is refined by the
other. -/
theorem refNom_commute_local (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {s : Finset 𝔸}
    {h h_a h_b hab r : W} (hsa : supp a ⊆ s) (hsb : supp b ⊆ s) (hh : supp h ⊆ s)
    (ha : M.LocalAct a) (hb : M.LocalAct b) (h0a : M.step a h_a ≠ none)
    (h0b : M.step b h_b ≠ none) (jab : Join h_a h_b hab) (jr : Join hab r h)
    (hnb : ∀ w O, M.step b w = some O → O.Nonempty) :
    M.RefNom s (two a b f) (two b a fun y x => f x y) h :=
  proof_refNom_commute_local hE hI hW hf hsa hsb hh ha hb h0a h0b jab jr hnb

/-- `commute` (`equations.md` 4.7), along frames, for two local actions that do not block,
from a part that has two separate parts from which they do not fault. -/
theorem agreeNom_commute_local (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {s : Finset 𝔸}
    {h h_a h_b hab r : W} (hsa : supp a ⊆ s) (hsb : supp b ⊆ s) (hh : supp h ⊆ s)
    (ha : M.LocalAct a) (hb : M.LocalAct b) (h0a : M.step a h_a ≠ none)
    (h0b : M.step b h_b ≠ none) (jab : Join h_a h_b hab) (jr : Join hab r h)
    (hna : ∀ w O, M.step a w = some O → O.Nonempty)
    (hnb : ∀ w O, M.step b w = some O → O.Nonempty) :
    M.AgreeNom s (two a b f) (two b a fun y x => f x y) h :=
  agreeNom_iff.2 ⟨refNom_commute_local hE hI hW hf hsa hsb hh ha hb h0a h0b jab jr hnb,
    refNom_commute_local hE hI hW (f := fun y x => f x y) (fun π y x => hf π x y) hsb hsa hh hb
      ha h0b h0a (join_comm jab) jr hna⟩

end Machine

end SSA
