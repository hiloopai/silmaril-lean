module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongComm.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.GhostAlongNew

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongNew.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `new` is an `inhale` of nothing at a name, along frames (notes/concurrent/theorems.md (A5))

* `refNom_op_map`: one step and a function of its result are refined by another step with the
  same effect and a function of its result, when the two functions give the same.
* `agreeNom_new_inhale`: `new-inhale` of `equations.md` 4.8.  At the machine, the rule needs a
  map `ι` from the names to the sort of the `inhale`; it is asked to be equivariant and onto.
  The names of `ι l` are among `{l}`, since `ι` is equivariant.  If the name of `ι l` is `l`, the
  two steps make the same name.  If not, no `ι l` has a name, the sort has one element, and each
  side agrees with `ret` of it: the name that `new` makes is not used.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

section General

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

/-- One step and a function of its result, refined by another step with the same effect. -/
theorem refNom_op_map {a a' : S.Act} {φ : S.R a → X} {φ' : S.R a' → X} {s : Finset 𝔸} {h : W}
    (hφ' : FunSupports (↑s : Set 𝔸) (fun x' : S.R a' => (Tree.ret (φ' x') : Tree S.R X)))
    (H : ∀ g w B x w' h', Join h g w → M.Step (Tree.op a) w B (Tree.ret x) w' → Join h' g w' →
      ∃ x', M.Step (Tree.op a') w B (Tree.ret x') w' ∧ φ' x' = φ x) :
    M.RefNom s (Tree.bind (Tree.op a) fun x => (Tree.ret (φ x) : Tree S.R X))
      (Tree.bind (Tree.op a') fun x' => Tree.ret (φ' x')) h :=
  proof_refNom_op_map hφ' H

end General

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

/-- `new-inhale` (`equations.md` 4.8), along frames: `new` is an `inhale` of nothing at a
name. -/
theorem agreeNom_new_inhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {ι : 𝔸 → El s}
    (hι : ∀ (π : FinPerm 𝔸) l, π • ι l = ι (π • l))
    (hsurj : Function.Surjective ι) {𝓔 : Fam 𝔸 (El s) W}
    (h𝓔 : ∀ a, 𝓔.sat a = {(SepAlg.emp : W)}) (n : Finset 𝔸) (h : W) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun l => Tree.ret (ι l)) (inhaleT S₀ s 𝓔) h :=
  proof_agreeNom_new_inhale hW1 hι hsurj h𝓔 n h

end Ghost

end Machine

end SSA
