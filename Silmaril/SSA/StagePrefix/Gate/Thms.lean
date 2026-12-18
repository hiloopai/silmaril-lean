module

public import Silmaril.SSA.StagePrefix.Gate.Defs
import Silmaril.Proofs.SSA.StagePrefix.Gate

/-! Independent proofs for the loop stage proposed by Neel Krishnaswami
in *ssa-v2*, §4.15. See `docs/ssa/ssa-v2/comparisons/stage-prefix.md`. -/

public section

universe u

namespace SSA.Pool.StagePrefix

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

variable {H : SSA.Pool.Env 𝔸 W Fml (Y ⊕ A)} {ok : H.Q → Prop}
  {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × H.Q} {b acc : Bool}

omit [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- Surviving feedback keys characterize the labels allowed at a shut gate with no exception. -/
theorem keeps_iff {σ ρ : Cfg 𝔸 S W Fml (Y ⊕ A)} {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml (Y ⊕ A)} (h : Move sem σ g l ρ g') :
    KeepsFeedback σ ρ ↔ ∀ t a p tk, l ≠ .cont t (.inr a) p tk :=
  Proofs.keeps_iff h

/-- The gate tests the old flag. Even a marked collection of feedback
cannot set its own permission. Exits do not need permission. -/
theorem gate_move_iff :
    (sys M sem (H.gate ok)).move (flagged u b) acc (flagged v (b || acc)) ↔
    (sys M sem H).move u acc v ∧ (b = true ∨ ok u.2.2 ∨ KeepsFeedback u.2.1 v.2.1) :=
  Proofs.gate_move_iff

/-- A matched move and its entire unmarked tail pass the gate if it
was open or no pending feedback key is lost over the block. -/
theorem gate_block (m : (sys M sem H).move u acc v)
    (rest : Relation.ReflTransGen (fun x y => (sys M sem H).move x false y) v w)
    (allow : b = true ∨ KeepsFeedback u.2.1 w.2.1) :
    (sys M sem (H.gate ok)).move (flagged u b) acc (flagged v (b || acc)) ∧
    Relation.ReflTransGen (fun x y => (sys M sem (H.gate ok)).move x false y)
      (flagged v (b || acc)) (flagged w (b || acc)) :=
  Proofs.gate_block m rest allow

end SSA.Pool.StagePrefix
