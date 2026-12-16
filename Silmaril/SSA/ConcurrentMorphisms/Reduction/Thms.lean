module

public import Silmaril.SSA.ConcurrentMorphisms.Reduction.Defs
import Silmaril.Proofs.SSA.ConcurrentMorphisms.Reduction

/-! Replay environment moves and retain the names made by paired steps. -/

public section

namespace SSA.ConcurrentMorphisms

open Nom SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] {M : Machine 𝔸 S W} {N : Machine 𝔸 T W}
  {s D : Finset 𝔸} {c : Tree S.R X} {d : Tree T.R X} {h u : W}

/-- Use one rule whose subgoals are themselves reductions. -/
theorem Reduces.fold (r : Rule M N (Reduces M N) s c h d u) : Reduces M N s c h d u :=
  .intro r (fun _ _ _ _ _ k => k)

/-- All four observations of the concurrent model, including infinite marked
interaction. The exit statement uses the very same bound names. -/
theorem Reduces.replay (r : Reduces M N s c h d u) {E : Env 𝔸 W} {q : E.Q} {ob : AOb 𝔸 W E.Q X}
    (inc : s ⊆ D) (fit : E.Fits h q) (seen : M.AShow E D c h q ob) : N.AShow E D d u q ob :=
  Proofs.replay r inc fit seen

variable {b : Tree S.R X}

/-- Krishnaswami's refinement beside every named environment. -/
theorem Reduces.refNom (r : Reduces M M s c h b h) : M.RefNom s c b h :=
  refNom_of_show fun _ _ _ _ inc _ _ fit ob seen => ⟨ob, r.replay inc fit seen, rfl⟩

theorem Reduces.agreeNom (r : Reduces M M s c h b h) (t : Reduces M M s b h c h) :
    M.AgreeNom s c b h :=
  agreeNom_iff.mpr ⟨r.refNom, t.refNom⟩

end SSA.ConcurrentMorphisms
