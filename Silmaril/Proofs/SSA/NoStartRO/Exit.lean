module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow.Thms
public import Silmaril.Proofs.SSA.NoStartRO.Step

/-! A prefix replacement may change the entire program but preserves
the part, both posts and the level test in the principal-thread induction. -/

public section

universe u
namespace SSA.NoStartRO.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m : WithTop ℕ} {O : Finset ℕ} {Q : PostT A W F X} {Sp : PostP A W F}

theorem hereditary_exit (low : ∀ B, ¬ Below (lvl B) m O) (res : Reserved sem p)
    (total : SC.Pool.TotCl M sem lvl Q Sp D c p m O) :
    ∃ E, D ⊆ E ∧ ((Q O E).Nonempty ∨ (Sp O E).Nonempty) := by
  refine SC.Pool.TotCl.induction (P := fun Q Sp D _ p m O =>
    (∀ B, ¬ Below (lvl B) m O) → Reserved sem p →
      ∃ E, D ⊆ E ∧ ((Q O E).Nonempty ∨ (Sp O E).Nonempty))
    (fun _ _ _ _ _ _ _ _ h => step h) ?_ total low res
  intro Q Sp D c p m O _ below low res
  obtain ⟨_, _, _, _, _, _, _, sub, _, _, _, ih⟩ := below
  obtain ⟨E, le, post⟩ := ih low res
  exact ⟨E, sub.trans le, post⟩

end SSA.NoStartRO.Proofs
