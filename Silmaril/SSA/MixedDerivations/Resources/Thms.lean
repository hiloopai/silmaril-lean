module

public import Silmaril.SSA.MixedDerivations.Parts.Thms
import Silmaril.Proofs.SSA.MixedDerivations.Resources

public section
namespace Silmaril.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg Silmaril.SSA.MixedSafety
open scoped ProdAlg

variable {𝔸 F L : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [Nominal 𝔸 L]
  {a b p : Atomic.APart 𝔸 F L} {V : RA.View 𝔸} {D : Finset 𝔸} {o : Obs}
  {A B : Set (LPart 𝔸 (State 𝔸 F) L)}

/-- Take the left part of a separating conjunction, keeping the
obligation on the right. Used for handle and lock transfer. -/
theorem take_left (hk : Known D V p) (h : (project p, o) ∈ star A B)
    (ha : ∀ q ∈ A, q.2 = Obs.none) :
    ∃ a b, Join a b p ∧ Known D V a ∧ Known D V b ∧
      (project a, Obs.none) ∈ A ∧ (project b, o) ∈ B :=
  Proofs.SSA.MixedDerivations.take_left hk h ha

theorem give_left (hj : Join b a p) (ha : (project a, Obs.none) ∈ A)
    (hb : (project b, o) ∈ B) : (project p, o) ∈ star A B :=
  ⟨_, _, ha, hb, join_comm (project_join hj), Obs.join_none_left o⟩

theorem known_token {t : Tok 𝔸 L} (hk : Known D V a)
    (hs : supp (𝔸 := 𝔸) ((emp, t) : Atomic.APart 𝔸 F L) ⊆ D)
    (hj : Join a (emp, t) p) : Known D V p :=
  (known_join hj).mpr ⟨hk, current_emp V, hk.2.1, hs⟩

theorem project_token (t : Tok 𝔸 L) : project ((emp, t) : Atomic.APart 𝔸 F L) = (emp, t) :=
  rfl

theorem switch_cell {i : 𝔸} {c : LCell L} (hk : Known D V (cell (Atomic.CMem 𝔸 F) i c))
    (b : Bool) : Known D V (cell (Atomic.CMem 𝔸 F) i (c.setHeld b)) := by
  refine ⟨hk.1, hk.2.1, ?_⟩
  simpa only [supp_cell, LCell.setHeld] using hk.2.2

end Silmaril.SSA.MixedDerivations
