module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotBelow.Thms

/-! Independent comparisons of Neel Krishnaswami's two hereditary SC semantics. -/

public section

universe u

namespace SSA.StartedTotal.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

theorem stage_of_legacy {α : Ordinal.{u}} (hs : SC.Pool.TotClO M sem lvl α Q Sp D c p m O) :
    V5f8fd950.SC.Pool.TotClO M sem lvl α Q Sp D c p m O := by
  induction α using WellFoundedLT.induction generalizing Q Sp D c p m O with
  | _ α ih =>
    obtain ⟨hv, β, lt, cases⟩ := SC.Pool.totClO_iff.mp hs
    refine V5f8fd950.SC.Pool.totClO_iff.mpr ⟨hv, fun _ => ⟨β, lt, ?_⟩⟩
    exact cases.imp (fun h => h.mono fun _ _ _ _ _ _ _ k => ih β lt k)
      (fun h => h.mono fun _ _ _ _ _ _ _ k => ih β lt k)

theorem stage_zero_iff :
    V5f8fd950.SC.Pool.TotClO M sem lvl 0 Q Sp D c p m O ↔
      ¬ HasStart S X sem D p ∧ Supports (↑D : Set 𝔸) c := by
  rw [V5f8fd950.SC.Pool.totClO_iff]
  constructor
  · rintro ⟨v, h⟩
    refine ⟨fun start => ?_, v.sup⟩
    obtain ⟨β, lt, _⟩ := h start
    exact not_lt_of_ge zero_le lt
  · rintro ⟨none, sup⟩
    exact ⟨ValidRuns.of_not_hasStart none sup, fun start => (none start).elim⟩

end SSA.StartedTotal.Proofs
