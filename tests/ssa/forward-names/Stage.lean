module

import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyS4Inv.Defs

/-! Independent comparisons of Neel Krishnaswami's stage clauses at 96c4f21a. -/

namespace SSA.ForwardNames

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V79f482db.SC.Pool (GivenChainOk StageOk)
open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp)
open _root_.SSA.SC.Pool (Rd Colours Rounds)
open _root_.SSA.V79f482db.SC.Pool (sdDark)
open _root_.SSA.Vc314fd3e.SC.Pool (sdSys)
open _root_.SSA.Vcf4d4394.SC.Pool
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 A] [Nominal 𝔸 A'] (M : Machine 𝔸 S W)
  (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
  [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop)
  (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
  (τ : A → A') (Jr : Y ⊕ A → Part 𝔸 W Fml → Prop) (t : 𝔸)

omit [Nominal 𝔸 A] in
theorem notGiven_iff (e : Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q))
    (O : OLRd M sem E G F c τ Jr) (n : 𝔸) :
    V96c4f21a.SC.Pool.NotGiven M sem G F c c' τ Jr t e O n ↔
      Vcf4d4394.SC.Pool.NotGiven M sem G F c c' τ Jr t e O n ∧ n ∈ e.1.D := by
  constructor
  · rintro ⟨s, hc, hp, ht, ho, hn, hD, hr⟩
    exact ⟨⟨s, hc, hp, ht, ho, hn, hr⟩, hD⟩
  · rintro ⟨h, hD⟩
    fail_if_success exact h
    obtain ⟨s, hc, hp, ht, ho, hn, hr⟩ := h
    exact ⟨s, hc, hp, ht, ho, hn, hD, hr⟩

variable (own : W → Finset 𝔸)
  (Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop)
  (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (sd : Finset 𝔸) (ot : Option Fml)
  (u₀ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q)
  (Ls : List (Rd 𝔸 S W Fml Y A (LibSt 𝔸 S W Fml Y E.Q) × OLRd M sem E G F c τ Jr))
  (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸))
  (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
  (r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q)
  (l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q)

theorem headOfLaterRound
    (h : V96c4f21a.SC.Pool.S4At M sem E own G Rs F Jr J c c' τ sd t ot u₀ Ls θ pre x r l)
    (later : Ls.tail ≠ []) : ∃ p ∈ Ls.head?, r = p.1.2 := by
  fail_if_success exact h.head
  obtain ⟨p, hp, he | ⟨ht, _⟩⟩ := h.head
  · exact ⟨p, hp, he⟩
  · exact (later ht).elim

end SSA.ForwardNames
