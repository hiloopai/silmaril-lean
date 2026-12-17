module

import Silmaril.SSA.KrishnaswamiCurrent.Thms

/-!
Find the first pool step violating the name condition when a probe after
a chain of takes gives a known name outside the support. Neel Krishnaswami’s
chain theorem rules out an entirely dark run. See NOTICES/KrishnaswamiSSA.
-/

namespace SSA.V77bedd6d.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp sdSys TakesPool)
open _root_.SSA.V79f482db.SC.Pool (StepDark sdDark TakeChain)
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W Fml X : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {L : SSA.Pool.Env 𝔸 W Fml X} {u : 𝔸}

private theorem firstChange
    {a b : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : (sdSys M sem L).Reach a b) :
    (sdDark M sem L u).Reach a b ∨
      ∃ v w, (sdDark M sem L u).Reach a v ∧ (sdSys M sem L).step v w ∧
        ¬ StepDark u v w ∧ (sdSys M sem L).Reach w b := by
  induction h with
  | refl => exact .inl (.refl a)
  | @tail v w _ tr ih =>
    rcases ih with dark | ⟨i, j, pre, change, lit, post⟩
    · rcases tr with step | move
      · by_cases ok : StepDark u v w
        · exact .inl (dark.tail (.inl ⟨step, ok⟩))
        · exact .inr ⟨v, w, dark, step, ok, .refl w⟩
      · exact .inl (dark.tail (.inr move))
    · exact .inr ⟨i, j, pre, change, lit, post.tail tr⟩

/-- Before the probes, a pool step changed an entry on the observer's
side whose old part named `u`. Earlier pool steps satisfied `StepDark u`.
Moves of the observer are unrestricted throughout the prefix. -/
private theorem changedBeforeProbes
    [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X]
    {own : W → Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} [MulAction (FinPerm 𝔸) L.Q]
    {D₀ D D₁ s PL PT PL₂ PT₂ : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p g₂ g₃ : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {q q₁ : L.Q}
    {σ₁ σ₂ σ₃ : Cfg 𝔸 S W Fml X} {lb : MvLbl 𝔸 W Fml X}
    (laws : PEHyp M sem own) (order : LeR M sem Sp D₀ c c' p) (sub : D₀ ⊆ D)
    (start : Start L D T t p o q) (stop : StopOk sem Sp o)
    (fits : Fits sem (Cfg.one T t c p o) (L.part q))
    (tree : Supports (↑s : Set 𝔸) c') (part : supp (𝔸 := 𝔸) p ⊆ s) (tid : t ∈ s)
    (token : supp (𝔸 := 𝔸) o ⊆ s) (known : u ∈ D) (outside : u ∉ s)
    (run : (sdSys M sem L).Reach ((D, Cfg.one T t c p o, q), ∅, ∅) ((D₁, σ₁, q₁), PL, PT))
    (chain : TakeChain sem σ₁ (L.part q₁) PL PT σ₂ g₂ PL₂ PT₂)
    (mv : Move sem σ₂ g₂ lb σ₃ g₃) (fit : Fits sem σ₃ g₃) (take : TakesPool PL₂ PT₂ lb)
    (given : u ∈ lb.given) :
    ∃ v w, (sdDark M sem L u).Reach ((D, Cfg.one T t c p o, q), ∅, ∅) v ∧
      (sdSys M sem L).step v w ∧ (sdSys M sem L).Reach w ((D₁, σ₁, q₁), PL, PT) ∧
      ((∃ a, a ∉ v.2.1 ∧ w.1.2.1.lk.val a ≠ v.1.2.1.lk.val a ∧
          ∃ e, v.1.2.1.lk.val a = some e ∧ u ∈ supp (𝔸 := 𝔸) e.2.part) ∨
       (∃ a, a ∉ v.2.2 ∧ w.1.2.1.th.val a ≠ v.1.2.1.th.val a ∧
          ∃ e, v.1.2.1.th.val a = some e ∧ u ∈ supp (𝔸 := 𝔸) e.2.part)) := by
  rcases firstChange (u := u) run with dark | witness
  · exact False.elim (givenChainOk laws L D₀ D c c' p T t o q s u D₁ σ₁ σ₂ σ₃ q₁ g₂ g₃
      PL PT PL₂ PT₂ lb order sub start stop fits tree part tid token known outside
      dark chain mv fit take given)
  · obtain ⟨v, w, pre, step, changed, post⟩ := witness
    refine ⟨v, w, pre, step, post, ?_⟩
    rw [StepDark, not_and_or] at changed
    push Not at changed
    exact changed

#print axioms changedBeforeProbes

end SSA.V77bedd6d.SC.Pool
