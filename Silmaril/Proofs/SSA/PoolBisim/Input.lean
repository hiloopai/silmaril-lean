module

public import Silmaril.Proofs.SSA.PoolBisim.Core

/-!
# Giving genuine runs a progress budget

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.

Input runs for the first-segment pool bridge. Neel Krishnaswami's finite
pool runs provide a budget for each interval ending in a mark or a halt.
The budget is chosen anew after each mark.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs

open Nom SepAlg Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {K : Finset 𝔸}

section Budget

private abbrev State (S : ActSig.{u}) (E : Pool.Env 𝔸 W Fml X) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

private def budget (s : State S E) (n : Nat) : Pos S E := (s.2.1, s.2.2, n)

private def Ready (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (K : Finset 𝔸)
    (s : State S E) : Prop :=
  K ⊆ s.1 ∧ Known E s.1 s.2.1 s.2.2 ∧
    (Good M sem s.1 s.2.1 (E.part s.2.2) ∨ LocalEnabled M)

variable {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

private theorem Ready.reach (h : Ready M sem E K s) (hW : NomSepAlg.W1 𝔸 W)
    (hr : (sys M sem E).Reach s s') : Ready M sem E K s' := by
  refine ⟨?_, Known.reach hW hr h.2.1, h.2.2.imp_left (Good.reach hr)⟩
  induction hr with
  | refl => exact h.1
  | tail _ ht ih =>
    rcases ht with hs | ⟨_, hm⟩
    · cases hs
      exact (ih.trans Finset.subset_union_left).trans Finset.subset_union_left
    · cases hm
      exact (ih.trans Finset.subset_union_left).trans Finset.subset_union_left

private theorem Ready.step (h : Ready M sem E K s) (hs : (sys M sem E).step s s') (m : Nat) :
    ∃ n, (F s.2.2 → n = m) ∧ (game M sem E F K).step (budget s n) (budget s' m) := by
  cases hs with
  | @mk D σ τ q t B N z hfit hstep hd =>
    have fresh : Fresh E K σ q B := ⟨D, h.1, h.2.1, hd.mono_right Finset.subset_union_left⟩
    by_cases he : σ.AtEnd t
    · obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.1 hstep.mem_pool
      have turn (n : Nat) (hn : F q ∨ m < n) : Turn M sem E F K σ q n t B τ m := by
        have bd : Bound K ∅ c c p := fun _ _ hc _ => hc.mono (Finset.coe_subset.2 Finset.subset_union_left)
        have hs' : Step M sem (σ.setThr t c p) (E.part q) t B N τ := by
          rwa [Cfg.setThr_self ht]
        simpa only [Finset.union_empty] using Turn.head ht he hn .refl bd hs'
      by_cases halt : F q
      · exact ⟨m, fun _ => rfl, t, B, ⟨z, hfit⟩, fresh, turn m (.inl halt), rfl⟩
      · exact ⟨m + 1, fun hh => (halt hh).elim, t, B, ⟨z, hfit⟩, fresh,
          turn _ (.inr (Nat.lt_succ_self m)), rfl⟩
    · have ok : BaseOK M σ t := by
        intro k v κ p ht
        rcases h.2.2 with hg | hf
        · exact ((hg.safe t _ p ht).unfold.base k v κ rfl emp p.1 (join_emp p.1)).1
        · exact LocalEnabled.baseOK hf hstep h.2.1.pool (hd.mono_right Finset.subset_union_left) _ _ _ _ ht
      exact ⟨m, fun _ => rfl, t, B, ⟨z, hfit⟩, fresh, .base he ok hstep, rfl⟩

private theorem Ready.move {a : Bool} (h : Ready M sem E K s)
    (hm : (sys M sem E).move s a s') {n m : Nat} (hn : a = true ∨ m = n) :
    (game M sem E F K).move (budget s n) a (budget s' m) := by
  cases hm with
  | mk hf he hm hf' hd =>
    exact ⟨_, _, _, ⟨_, hf⟩, ⟨_, h.1, h.2.1, hd.mono_right Finset.subset_union_left⟩, he, hm, hf', hn⟩

/-- Any finite run can leave the requested budget at its end. -/
private theorem Ready.run (h : Ready M sem E K s) (hW : NomSepAlg.W1 𝔸 W)
    (hr : (sys M sem E).Reach s s') (m : Nat) :
    ∃ n, (game M sem E F K).Reach (budget s n) (budget s' m) := by
  induction hr generalizing m with
  | refl => exact ⟨m, Sys.Reach.refl _⟩
  | tail hr ht ih =>
    have hr' := h.reach hW hr
    rcases ht with hs | ⟨a, hm⟩
    · obtain ⟨i, -, hs'⟩ := hr'.step (F := F) hs m
      obtain ⟨n, hn⟩ := ih i
      exact ⟨n, hn.trans (Sys.Reach.step hs')⟩
    · obtain ⟨n, hn⟩ := ih m
      exact ⟨n, hn.trans (Sys.Reach.move (hr'.move hm (.inr rfl)))⟩

/-- Once halted, arbitrarily many internal steps can use budget zero. -/
private theorem Ready.div (h : Ready M sem E K s) (hW : NomSepAlg.W1 𝔸 W)
    (halt : F s.2.2) (hd : (sys M sem E).Div s) :
    (game M sem E F K).Div (budget s 0) := by
  refine ⟨fun x => ∃ u, Ready M sem E K u ∧ F u.2.2 ∧ (sys M sem E).Div u ∧ x = budget u 0,
    ⟨s, h, halt, hd, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, hF, hd, rfl⟩
  rcases hd.unfold with hb | ⟨v, hs, hd'⟩
  · exact .inl hb
  · obtain ⟨n, hn, hs'⟩ := hu.step (F := F) hs 0
    rw [hn hF] at hs'
    have hF' : F v.2.2 := by cases hs; exact hF
    exact .inr ⟨budget v 0, hs', v, hu.reach hW (Sys.Reach.step hs), hF', hd', rfl⟩

/-- The budget only has to cover the finite prefix up to the next marked move. -/
private theorem Ready.inf (h : Ready M sem E K s) (hW : NomSepAlg.W1 𝔸 W)
    (hi : (sys M sem E).Inf s) : ∃ n, (game M sem E F K).Inf (budget s n) := by
  let I : Pos S E → Prop := fun x => ∃ u v, (game M sem E F K).Reach x (budget u 0) ∧
    Ready M sem E K u ∧ (sys M sem E).move u true v ∧ (sys M sem E).Inf v
  have next (w : State S E) (hw : Ready M sem E K w) (hi : (sys M sem E).Inf w) :
      ∃ n, I (budget w n) := by
    obtain ⟨u, v, hr, hm, hi'⟩ := hi.unfold
    obtain ⟨n, hn⟩ := hw.run (F := F) hW hr 0
    exact ⟨n, u, v, hn, hw.reach hW hr, hm, hi'⟩
  obtain ⟨n, hn⟩ := next s h hi
  refine ⟨n, I, hn, ?_⟩
  rintro x ⟨u, v, hr, hu, hm, hi'⟩
  obtain ⟨m, hm'⟩ := next v (hu.reach hW (Sys.Reach.move hm)) hi'
  exact ⟨budget u 0, budget v m, hr, hu.move hm (.inl rfl), hm'⟩

end Budget

variable {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {D : Finset 𝔸}

/-- Any observation reached by a finite pool run has a budgeted witness. -/
theorem finish_of_reach (hW : NomSepAlg.W1 𝔸 W) (hD : K ⊆ D) (hK : Known E D σ q)
    (hG : Good M sem D σ (E.part q) ∨ LocalEnabled M)
    {Z : Cfg 𝔸 S W Fml X → E.Q → Prop} {y : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach (D, σ, q) y) (hZ : Z y.2.1 y.2.2) :
    ∃ n, Finish M sem E K Z (σ, q, n) := by
  have start : Ready M sem E K (D, σ, q) := ⟨hD, hK, hG⟩
  obtain ⟨n, hr'⟩ := start.run (F := fun _ => False) hW hr 0
  exact ⟨n, K, budget y 0, subset_rfl, hr', hZ⟩

/-- A genuine infinite run, or a halt with internal divergence, supplies a
budgeted witness without using any edits. -/
theorem possible_of_run (law : Laws M sem E F K) (hD : K ⊆ D) (hK : Known E D σ q)
    (hG : Good M sem D σ (E.part q) ∨ LocalEnabled M)
    (h : (sys M sem E).Inf (D, σ, q) ∨
      ∃ y, (sys M sem E).Reach (D, σ, q) y ∧ F y.2.2 ∧ (sys M sem E).Div y) :
    ∃ n, Possible M sem E F K (σ, q, n) := by
  have start : Ready M sem E K (D, σ, q) := ⟨hD, hK, hG⟩
  rcases h with hi | ⟨y, hr, hF, hd⟩
  · obtain ⟨n, hi'⟩ := start.inf (F := F) law.world hi
    exact ⟨n, K, subset_rfl, .inl hi'⟩
  · obtain ⟨n, hr'⟩ := start.run (F := F) law.world hr 0
    have hd' := (start.reach law.world hr).div law.world hF hd
    exact ⟨n, K, subset_rfl, .inr ⟨budget y 0, hr', hF, hd'⟩⟩

/-- Recover both infinite observations. For divergence the environment may
halt at the orbit of the desired state, as in Krishnaswami's `LeS.replace`. -/
theorem transfer_inf (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (hK' : Known E D τ q)
    (hG : Good M sem D σ (E.part q) ∨ LocalEnabled M)
    (out : ∀ (E' : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E'.Q] (F : E'.Q → Prop) (r : E'.Q),
      Laws M sem E' F D → E'.part r = E.part q → Known E' D σ r → Known E' D τ r →
      (∃ n, Possible M sem E' F D (σ, r, n)) →
      (sys M sem E').Inf (D, τ, r) ∨
        ∃ y, (sys M sem E').Reach (D, τ, r) y ∧ F y.2.2 ∧ (sys M sem E').Div y) :
    (∀ q', DivAt M sem E D σ q q' → DivAt M sem E D τ q q') ∧
      (Infs M sem E D σ q → Infs M sem E D τ q) := by
  constructor
  · rintro q' ⟨D', σ', hr, hd⟩
    let H : E.Q → Prop := fun r => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ r = π • q'
    have hH : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ r, H r → H (π • r) := by
      rintro π hπ _ ⟨ρ, hρ, rfl⟩
      exact ⟨π * ρ, fun a ha => by
        rw [FinPerm.mul_apply, hρ a ha, hπ a ha], (mul_smul π ρ q').symm⟩
    have hq' : H q' := ⟨1, fun _ _ => rfl, (one_smul _ q').symm⟩
    obtain ⟨b, -, hr₀⟩ := halt_reach (H := H) hr hq'
    let Fh : (E.halt H).Q → Prop := fun x => x.2 = true ∧ H x.1
    have law : Laws M sem (E.halt H) Fh D :=
      ⟨hW, hM, hE, hI, hsem, hK.env.halt hH, fun π hπ x hx => ⟨hx.1, hH π hπ _ hx.2⟩,
        fun _ _ _ _ _ _ hx hm => Bool.noConfusion (hx.1.symm.trans hm.1)⟩
    have hqb : Supports (X := (E.halt H).Q) (↑D : Set 𝔸) (q, b) :=
      fun π hπ => Prod.ext (hK.state π hπ) rfl
    have kσ : Known (E.halt H) D σ (q, b) := ⟨law.env, hK.pool, hqb⟩
    have kτ : Known (E.halt H) D τ (q, b) := ⟨law.env, hK'.pool, hqb⟩
    have win := possible_of_run law subset_rfl kσ hG (.inr ⟨_, hr₀, ⟨rfl, hq'⟩, halt_div true hd⟩)
    rcases out (E.halt H) Fh (q, b) law rfl kσ kτ win with hi | ⟨⟨D'', τ', r⟩, hr', hf, hd'⟩
    · obtain ⟨_, _, -, hm, -⟩ := hi.unfold
      cases hm with
      | mk _ he _ _ _ => exact Bool.noConfusion he.2.1
    · obtain ⟨q₁, b₁⟩ := r
      obtain ⟨rfl, π, hπ, rfl⟩ : b₁ = true ∧ H q₁ := hf
      obtain ⟨_, hr'', rfl⟩ := (halt_sim H).reach
        (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hr'
      exact DivAt.rename hE hsem hK' hπ
        ⟨D'', τ', hr'', (halt_sim H).div (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hd'⟩
  · intro hi
    have law : Laws M sem E (fun _ => False) D :=
      ⟨hW, hM, hE, hI, hsem, hK.env, fun _ _ _ h => h, fun _ _ _ _ _ _ h => h.elim⟩
    have win := possible_of_run law subset_rfl hK hG (.inl hi)
    rcases out E _ q law rfl hK hK' win with hi' | ⟨_, -, hf, -⟩
    · exact hi'
    · exact hf.elim

end SSA.PoolBisim.Proofs
