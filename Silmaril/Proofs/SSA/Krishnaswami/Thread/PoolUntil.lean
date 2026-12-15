module

public import Silmaril.SSA.Krishnaswami.Thread.PoolUntil.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUntil.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Sys

variable {St St' : Type*}

namespace Until

variable {U : Sys St} {V : Sys St'} {R Sw : St → St' → Prop}

theorem proof_reach (h : Until U V R Sw) {u u' : St} {v : St'} (hR : R u v) (hr : U.Reach u u') :
    (∃ v', V.Reach v v' ∧ R u' v') ∨ ∃ u₁ v₁, V.Reach v v₁ ∧ Sw u₁ v₁ ∧ U.Reach u₁ u' := by
  induction hr with
  | refl => exact Or.inl ⟨v, Reach.refl v, hR⟩
  | @tail u₁ u₂ _ ht ih =>
    rcases ih with ⟨v₁, hv₁, hR₁⟩ | ⟨us, vs, hvs, hsw, hrs⟩
    · rcases ht with hs | ⟨b, hm⟩
      · obtain ⟨v₂, hv₂, hR₂ | hsw⟩ := h.step u₁ v₁ u₂ hR₁ hs
        · exact Or.inl ⟨v₂, hv₁.trans (Reach.step hv₂), hR₂⟩
        · exact Or.inr ⟨u₂, v₂, hv₁.trans (Reach.step hv₂), hsw, Reach.refl u₂⟩
      · obtain ⟨b', v₂, hv₂, -, hR₂ | hsw⟩ := h.move u₁ v₁ b u₂ hR₁ hm
        · exact Or.inl ⟨v₂, hv₁.trans (Reach.move hv₂), hR₂⟩
        · exact Or.inr ⟨u₂, v₂, hv₁.trans (Reach.move hv₂), hsw, Reach.refl u₂⟩
    · exact Or.inr ⟨us, vs, hvs, hsw, hrs.tail ht⟩

theorem proof_div (h : Until U V R Sw) {u : St} {v : St'} (hR : R u v) (hd : U.Div u) :
    V.Div v ∨ ∃ u₁ v₁, V.SReach v v₁ ∧ Sw u₁ v₁ ∧ U.Div u₁ := by
  by_cases hex : ∃ u₁ v₁, V.SReach v v₁ ∧ Sw u₁ v₁ ∧ U.Div u₁
  · exact Or.inr hex
  · refine Or.inl ⟨fun v₀ => ∃ u₀, R u₀ v₀ ∧ U.Div u₀ ∧ V.SReach v v₀,
      ⟨u, hR, hd, Relation.ReflTransGen.refl⟩, ?_⟩
    rintro v₀ ⟨u₀, hR₀, hd₀, hr₀⟩
    rcases hd₀.unfold with hb | ⟨u₁, hs, hd₁⟩
    · exact Or.inl (h.bot u₀ v₀ hR₀ hb)
    · obtain ⟨v₁, hv₁, hR₁ | hsw⟩ := h.step u₀ v₀ u₁ hR₀ hs
      · exact Or.inr ⟨v₁, hv₁, u₁, hR₁, hd₁, hr₀.tail hv₁⟩
      · exact (hex ⟨u₁, v₁, hr₀.tail hv₁, hsw, hd₁⟩).elim

theorem proof_inf (h : Until U V R Sw) {u : St} {v : St'} (hR : R u v) (hi : U.Inf u) :
    V.Inf v ∨ ∃ u₁ v₁, V.Reach v v₁ ∧ Sw u₁ v₁ ∧ U.Inf u₁ := by
  by_cases hex : ∃ u₁ v₁, V.Reach v v₁ ∧ Sw u₁ v₁ ∧ U.Inf u₁
  · exact Or.inr hex
  · refine Or.inl ⟨fun v₀ => ∃ u₀, R u₀ v₀ ∧ U.Inf u₀ ∧ V.Reach v v₀,
      ⟨u, hR, hi, Reach.refl v⟩, ?_⟩
    rintro v₀ ⟨u₀, hR₀, hi₀, hr₀⟩
    obtain ⟨u₁, u₂, hr, hm, hi₂⟩ := hi₀.unfold
    rcases h.proof_reach hR₀ hr with ⟨v₁, hv₁, hR₁⟩ | ⟨us, vs, hvs, hsw, hrs⟩
    · obtain ⟨b', v₂, hv₂, hb, hR₂ | hsw⟩ := h.move u₁ v₁ true u₂ hR₁ hm
      · rw [hb rfl] at hv₂
        exact ⟨v₁, v₂, hv₁, hv₂, u₂, hR₂, hi₂, (hr₀.trans hv₁).trans (Reach.move hv₂)⟩
      · exact (hex ⟨u₂, v₂, (hr₀.trans hv₁).trans (Reach.move hv₂), hsw, hi₂⟩).elim
    · exact (hex ⟨us, vs, hr₀.trans hvs, hsw, Inf.of_reach hrs (Inf.of_move hm hi₂)⟩).elim

end Until

theorem Sim.proof_until {U : Sys St} {V : Sys St'} {R : St → St' → Prop} (h : Sim U V R)
    (Sw : St → St' → Prop) : Until U V R Sw where
  step u v u' hR hs := by
    obtain ⟨v', hv', hR'⟩ := h.step u v u' hR hs
    exact ⟨v', hv', Or.inl hR'⟩
  move u v b u' hR hm := by
    obtain ⟨b', v', hv', hb, hR'⟩ := h.move u v b u' hR hm
    exact ⟨b', v', hv', hb, Or.inl hR'⟩
  bot := h.bot

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_showsLeS_iff {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} :
    ShowsLeS M sem Sp s c c' p ↔
      ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q) (t : 𝔸)
        (T : Tbl 𝔸 W Fml) (o : Option Fml), s ⊆ D → Start E D T t p o q → StopOk sem Sp o →
        Fits sem (Cfg.one T t c p o) (E.part q) →
          PoolLe M sem E D (Cfg.one T t c p o) (Cfg.one T t c' p o) q :=
  ⟨fun h E _ D q t T o hD hK hS hF => ⟨h.ends E D q t T o hD hK hS hF, h.covers E D q t T o hD hK hS hF,
      h.divAt E D q t T o hD hK hS hF, h.infs E D q t T o hD hK hS hF⟩,
    fun h => ⟨fun E _ D q t T o hD hK hS hF => (h E D q t T o hD hK hS hF).ends,
      fun E _ D q t T o hD hK hS hF => (h E D q t T o hD hK hS hF).covers,
      fun E _ D q t T o hD hK hS hF => (h E D q t T o hD hK hS hF).divAt,
      fun E _ D q t T o hD hK hS hF => (h E D q t T o hD hK hS hF).infs⟩⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_sreach_env {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).SReach u u') :
    u'.2.2 = u.2.2 := by
  induction h with
  | refl => rfl
  | tail _ ht ih =>
    cases ht
    exact ih

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem PoolLe.proof_of_until
    {R Sw : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).Until (sys M sem E) R Sw)
    (hq : ∀ u v, R u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (hSw : ∀ u v, Sw u v → v.1 = u.1 ∧ v.2.2 = u.2.2 ∧ PoolLe M sem E u.1 u.2.1 v.2.1 u.2.2)
    {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} (hR : R (D, σ, q) (D', σ', q)) :
    (∀ σf q', Ends M sem E D σ q σf q' → Ends M sem E D' σ' q σf q') ∧
      (∀ q', Covers M sem E D σ q q' → Covers M sem E D' σ' q q') ∧
      (∀ q', DivAt M sem E D σ q q' → DivAt M sem E D' σ' q q') ∧
      (Infs M sem E D σ q → Infs M sem E D' σ' q) := by
  -- a state in `Sw`, as a pair of pools in the order
  have sw : ∀ u v, Sw u v → ∃ σ₁', v = (u.1, σ₁', u.2.2) ∧
      PoolLe M sem E u.1 u.2.1 σ₁' u.2.2 := by
    rintro ⟨D₁, σ₁, q₁⟩ ⟨D₂, σ₂, q₂⟩ hsw
    obtain ⟨e₁, e₂, hle⟩ := hSw _ _ hsw
    obtain rfl : D₂ = D₁ := e₁
    obtain rfl : q₂ = q₁ := e₂
    exact ⟨σ₂, rfl, hle⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro σf q' ⟨hemp, Df, hr⟩
    refine ⟨hemp, ?_⟩
    rcases h.proof_reach hR hr with ⟨⟨D₂, σ₂, q₂⟩, hv, hR'⟩ | ⟨⟨D₁, σ₁, q₁⟩, v₁, hv₁, hsw, hr₁⟩
    · obtain ⟨e₁, e₂⟩ := hq _ _ hR'
      obtain rfl : q₂ = q' := e₁
      obtain rfl : σ₂ = σf := e₂ hemp
      exact ⟨D₂, hv⟩
    · obtain ⟨σ₁', rfl, hle⟩ := sw _ _ hsw
      obtain ⟨-, D₂, hr₂⟩ := hle.ends σf q' ⟨hemp, Df, hr₁⟩
      exact ⟨D₂, hv₁.trans hr₂⟩
  · rintro q' ⟨Df, σf, hr⟩
    rcases h.proof_reach hR hr with ⟨⟨D₂, σ₂, q₂⟩, hv, hR'⟩ | ⟨⟨D₁, σ₁, q₁⟩, v₁, hv₁, hsw, hr₁⟩
    · obtain rfl : q₂ = q' := (hq _ _ hR').1
      exact ⟨D₂, σ₂, hv⟩
    · obtain ⟨σ₁', rfl, hle⟩ := sw _ _ hsw
      obtain ⟨D₂, σ₂, hr₂⟩ := hle.covers q' ⟨Df, σf, hr₁⟩
      exact ⟨D₂, σ₂, hv₁.trans hr₂⟩
  · rintro q' ⟨Df, σf, hr, hd⟩
    rcases h.proof_reach hR hr with ⟨⟨D₂, σ₂, q₂⟩, hv, hR'⟩ | ⟨⟨D₁, σ₁, q₁⟩, v₁, hv₁, hsw, hr₁⟩
    · obtain rfl : q₂ = q' := (hq _ _ hR').1
      rcases h.proof_div hR' hd with hd' | ⟨⟨D₁, σ₁, q₁⟩, v₁, hv₁, hsw, hd₁⟩
      · exact ⟨D₂, σ₂, hv, hd'⟩
      · obtain ⟨σ₁', rfl, hle⟩ := sw _ _ hsw
        obtain rfl : q₁ = q₂ := proof_sreach_env hv₁
        obtain ⟨D₃, σ₃, hr₃, hd₃⟩ := hle.divAt q₁ ⟨D₁, σ₁, Sys.Reach.refl _, hd₁⟩
        exact ⟨D₃, σ₃, (hv.trans (Sys.SReach.reach hv₁)).trans hr₃, hd₃⟩
    · obtain ⟨σ₁', rfl, hle⟩ := sw _ _ hsw
      obtain ⟨D₃, σ₃, hr₃, hd₃⟩ := hle.divAt q' ⟨Df, σf, hr₁, hd⟩
      exact ⟨D₃, σ₃, hv₁.trans hr₃, hd₃⟩
  · intro hi
    rcases h.proof_inf hR hi with hi' | ⟨⟨D₁, σ₁, q₁⟩, v₁, hv₁, hsw, hi₁⟩
    · exact hi'
    · obtain ⟨σ₁', rfl, hle⟩ := sw _ _ hsw
      exact Sys.Inf.of_reach hv₁ (hle.infs hi₁)

end Pool

end SSA
