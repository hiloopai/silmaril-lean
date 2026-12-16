module

public import Silmaril.SSA.TypedCompleteness.Existing.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Existing.ActionTyping

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Existing.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
open SSA.TypedCompleteness.Proofs (wk_set)

variable {p : sig.CTy} {Δ : Ctx sig}

-- Synthesize the *input* contracts of internal labels. In particular a
-- stoup let need not have a known intermediate contract.
private def Total (N : Type) [DecidableEq N] [Infinite N] : {p : sig.CTy} → LTm sig Γ l p → Prop
  | .reg, r => RegTotal N r
  | .lab k, t => ∀ L : LTyR (model N) Γ l, ∃ K : LTyR (model N) Γ k,
      Der (specs N) (effects N) (.lab .tot (L.set .detNb) (realize (model N) t) (K.set .detNb)) ∧
      ∀ γ a w, Returns L γ ((realize (model N) t).den γ a) w → w ∈ K.at γ a

private theorem bind_returns {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}
    {γ : (model N).env Γ} {w : Heap N} {c : (model N).T ((model N).lab k)}
    {d : (model N).lab k → (model N).T ((model N).lab l)} {D : Finset N}
    (hc : Supports (↑D : Set N) c) (hd : ∀ a w, Returns L γ (d a) w → w ∈ K.at γ a)
    (h : Returns L γ (Tree.bind c d) w) : Returns K γ c w := by
  obtain ⟨a, u, hx, hu⟩ := h
  obtain ⟨b, v, hb, ha⟩ := split_bind hc hx
  exact ⟨b, v, hb, hd b v ⟨a, u, ha, hu⟩⟩

private theorem total_slet {t : Lbl sig Γ l k} {r : LTm sig Γ k p}
    (ht : Total N t) (hr : Total N r) : Total N (.slet t r) := by
  cases p with
  | reg =>
    intro L P h
    obtain ⟨K, dt, hk⟩ := ht L
    refine .sletReg dt (hr K P ?_)
    exact fun γ w hw => bind_returns ((realize (model N) r).supports_den γ) (hk γ) (h γ hw)
  | lab =>
    intro L
    obtain ⟨K, dt, hk⟩ := ht L
    obtain ⟨M, dr, hm⟩ := hr K
    refine ⟨M, .sletLab dt dr, fun γ a w hw => hm γ a w (bind_returns (D := supp γ ∪ supp a) ?_ (hk γ) hw)⟩
    exact ((realize (model N) r).funSupports_den γ).apply a

private theorem total (t : LTm sig Γ l p) (h : existing t) (ρ : Ren Γ Δ) : Total N (t.ren ρ) := by
  induction t generalizing Δ with
  | stoup =>
    intro L
    refine ⟨L, .stoup, ?_⟩
    rintro γ a w ⟨b, u, hx, hu⟩
    obtain ⟨_, rfl, rfl⟩ := ((model N).M.exits_ret_iff).mp hx
    exact hu
  | fst _ ih =>
    intro L
    obtain ⟨K, ht, hk⟩ := ih h ρ L
    cases K with
    | prod K M => exact ⟨K, .fst ht, fun γ a w hx => hk γ (.inl a) w hx⟩
  | snd _ ih =>
    intro L
    obtain ⟨K, ht, hk⟩ := ih h ρ L
    cases K with
    | prod K M => exact ⟨M, .snd ht, fun γ a w hx => hk γ (.inr a) w hx⟩
  | pair _ _ ih jh =>
    intro L
    obtain ⟨K, ht, hk⟩ := ih h.1 ρ L
    obtain ⟨M, hs, hm⟩ := jh h.2 ρ L
    refine ⟨.prod K M, .pair ht hs, fun γ a => ?_⟩
    cases a with
    | inl a => exact hk γ a
    | inr a => exact hm γ a
  | top => exact fun _ => ⟨.top, .top, fun _ a => a.elim⟩
  | fix => exact h.1.elim
  | lam r ih =>
    intro L
    let U := wp L.wk (r.ren ρ.lift)
    have ht := ih h ρ.lift L.wk U (fun _ _ h => h)
    rw [← wk_set] at ht
    refine ⟨.arr _ U .detNb, .lam (𝓔 := effects N) (ε := Fx.detNb) ht, ?_⟩
    rintro γ a w ⟨b, u, hx, hu⟩
    exact ⟨b, u, hx, by rwa [LTyR.at_wk]⟩
  | app _ v ih =>
    intro L P hp
    obtain ⟨K, ht, hk⟩ := ih h ρ L
    cases K with
    | arr A U φ =>
      refine .conseq (.app ht (v.ren ρ) (Fx.le_refl _)) ?_
      exact fun γ w hw => hk γ _ w (hp γ hw)
  | abort v => exact fun _ _ _ => .subEffectReg (.abort (v.ren ρ)) (Fx.one_le _)
  | slet _ _ ih jh => exact total_slet (ih h.1 ρ) (jh h.2 ρ)
  | op f v r ih =>
    refine op_total (v.ren ρ) (r.ren ρ.lift) h.1 ?_
    rw [LTm.ren_ren]
    exact ih h.2 _
  | let_ v r ih =>
    intro L P hp
    refine .let_ ?_
    rw [wk_set]
    refine ih h ρ.lift L.wk _ ?_
    rintro ⟨γ, a⟩ w ⟨hw, he⟩
    change a = (model N).val (v.ren ρ) γ at he
    obtain rfl := he
    obtain ⟨b, u, hx, hu⟩ := hp γ hw
    exact ⟨b, u, hx, by rwa [LTyR.at_wk]⟩
  | letpair v r ih =>
    intro L P hp
    refine .letpair ?_
    rw [wk_set, wk_set]
    refine ih h ρ.lift.lift L.wk.wk _ ?_
    rintro ⟨⟨γ, a⟩, b⟩ w ⟨hw, he⟩
    change (model N).val (v.ren ρ) γ = (a, b) at he
    obtain ⟨x, u, hx, hu⟩ := hp γ hw
    simp only [LTm.ren, realize, RTm.den, he] at hx
    exact ⟨x, u, hx, by rwa [LTyR.at_wk, LTyR.at_wk]⟩
  | case v _ _ ih jh =>
    intro L P hp
    refine .subEffectReg (𝓔 := effects N) (ε := Fx.detNb.both Fx.detNb) ?_
      (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))
    refine .case (𝓔 := effects N) (ε := Fx.detNb) (ε' := Fx.detNb) ?_ ?_
    · rw [wk_set]
      refine ih h.1 ρ.lift L.wk _ ?_
      rintro ⟨γ, a⟩ w ⟨hw, he⟩
      change (model N).val (v.ren ρ) γ = Sum.inl a at he
      obtain ⟨x, u, hx, hu⟩ := hp γ hw
      simp only [LTm.ren, realize, RTm.den, he] at hx
      exact ⟨x, u, hx, by rwa [LTyR.at_wk]⟩
    · rw [wk_set]
      refine jh h.2 ρ.lift L.wk _ ?_
      rintro ⟨γ, a⟩ w ⟨hw, he⟩
      change (model N).val (v.ren ρ) γ = Sum.inr a at he
      obtain ⟨x, u, hx, hu⟩ := hp γ hw
      simp only [LTm.ren, realize, RTm.den, he] at hx
      exact ⟨x, u, hx, by rwa [LTyR.at_wk]⟩

theorem total_of_returns {r : Reg sig Γ l} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
    (hr : existing r) (h : ∀ γ w, w ∈ P.sat γ → Returns L γ ((realize (model N) r).den γ) w) :
    Der (specs N) (effects N) (.reg .tot (L.set .one) (realize (model N) r) P Fx.detNb) := by
  have t := total (N := N) r hr (Ren.id Γ)
  rw [LTm.ren_id] at t
  have d := (t L P h).narrowReg (SubD.set_one (L.set .detNb))
  rwa [LTyR.set_set] at d

end SSA.TypedCompleteness.Existing.Proofs
