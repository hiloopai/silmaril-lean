module

public import Silmaril.SSA.TraceComparison.Defs
import Silmaril.SSA.Krishnaswami.Tree.DaggerUnique.Thms

/-! Stepwise comparison up to feedback for Neel Krishnaswami's pool system. -/

public section

universe u

namespace SSA.Pool.RoundPrefix

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml Y}
  {σ : Cfg 𝔸 S W Fml (Y ⊕ A)} {ρ : Cfg 𝔸 S W Fml Y}
  {D : Finset 𝔸} {q q' : E.Q} {d : A → Tree (thrSigF 𝔸 Fml S).R Y}

namespace Proofs

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem paired {t : 𝔸} {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {b : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (r : PRel (Bnd d) InlRel σ ρ) (ha : σ.pool.val t = some (a, p))
    (hb : ρ.pool.val t = some (b, p)) : b = Tree.bind a (Sum.elim Tree.ret d) := by
  obtain ⟨b', hb', hr⟩ := r.thr ha
  exact (Prod.mk.inj (Option.some.inj (hb.symm.trans hb'))).1.trans hr

theorem sim (d : A → Tree (thrSigF 𝔸 Fml S).R Y) :
    Sys.Sim (before M sem E) (sys M sem E) (Continues d) := by
  constructor
  · rintro _ ⟨D, ρ, q⟩ _ ⟨hD, hq, r⟩ ⟨hn, hf, hs, hd⟩
    cases hD
    cases hq
    obtain ⟨ρ', hs', r'⟩ := hs.rel r fun a b p ha hb hbot => by
      rw [paired r ha hb]
      exact head_bnd d hbot (fun z e => hn ⟨z, p, e ▸ ha⟩)
    exact ⟨_, .mk (r.fitsAt hf) hs' hd, rfl, rfl, r'⟩
  · rintro _ ⟨D, ρ, q⟩ b _ ⟨hD, hq, r⟩ ⟨hf, ⟨l, hl, he⟩, hm, hf', hd⟩
    cases hD
    cases hq
    obtain ⟨l', ρ', hm', r', hl'⟩ := hm.rel r
    cases lrel_inl hl.flip hl'
    exact ⟨b, _, .mk (r.fitsAt hf) he hm' (r'.fits_iff.mpr hf') hd, id, rfl, rfl, r'⟩
  · rintro _ _ ⟨_, _, r⟩ ⟨t, p, ht⟩
    obtain ⟨b, hb, he⟩ := r.thr ht
    exact ⟨t, p, by rwa [show b = _ from he, Tree.bot_bind] at hb⟩

theorem divAt (r : PRel (Bnd d) InlRel σ ρ)
    (hv : DivBefore M sem E D σ q q') : DivAt M sem E D ρ q q' := by
  obtain ⟨B, σ', hr, hd⟩ := hv
  have h : Continues d (D, σ, q) (D, ρ, q) := ⟨rfl, rfl, r⟩
  obtain ⟨⟨C, ρ', q''⟩, hr', h'⟩ := (sim d).reach h hr
  cases h'.2.1
  exact ⟨C, ρ', hr', (sim d).div h' hd⟩

variable {s : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × E.Q}
  {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

private theorem back_step (r : Continues d s v) (hn : ∀ t, ¬ Awaiting s.2.1 t)
    (hs : (sys M sem E).step v v') :
    ∃ s', (before M sem E).step s s' ∧ Continues d s' v' := by
  rcases s with ⟨D, σ, q⟩
  rcases hs with ⟨hf, hs, hd⟩
  rcases r with ⟨rfl, rfl, r⟩
  obtain ⟨σ', hs', r'⟩ := hs.rel r.flip fun b a p hb ha hbot => by
    have e := paired r ha hb
    have h : a ≠ ⊥ := by
      intro ba
      rw [e, ba, Tree.bot_bind] at hbot
      exact hbot rfl
    rw [e]
    exact (head_bnd d h (fun z hz => hn _ ⟨z, p, hz ▸ ha⟩)).flip
  exact ⟨_, .mk (hn _) (r.flip.fitsAt hf) hs' hd, rfl, rfl, r'.flip⟩

private theorem back_tr (r : Continues d s v) (hn : ∀ t, ¬ Awaiting s.2.1 t)
    (ht : (sys M sem E).tr v v') :
    ∃ s', (before M sem E).tr s s' ∧ Continues d s' v' := by
  rcases ht with hs | ⟨b, hm⟩
  · obtain ⟨s', hs', r'⟩ := back_step r hn hs
    exact ⟨s', .inl hs', r'⟩
  · rcases s with ⟨D, σ, q⟩
    rcases hm with ⟨hf, he, hm, hf', hd⟩
    rcases r with ⟨rfl, rfl, r⟩
    obtain ⟨l, σ', hm', r', hl⟩ := hm.rel r.flip
    exact ⟨_, .inr ⟨b, .mk (r.flip.fitsAt hf) ⟨_, hl.flip, he⟩ hm'
      (r'.fits_iff.mpr hf') hd⟩, rfl, rfl, r'.flip⟩

private theorem back_bot (r : Continues d s v) (hn : ∀ t, ¬ Awaiting s.2.1 t)
    (hb : (sys M sem E).bot v) : (before M sem E).bot s := by
  obtain ⟨t, p, ht⟩ := hb
  obtain ⟨a, ha, he⟩ := r.2.2.thr' ht
  rcases Tree.bind_eq_bot he.symm with h | ⟨y | z, h, hk⟩
  · exact ⟨t, p, h ▸ ha⟩
  · exact (Tree.bot_ne_ret y hk.symm).elim
  · exact (hn t ⟨z, p, h ▸ ha⟩).elim

private theorem prepend (h : (sys M sem E).Reach v v')
    (hv : DivAt M sem E v'.1 v'.2.1 v'.2.2 q') :
    DivAt M sem E v.1 v.2.1 v.2.2 q' := by
  obtain ⟨C, ρ', hr, hd⟩ := hv
  exact ⟨C, ρ', h.trans hr, hd⟩

private theorem not_awaiting (hn : ¬ LiveBoundary M sem E d D σ ρ q q')
    (hs : (before M sem E).Reach (D, σ, q) s)
    (hr : (sys M sem E).Reach (D, ρ, q) v) (r : Continues d s v)
    (hv : DivAt M sem E v.1 v.2.1 v.2.2 q') : ∀ t, ¬ Awaiting s.2.1 t := by
  rcases s with ⟨B, σ', b⟩
  rcases v with ⟨C, ρ', c⟩
  rcases r with ⟨rfl, rfl, r⟩
  exact fun t ht => hn ⟨_, σ', ρ', _, t, hs, hr, r, ht, hv⟩

-- Only states that can still exhibit the chosen divergence need to be
-- free of feedback requests. Unrelated nondeterministic branches may loop.
private theorem back_reach (r : PRel (Bnd d) InlRel σ ρ)
    (hn : ¬ LiveBoundary M sem E d D σ ρ q q')
    (hr : (sys M sem E).Reach (D, ρ, q) v)
    (hv : DivAt M sem E v.1 v.2.1 v.2.2 q') :
    ∃ s, (before M sem E).Reach (D, σ, q) s ∧ Continues d s v := by
  induction hr with
  | refl => exact ⟨_, .refl _, rfl, rfl, r⟩
  | tail hr ht ih =>
    have hw := prepend (.single ht) hv
    obtain ⟨s, hs, r'⟩ := ih hw
    obtain ⟨s', ht', r''⟩ := back_tr r' (not_awaiting hn hs hr r' hw) ht
    exact ⟨s', hs.tail ht', r''⟩

private theorem back_div (hn : ¬ LiveBoundary M sem E d D σ ρ q q')
    (hs : (before M sem E).Reach (D, σ, q) s)
    (hr : (sys M sem E).Reach (D, ρ, q) v) (r : Continues d s v)
    (hq : v.2.2 = q') (hd : (sys M sem E).Div v) :
    (before M sem E).Div s := by
  refine ⟨fun x => (before M sem E).Reach (D, σ, q) x ∧ ∃ w,
    (sys M sem E).Reach (D, ρ, q) w ∧ Continues d x w ∧ w.2.2 = q' ∧ (sys M sem E).Div w,
    ⟨hs, v, hr, r, hq, hd⟩, ?_⟩
  rintro x ⟨hx, w, hw, rx, he, hdw⟩
  have hv : DivAt M sem E w.1 w.2.1 w.2.2 q' := by
    rw [← he]
    exact ⟨_, _, .refl _, hdw⟩
  have hfree := not_awaiting hn hx hw rx hv
  rcases hdw.unfold with hb | ⟨w', ht, hd'⟩
  · exact .inl (back_bot rx hfree hb)
  · obtain ⟨x', ht', r'⟩ := back_step rx hfree ht
    have hp : w'.2.2 = w.2.2 := by cases ht; rfl
    exact .inr ⟨x', ht', hx.tail (.inl ht'), w', hw.tail (.inl ht), r', hp.trans he, hd'⟩

theorem divAt_iff (r : PRel (Bnd d) InlRel σ ρ) :
    DivAt M sem E D ρ q q' ↔ DivBefore M sem E D σ q q' ∨ LiveBoundary M sem E d D σ ρ q q' := by
  constructor
  · rintro ⟨C, ρ', hr, hd⟩
    by_cases h : LiveBoundary M sem E d D σ ρ q q'
    · exact .inr h
    obtain ⟨⟨B, σ', b⟩, hs, r'⟩ := back_reach r h hr ⟨C, ρ', .refl _, hd⟩
    cases r'.2.1
    exact .inl ⟨B, σ', hs, back_div h hs hr r' rfl hd⟩
  · rintro (h | ⟨_, _, _, _, _, _, hr, _, _, hv⟩)
    · exact divAt r h
    · exact prepend hr hv

end Proofs
end SSA.Pool.RoundPrefix
