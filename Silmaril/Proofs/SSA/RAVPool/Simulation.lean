module

public import Silmaril.Proofs.SSA.RAVPool.Thread

public section

namespace SSA.RAV.OpenPool.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W U F X : Type} [NomSepAlg A W] [NomSepAlg A U] [Nominal A F]
  {M : Machine A S W}
  {H : Over M U} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {x y : State S E U} {w : Finset A × Cfg A S W F X × E.Q} {b : Bool}

theorem stepErase (h : (system H sem E).step x y) : (sys M sem E).step x.1 y.1 := by
  obtain ⟨_, h, _⟩ := h
  cases h with | mk hf hs hd => exact .mk hf (project hs) hd

theorem moveErase (h : (system H sem E).move x b y) : (sys M sem E).move x.1 b y.1 := by
  obtain ⟨_, h, _⟩ := h
  cases h with | mk hf hm hs hf' hd _ => exact .mk hf hm hs hf' hd

theorem down : Sys.Sim (system H sem E) (sys M sem E) (fun x y => x.1 = y) where
  bot _ _ he hb := he ▸ hb
  step _ _ _ he hs := ⟨_, he ▸ stepErase hs, rfl⟩
  move _ _ _ _ he hm := ⟨_, _, he ▸ moveErase hm, id, rfl⟩

variable [Nominal A X] [MulAction (FinPerm A) E.Q]

theorem stepLift (hx : Calibrated H sem E x) (hs : (sys M sem E).step x.1 w) :
    ∃ r, (system H sem E).step x (w, r) ∧ Calibrated H sem E (w, r) := by
  have hk := hx.known.step H.sc_w1 hs
  have hg := EStep.goodRev hs hx.good
  obtain ⟨v, r⟩ := x
  cases hs with
  | mk hf ht hd =>
    obtain ⟨r', hn, ha⟩ := liftNext ht hx.good hx.valid (hd.mono_right Finset.subset_union_left)
    exact ⟨r', ⟨hx.valid, .mk hf hn hd, mono ha Finset.subset_union_left⟩,
      mono ha Finset.subset_union_left, hg, hk⟩

theorem moveLift (hx : Calibrated H sem E x) (hs : (sys M sem E).move x.1 b w) :
    ∃ r, (system H sem E).move x b (w, r) ∧ Calibrated H sem E (w, r) := by
  have hk := hx.known.move hs
  have hg := EMove.goodRev hs hx.good
  have he : supp (𝔸 := A) (E.part w.2.2).1 ⊆ w.1 := by
    have hh := hk.env.supp_part Finset.Subset.rfl hk.state
    rw [supp_prod] at hh
    exact Finset.subset_union_left.trans hh
  obtain ⟨v, r⟩ := x
  cases hs with
  | mk hf hm ht hf' hd =>
    obtain ⟨r', hu, ha⟩ := realize
      (mono hx.valid (Finset.subset_union_left.trans Finset.subset_union_left))
      (moveRoute ht) (fun _ => he)
    exact ⟨r', ⟨hx.valid, .mk hf hm ht hf' hd hu, ha⟩, ha, hg, hk⟩

theorem up : Sys.Sim (sys M sem E) (system H sem E)
    (fun y x => x.1 = y ∧ Calibrated H sem E x) where
  bot _ _ he hb := by rwa [← he.1] at hb
  step _ _ _ he hs := by
    obtain ⟨r, h, hc⟩ := stepLift he.2 (he.1.symm ▸ hs)
    exact ⟨_, h, rfl, hc⟩
  move _ _ _ _ he hm := by
    obtain ⟨r, h, hc⟩ := moveLift he.2 (he.1.symm ▸ hm)
    exact ⟨_, _, h, id, rfl, hc⟩

theorem reachLift (hx : Calibrated H sem E x) (hr : (sys M sem E).Reach x.1 w) :
    ∃ r, (system H sem E).Reach x (w, r) ∧ Calibrated H sem E (w, r) := by
  obtain ⟨⟨v, r⟩, h, he, hc⟩ := up.reach ⟨rfl, hx⟩ hr
  exact he ▸ ⟨r, h, hc⟩

theorem compare (hx : Calibrated H sem E x) (a : Report S E) :
    shows H sem E x a ↔ scShows M sem E x.1 a := by
  have proj {y : State S E U} (hr : (system H sem E).Reach x y) :
      (sys M sem E).Reach x.1 y.1 := by
    obtain ⟨_, h, rfl⟩ := down.reach rfl hr
    exact h
  cases a with
  | ends s q =>
    constructor
    · rintro ⟨h, D, r, hr⟩; exact ⟨h, D, proj hr⟩
    · rintro ⟨h, D, hr⟩
      obtain ⟨r, hr, _⟩ := reachLift hx hr
      exact ⟨h, D, r, hr⟩
  | covers q =>
    constructor
    · rintro ⟨D, s, r, hr⟩; exact ⟨D, s, proj hr⟩
    · rintro ⟨D, s, hr⟩
      obtain ⟨r, hr, _⟩ := reachLift hx hr
      exact ⟨D, s, r, hr⟩
  | divAt q =>
    constructor
    · rintro ⟨D, s, r, hr, hv⟩; exact ⟨D, s, proj hr, down.div rfl hv⟩
    · rintro ⟨D, s, hr, hv⟩
      obtain ⟨r, hr, hy⟩ := reachLift hx hr
      exact ⟨D, s, r, hr, up.div ⟨rfl, hy⟩ hv⟩
  | infs => exact ⟨down.inf rfl, up.inf ⟨rfl, hx⟩⟩

end SSA.RAV.OpenPool.Proofs
