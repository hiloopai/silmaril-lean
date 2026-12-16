module

public import Silmaril.Proofs.SSA.PoolBisim.Window
public import Silmaril.Proofs.SSA.PoolBisim.Frame

/-!
# Projecting pool runs to first segments and passive environment moves

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs
open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {K : Finset 𝔸}

variable {x y : RPos S E} {a : Bool} {t : 𝔸}

theorem RKnown.step (law : Laws M sem E F K) (hk : RKnown E K x)
    (hs : (rigid M sem E F K).step x y) : RKnown E K y := by
  obtain ⟨t, A, hf, -, hturn, eq, ed⟩ := hs
  unfold RKnown
  rw [eq, ed]
  exact ⟨hk.1.trans Finset.subset_union_left, hturn.known law hk.1 hk.2 hf⟩

theorem RKnown.move (hk : RKnown E K x)
    (hm : (rigid M sem E F K).move x a y) : RKnown E K y := by
  obtain ⟨B, N, l, -, -, hm, hmv, -, -, ed⟩ := hm
  unfold RKnown
  rw [ed]
  exact ⟨hk.1.trans Finset.subset_union_left, hk.2.made hm hmv⟩

theorem RKnown.reach (law : Laws M sem E F K) (hk : RKnown E K x)
    (hr : (rigid M sem E F K).Reach x y) : RKnown E K y := by
  induction hr with
  | refl => exact hk
  | tail _ h ih =>
    rcases h with hs | ⟨_, hm⟩
    · exact ih.step law hs
    · exact ih.move hm

/-- Forget the accumulating names. They witness freshness at each turn. -/
theorem rigid_game (law : Laws M sem E F K) :
    Sys.Sim (rigid M sem E F K) (game M sem E F K)
      (fun x y => RKnown E K x ∧ y = x.2) where
  step x y x' h hs := by
    obtain ⟨hk, rfl⟩ := h
    have hk' := hk.step law hs
    obtain ⟨t, A, hf, hd, hturn, he, -⟩ := hs
    exact ⟨x'.2, ⟨t, A, hf, ⟨x.1, hk.1, hk.2, hd⟩, hturn, he⟩, hk', rfl⟩
  move x y a x' h hm := by
    obtain ⟨hk, rfl⟩ := h
    have hk' := hk.move hm
    obtain ⟨B, N, l, hf, hd, hm, hmv, hf', ha, -⟩ := hm
    exact ⟨a, x'.2, ⟨B, N, l, hf, ⟨x.1, hk.1, hk.2, hd⟩, hm, hmv, hf', ha⟩, id, hk', rfl⟩
  bot _ _ h hb := by rw [h.2]; exact hb

theorem RWins.wins (law : Laws M sem E F K) (h : RWins M sem E F K x)
    (hk : RKnown E K x) : Wins M sem E F K x.2 := by
  have sim := rigid_game law
  rcases h with hi | ⟨y, hr, hf, hd⟩
  · exact Or.inl (sim.inf ⟨hk, rfl⟩ hi)
  · obtain ⟨_, hr', hk', rfl⟩ := sim.reach ⟨hk, rfl⟩ hr
    exact Or.inr ⟨_, hr', hf, sim.div ⟨hk', rfl⟩ hd⟩

private theorem project_step (law : Laws M sem E F K) {v : APos M sem E F K t}
    (h : Focus M sem E F K t x v) (hs : (small M sem E F K t).step x y) :
    ∃ v', (M.asys (side M sem E F K t)).step v v' ∧ Focus M sem E F K t y v' := by
  obtain ⟨hby, hne⟩ := hs
  have hk' := h.1.step law ⟨t, hby⟩
  obtain ⟨D, σ, q, n⟩ := x
  obtain ⟨D', τ, q', m⟩ := y
  obtain ⟨Da, c₀, h₀, s⟩ := v
  dsimp only [Focus, RKnown] at h
  obtain ⟨⟨_, hk⟩, eD, c, k, z, ht, rfl, rfl, hf, -⟩ := h
  subst Da
  obtain ⟨B, -, hd, turn, eq, ed⟩ := hby
  obtain rfl : q = q' := eq.symm
  obtain rfl : D' = D ∪ B := ed
  change Turn M sem E F K σ q n t B τ m at turn
  cases turn with
  | head _ hend => exact (hne hend).elim
  | base _ _ hstep =>
    rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨i, a, κ, rfl⟩ | ⟨i, a, κ, rfl⟩
    · exact (hstep.not_bot ht).elim
    · exact (hne ⟨_, _, _, ht, Tree.cut_ret x⟩).elim
    · obtain ⟨e, z', b, w', h', he, hj, hact, hj', -, rfl⟩ := hstep.base_inv ht
      obtain ⟨e', he', heq, -⟩ := hf.hole_frame (FMap.mem_dom_of_eq_some ht)
      obtain rfl := he'.func he
      have h1 : Join h₀ z.1 z'.1 := heq ▸ hj.1
      have h2 : Join h' z.1 w' := heq ▸ hj'
      have hc := Tree.supports_cut (Cfg.supports_thr hk.pool ht).2.1
      rw [Tree.cut_node] at hc
      refine ⟨(D ∪ B, Tree.cut (κ b), h', Desk.mk (σ.hole t k) q n z), ?_,
        hk', rfl, κ b, k, z, FMap.val_insert_self _ _ _, rfl, ?_, ?_, w', h2⟩
      · rw [Tree.cut_node]
        exact ⟨z'.1, B, w', h1, Machine.step_node_iff.2 ⟨b, hact, ⟨D, hc, hd⟩, rfl⟩,
          h2, hd, rfl, rfl⟩
      · rw [Cfg.hole_setThr]
      · rw [Cfg.hole_setThr]
        exact hf
    · exact (hne ⟨_, _, _, ht, Tree.cut_thr i a κ⟩).elim

private theorem project_move (law : Laws M sem E F K) {v : APos M sem E F K t}
    (h : Focus M sem E F K t x v) (hm : (small M sem E F K t).move x a y) :
    ∃ v', (M.asys (side M sem E F K t)).move v a v' ∧ Focus M sem E F K t y v' := by
  obtain ⟨D, σ, q, n⟩ := x
  obtain ⟨D', τ, q', m⟩ := y
  obtain ⟨Da, c₀, h₀, s⟩ := v
  dsimp only [Focus] at h
  obtain ⟨hk, eD, c, k, z, ht, rfl, rfl, hf, w, hj⟩ := h
  subst Da
  have hw : supp w ⊆ D := hk.2.supp_whole (hf.fill ht hj)
  rw [law.world _ _ _ hj] at hw
  have hh : supp h₀ ⊆ D := Finset.subset_union_left.trans hw
  have hz : supp z.1 ⊆ D := Finset.subset_union_right.trans hw
  rcases hm with ⟨⟨r, hne, hby⟩, ha⟩ | hm
  · have hk' := hk.step law ⟨r, hby⟩
    obtain ⟨A, hfit, hd, turn, eq, ed⟩ := hby
    obtain rfl : q = q' := eq.symm
    obtain rfl : D' = D ∪ A := ed
    change Turn M sem E F K σ q n r A τ m at turn
    have ht' : τ.pool.val t = some (c, (h₀, k)) :=
      (turn.other hne (Finset.disjoint_right.1 hd (Cfg.supports_thr hk.2.pool ht).1)).trans ht
    obtain ⟨u, hu⟩ := turn.fits hfit
    obtain ⟨z', hf', hj', -⟩ := hu.hole ht'
    have turn' : Turn M sem E F K (σ.hole t k) q n r A (τ.hole t k) m :=
      turn.changeOther law hne ht hk.2.pool hd hf (hd.mono_right hz) ⟨z', hf'⟩
    exact ⟨(D ∪ A, Tree.cut c, h₀, Desk.mk (τ.hole t k) q m z'),
      ⟨A, u.1, ⟨hf, hf', Or.inl ⟨r, hne, turn', rfl, ha⟩⟩, hj', hd, hd.mono_right hh, rfl, rfl, rfl⟩,
      hk', rfl, c, k, z', ht', rfl, rfl, hf', u.1, hj'⟩
  · have hk' := hk.move (M := M) (F := F) hm
    obtain ⟨B, N, l, -, hd, hm, hmv, ⟨u, hu⟩, ha, ed⟩ := hm
    obtain rfl : D' = D ∪ B := ed
    change Move sem σ (E.part q) l τ (E.part q') at hmv
    have ht' : τ.pool.val t = some (c, (h₀, k)) := by rw [hmv.pool_eq]; exact ht
    obtain ⟨z', hf', hj', -⟩ := hu.hole ht'
    exact ⟨(D ∪ B, Tree.cut c, h₀, Desk.mk (τ.hole t k) q' m z'),
      ⟨B, u.1, ⟨hf, hf', Or.inr ⟨N, l, hm, hmv.setThr (FMap.mem_dom_of_eq_some ht) _ _, ha⟩⟩,
        hj', hd, hd.mono_right hh, rfl, rfl, rfl⟩,
      hk', rfl, c, k, z', ht', rfl, rfl, hf', u.1, hj'⟩

/-- Project an interleaving in the focused segment to a run along the passive frames.
    Other turns become moves and preserve their marks. -/
theorem project (law : Laws M sem E F K) :
    Sys.Sim (small M sem E F K t) (M.asys (X := Tree.End 𝔸 Fml S X) (side M sem E F K t))
      (Focus M sem E F K t) where
  step _ _ _ h hs := project_step law h hs
  move _ _ a _ h hm := by
    obtain ⟨v', hm', h'⟩ := project_move law h hm
    exact ⟨a, v', hm', id, h'⟩
  bot _ _ h hb := by
    obtain ⟨-, -, c, _, _, ht, hc, -⟩ := h
    obtain ⟨p, hp⟩ := hb
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans hp))
    exact hc.trans Tree.cut_bot

end SSA.PoolBisim.Proofs
