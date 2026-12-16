module

public import Silmaril.Proofs.SSA.PoolBisim.Window

/-!
# Decomposing a run at the first thread action of a given thread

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
  {E : Pool.Env 𝔸 W Fml X} {F : E.Q → Prop} {K : Finset 𝔸}
  {t : 𝔸} {x y : RPos S E}

private theorem joined_le : Sys.Sim (window M sem E F K t).joined (rigid M sem E F K) Eq :=
  Sys.Sim.of_le
    (fun _ _ hs => hs.elim (fun ⟨ht, _⟩ => ⟨t, ht⟩) (fun ⟨s, _, ht⟩ => ⟨s, ht⟩))
    (fun _ b _ hm => ⟨b, hm, id⟩)
    (fun _ hb => hb.elim (fun hp => ⟨t, hp⟩) (fun ⟨s, p, _, hp⟩ => ⟨s, p, hp⟩))

theorem small_reach (hr : (small M sem E F K t).Reach x y) : (rigid M sem E F K).Reach x y := by
  obtain ⟨_, hr', rfl⟩ := joined_le.reach rfl (Sys3.reach_apart_iff.1 hr)
  exact hr'

theorem small_div (hd : (small M sem E F K t).Div x) : (rigid M sem E F K).Div x :=
  joined_le.div rfl (Sys3.div_joined_of_apart hd)

private theorem step_cases (hs : (rigid M sem E F K).step x y) :
    (window M sem E F K t).joined.step x y ∨ (x.2.1.AtEnd t ∧ By M sem E F K x y t) := by
  obtain ⟨s, hs⟩ := hs
  by_cases he : s = t
  · subst s
    by_cases hend : x.2.1.AtEnd t
    · exact Or.inr ⟨hend, hs⟩
    · exact Or.inl (Or.inl ⟨hs, hend⟩)
  · exact Or.inl (Or.inr ⟨s, he, hs⟩)

/-- Split at the first action of the focused thread outside its machine segment. -/
theorem reach_cases {w : RPos S E} (hr : (rigid M sem E F K).Reach x w) :
    (small M sem E F K t).Reach x w ∨ ∃ y z, (small M sem E F K t).Reach x y ∧
      y.2.1.AtEnd t ∧ By M sem E F K y z t ∧ (rigid M sem E F K).Reach z w := by
  induction hr with
  | refl => exact Or.inl (Sys.Reach.refl _)
  | @tail y z _ htr ih =>
    rcases ih with hr | ⟨u, v, hr, he, hs, hr'⟩
    · rcases htr with hs | ⟨acc, hm⟩
      · rcases step_cases (t := t) hs with hs | ⟨he, hs⟩
        · exact Or.inl (hr.tail (Sys3.apart_tr_iff.2 (Or.inl hs)))
        · exact Or.inr ⟨y, z, hr, he, hs, Sys.Reach.refl _⟩
      · exact Or.inl (hr.tail (Or.inr ⟨acc, Or.inr hm⟩))
    · exact Or.inr ⟨u, v, hr, he, hs, hr'.tail htr⟩

private theorem keeps_halt (x y : RPos S E) (hx : F x.2.2.1)
    (hs : (window M sem E F K t).joined.step x y) : F y.2.2.1 := by
  rcases hs with ⟨⟨_, _, _, _, he, _⟩, _⟩ | ⟨_, _, _, _, _, _, he, _⟩ <;> rwa [he]

private theorem keeps_halt_steps (hx : F x.2.2.1)
    (hr : (window M sem E F K t).joined.SReach x y) : F y.2.2.1 := by
  induction hr with
  | refl => exact hx
  | tail _ hs ih => exact keeps_halt _ _ ih hs

/-- Before halt only an environment move can be marked. After halt the
    marked moves of the passive pool witness a divergence. -/
theorem small_inf [MulAction (FinPerm 𝔸) E.Q] (law : Laws M sem E F K)
    (hi : (small M sem E F K t).Inf x) : RWins M sem E F K x := by
  by_cases h : ∃ y, (small M sem E F K t).Reach x y ∧ F y.2.2.1 ∧ (small M sem E F K t).Inf y
  · obtain ⟨y, hr, hf, hi'⟩ := h
    refine Or.inr ⟨y, small_reach hr, hf, joined_le.div rfl
      (Sys3.div_of_inf_apart keeps_halt ?_ hf hi')⟩
    rintro u a v hu ⟨B, N, l, _, _, hm, _⟩
    exact law.stuck _ B N l a _ hu hm
  · refine Or.inl ⟨fun u => (small M sem E F K t).Reach x u ∧ (small M sem E F K t).Inf u,
      ⟨Sys.Reach.refl _, hi⟩, ?_⟩
    rintro u ⟨hr, hi'⟩
    obtain ⟨v, w, hr', hm, hi''⟩ := hi'.unfold
    have hv := hr.trans hr'
    rcases hm with ⟨hb, hF⟩ | hm
    · exact (h ⟨v, hv, hF rfl, Sys.Inf.of_move (Or.inl ⟨hb, hF⟩) hi''⟩).elim
    · exact ⟨v, w, small_reach hr', hm, hv.tail (Or.inr ⟨true, Or.inr hm⟩), hi''⟩

/-- Up to a first thread action, a winning run of the rigid system gives
    either infinitely many marked moves or a divergence in the window. In
    the latter case a passive thread can itself be at bottom. -/
theorem rwins_cases (h : RWins M sem E F K x) :
    (small M sem E F K t).Inf x ∨
      (∃ y, (small M sem E F K t).Reach x y ∧ F y.2.2.1 ∧
        ((small M sem E F K t).Div y ∨ (window M sem E F K t).bot₂ y)) ∨
      ∃ y z, (small M sem E F K t).Reach x y ∧ y.2.1.AtEnd t ∧
        By M sem E F K y z t ∧ RWins M sem E F K z := by
  by_cases hex : ∃ y z, (small M sem E F K t).Reach x y ∧ y.2.1.AtEnd t ∧
      By M sem E F K y z t ∧ RWins M sem E F K z
  · exact Or.inr (Or.inr hex)
  rcases h with hi | ⟨y, hr, hf, hd⟩
  · refine Or.inl ⟨fun u => (small M sem E F K t).Reach x u ∧ (rigid M sem E F K).Inf u,
      ⟨Sys.Reach.refl _, hi⟩, ?_⟩
    rintro u ⟨hu, hi'⟩
    obtain ⟨v, w, hr, hm, hi''⟩ := hi'.unfold
    rcases reach_cases (t := t) hr with hr' | ⟨y, z, hr', he, hs, hr''⟩
    · exact ⟨v, w, hr', Or.inr hm, (hu.trans hr').tail (Or.inr ⟨true, Or.inr hm⟩), hi''⟩
    · exact (hex ⟨y, z, hu.trans hr', he, hs,
        Or.inl (Sys.Inf.of_reach hr'' (Sys.Inf.of_move hm hi''))⟩).elim
  · rcases reach_cases (t := t) hr with hr' | ⟨u, v, hr', he, hs, hr''⟩
    swap
    · exact (hex ⟨u, v, hr', he, hs, Or.inr ⟨y, hr'', hf, hd⟩⟩).elim
    have hd' : (window M sem E F K t).joined.Div y := by
      refine ⟨fun u => (small M sem E F K t).Reach x u ∧ F u.2.2.1 ∧ (rigid M sem E F K).Div u,
        ⟨hr', hf, hd⟩, ?_⟩
      rintro u ⟨hu, hfu, hdu⟩
      rcases hdu.unfold with ⟨s, p, hp⟩ | ⟨v, hs, hdv⟩
      · by_cases he : s = t
        · subst s
          exact Or.inl (Or.inl ⟨p, hp⟩)
        · exact Or.inl (Or.inr ⟨s, p, he, hp⟩)
      · rcases step_cases (t := t) hs with hs' | ⟨he, hs'⟩
        · exact Or.inr ⟨v, hs', hu.tail (Sys3.apart_tr_iff.2 (Or.inl hs')),
            keeps_halt _ _ hfu hs', hdv⟩
        · have ⟨_, _, _, _, hq, _⟩ := hs'
          exact (hex ⟨u, v, hu, he, hs', Or.inr ⟨v, Sys.Reach.refl _, hq.symm ▸ hfu, hdv⟩⟩).elim
    rcases Sys3.div_cases (fun u => F u.2.2.1) hd' with ⟨z, hs, hdz⟩ | ⟨z, hs, hb⟩ | hi
    · exact Or.inr (Or.inl ⟨z, hr'.trans (Sys3.reach_apart_iff.2 hs.reach),
        keeps_halt_steps hf hs, Or.inl hdz⟩)
    · exact Or.inr (Or.inl ⟨z, hr'.trans (Sys3.reach_apart_iff.2 hs.reach),
        keeps_halt_steps hf hs, Or.inr hb⟩)
    · exact Or.inl (Sys.Inf.of_reach hr' (Sys3.inf_apart_of_infB keeps_halt hf hi))

end SSA.PoolBisim.Proofs
