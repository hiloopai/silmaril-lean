module

public import Silmaril.Proofs.SSA.PoolBisim.Strip

/-!
# Eliminating continuation edits while preserving progress

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7, P8 and G4.

Removing edits from auxiliary runs. Every head turn performs an ordinary
step. Before a halt, the budget decreases on each such turn until the next
marked move. At a halt, each turn guards one coinductive step of divergence.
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
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {K G : Finset 𝔸}

local notation "CfgX" => Cfg 𝔸 S W Fml X
local notation "PosX" => Pos S E
local notation "StX" => Finset 𝔸 × CfgX × (Pool.Env.Q E)

theorem swaps_of_closed {P : PosX → Prop}
    (closed : ∀ σ τ q n, (∃ D, Known E D σ q) → Fits sem σ (E.part q) → Swap M sem σ τ →
      P (τ, q, n) → P (σ, q, n))
    {σ τ : CfgX} {q : E.Q} {n : Nat} (h : Relation.ReflTransGen (Swap M sem) σ τ)
    (hp : P (τ, q, n)) :
    (∃ D, Known E D σ q) → Fits sem σ (E.part q) → P (σ, q, n) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ _ => hp
  | head hs _ ih =>
    rintro ⟨D, hk⟩ hf
    refine closed _ _ _ _ ⟨D, hk⟩ hf hs ?_
    obtain ⟨t, c, d, p, ht, hrepl, rfl⟩ := hs
    obtain ⟨R, hd⟩ : ∃ R : Finset 𝔸, Supports (↑R : Set 𝔸) d := by
      rcases hrepl with ⟨R, he⟩ | ⟨_, hb⟩
      · exact ⟨R, he.unfold.safe.supports⟩
      · exact hb.unfold.fs
    obtain ⟨_, _, _, hfit⟩ := replace_start ht hf
    exact ih ⟨D ∪ R, (hk.mono Finset.subset_union_left).setThr ht
      (hd.mono (Finset.coe_subset.2 Finset.subset_union_right))⟩ (hfit d).2

/-- The ordinary history may contain extra names. A separate permutation at
each transition preserves the reserved names and the entire current state. -/
def Tracks (K : Finset 𝔸) (x : PosX) (v : StX) : Prop :=
  ∃ π : FinPerm 𝔸, (∀ a ∈ K, π a = a) ∧ v.2 = (π • x.1, π • x.2.1)

variable {x y : Pos S E} {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

private theorem tracks_halt (law : Laws M sem E F K) (h : Tracks (E := E) K x v) (hx : F x.2.1) :
    F v.2.2 := by
  obtain ⟨π, hπ, e⟩ := h
  rw [e]
  exact law.halt π hπ _ hx

omit [Infinite 𝔸] in
private theorem tracks_bot (h : Tracks (E := E) K x v) (hb : x.1.AtBot) : v.2.1.AtBot := by
  obtain ⟨π, _, e⟩ := h
  rw [e]
  obtain ⟨t, p, ht⟩ := hb
  exact ⟨π t, π • p, (FMap.smul_val_of_some π ht).trans
    (congrArg (fun c => some (c, π • p)) (Tree.smul_bot π))⟩

theorem tracks_step (law : Laws M sem E F K) (h : Tracks (E := E) K x v)
    {τ : CfgX} {t : 𝔸} {B N : Finset 𝔸} {m : Nat}
    (hf : Fits sem x.1 (E.part x.2.1)) (hB : Fresh E K x.1 x.2.1 B)
    (hs : Step M sem x.1 (E.part x.2.1) t B N τ) :
    ∃ v', (sys M sem E).step v v' ∧ Tracks (E := E) K (τ, x.2.1, m) v' := by
  obtain ⟨Dv, v₀⟩ := v
  obtain ⟨π, hπ, rfl⟩ := h
  obtain ⟨D, hK, hk, hd⟩ := hB
  obtain ⟨z, hz⟩ := hf
  obtain ⟨ρ, hρ, eσ, eq, _, hd'⟩ := exists_more (s := Dv) hK hk hπ
    (hd.mono_right (Finset.union_subset subset_rfl (hk.supp_whole hz)))
  have hf' := hz.smul law.formula ρ
  have hs' := hs.smul law.equiv law.formula ρ
  rw [← law.env.part ρ hρ] at hf' hs'
  rw [← eσ, ← eq]
  exact ⟨_, EStep.mk hf' hs' (hd'.mono_right
    (Finset.union_subset_union_left Finset.subset_union_right)), ρ, hρ, rfl⟩

theorem tracks_move (law : Laws M sem E F K) (h : Tracks (E := E) K x v)
    (hg : K ⊆ G) {b : Bool} (hm : (game M sem E F G).move x b y) :
    ∃ v', (sys M sem E).move v b v' ∧ Tracks (E := E) K y v' := by
  obtain ⟨Dv, v₀⟩ := v
  obtain ⟨π, hπ, rfl⟩ := h
  obtain ⟨B, N, l, ⟨z, hz⟩, ⟨D, hD, hk, hd⟩, hm, hmv, hfit, _⟩ := hm
  obtain ⟨ρ, hρ, eσ, eq, _, hd'⟩ := exists_more (s := Dv) (hg.trans hD) hk hπ
    (hd.mono_right (Finset.union_subset subset_rfl (hk.supp_whole hz)))
  have hf' := hz.smul law.formula ρ
  have hm' := law.env.move ρ hρ _ _ _ _ _ _ hm
  have hmv' := hmv.smul law.formula ρ
  have hfit' := hfit.smul law.formula ρ
  rw [← law.env.part ρ hρ] at hf' hfit'
  rw [← law.env.part ρ hρ, ← law.env.part ρ hρ] at hmv'
  rw [← eσ, ← eq]
  exact ⟨_, EMove.mk (mv := fun q B N l q' => E.move q B N l b q') hf' hm' hmv' hfit'
    (hd'.mono_right (Finset.union_subset_union_left Finset.subset_union_right)), ρ, hρ, rfl⟩

/-- Every turn yields an ordinary step. When the continuation changes, either
the environment has halted or the remaining budget strictly decreases. -/
theorem tracks_turn (law : Laws M sem E F K) {P : PosX → Prop}
    (closed : ∀ σ τ q n, (∃ D, Known E D σ q) → Fits sem σ (E.part q) → Swap M sem σ τ →
      P (τ, q, n) → P (σ, q, n))
    (h : Tracks (E := E) K x v) (hg : K ⊆ G) (hs : (game M sem E F G).step x y) (hy : P y) :
    ∃ v' y', (sys M sem E).step v v' ∧ Tracks (E := E) K y' v' ∧ P y' ∧ y'.2.1 = x.2.1 ∧
      ((y' = y ∧ y'.2.2 = x.2.2) ∨ F x.2.1 ∨ y'.2.2 < x.2.2) := by
  obtain ⟨σ, q, n⟩ := x
  obtain ⟨τ, q', m⟩ := y
  obtain ⟨t, A, hf, ⟨D, hD, hk, hd⟩, hs, hq⟩ := hs
  change q' = q at hq
  subst q'
  change Turn M sem E F G σ q n t A τ m at hs
  cases hs with
  | base _ _ hstep =>
    obtain ⟨v', hv', h'⟩ := tracks_step law h (m := n) hf ⟨D, hg.trans hD, hk, hd⟩ hstep
    exact ⟨v', _, hv', h', hy, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | head ht _ hcost he _ hstep =>
    obtain ⟨σ', hs', hswap⟩ := step_strip ht he hf hstep
    have hd' := hd.mono_left Finset.subset_union_left
    obtain ⟨v', hv', h'⟩ := tracks_step law h (m := m) hf ⟨D, hg.trans hD, hk, hd'⟩ hs'
    have hk' : ∃ D', Known E D' σ' q := by
      obtain ⟨z, hz⟩ := hf
      have st := EStep.mk (part := E.part) (q := q) hz hs'
        (hd'.mono_right (Finset.union_subset subset_rfl (hk.supp_whole hz)))
      exact ⟨_, hk.step law.world st⟩
    exact ⟨v', _, hv', h', swaps_of_closed closed hswap hy hk' (hs'.fits hf), rfl, Or.inr hcost⟩

private def Due (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop)
    (G : Finset 𝔸) (x : Pos S E) : Prop :=
  (F x.2.1 ∧ (game M sem E F G).Div x) ∨
    ∃ y, (game M sem E F G).move x true y ∧ (game M sem E F G).Inf y

private theorem wins_iff_due : Wins M sem E F G x ↔
    ∃ y, (game M sem E F G).Reach x y ∧ Due M sem E F G y := by
  constructor
  · rintro (hi | ⟨y, hr, hf, hd⟩)
    · obtain ⟨y, w, hr, hm, hi'⟩ := hi.unfold
      exact ⟨y, hr, Or.inr ⟨w, hm, hi'⟩⟩
    · exact ⟨y, hr, Or.inl ⟨hf, hd⟩⟩
  · rintro ⟨y, hr, ⟨hf, hd⟩ | ⟨w, hm, hi'⟩⟩
    · exact Or.inr ⟨y, hr, hf, hd⟩
    · exact Or.inl (Sys.Inf.of_reach hr (Sys.Inf.of_move hm hi'))

private theorem wins_halted (law : Laws M sem E F K) (hw : Wins M sem E F G x) (hf : F x.2.1) :
    x.1.AtBot ∨ ∃ y, (game M sem E F G).step x y ∧ Wins M sem E F G y := by
  have stuck : ∀ b y, ¬ (game M sem E F G).move x b y := by
    rintro b y ⟨B, N, l, _, _, hm, _⟩
    exact law.stuck _ _ _ _ _ _ hf hm
  obtain ⟨z, hr, hz⟩ := wins_iff_due.1 hw
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨y, hs | ⟨b, hm⟩, hr'⟩
  · rcases hz with ⟨_, hd⟩ | ⟨y, hm, _⟩
    · rcases hd.unfold with hb | ⟨y, hs, hd'⟩
      · exact Or.inl hb
      · have hq : y.2.1 = x.2.1 := by
          obtain ⟨_, _, _, _, _, hq⟩ := hs
          exact hq
        exact Or.inr ⟨y, hs, Or.inr ⟨y, Sys.Reach.refl _, hq.symm ▸ hf, hd'⟩⟩
    · exact (stuck _ _ hm).elim
  · exact Or.inr ⟨y, hs, wins_iff_due.2 ⟨z, hr', hz⟩⟩
  · exact (stuck _ _ hm).elim

variable (law : Laws M sem E F K)
    (closed : ∀ σ τ q n, (∃ D, Known E D σ q) → Fits sem σ (E.part q) → Swap M sem σ τ →
      Possible M sem E F K (τ, q, n) → Possible M sem E F K (σ, q, n))

include law closed in
private theorem halted_div (h : Tracks (E := E) K x v)
    (hf : F x.2.1) (hp : Possible M sem E F K x) : (sys M sem E).Div v := by
  refine ⟨fun v => ∃ x, Tracks (E := E) K x v ∧ F x.2.1 ∧ Possible M sem E F K x,
    ⟨x, h, hf, hp⟩, ?_⟩
  rintro v ⟨x, h, hf, G, hg, hw⟩
  rcases wins_halted law hw hf with hb | ⟨y, hs, hw'⟩
  · exact Or.inl (tracks_bot h hb)
  · obtain ⟨v', y', hs', h', hp', hq, _⟩ := tracks_turn law closed h hg hs ⟨G, hg, hw'⟩
    exact Or.inr ⟨v', hs', y', h', hq.symm ▸ hf, hp'⟩

private def Progress (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop)
    (K : Finset 𝔸) (v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop :=
  ∃ w, (sys M sem E).Reach v w ∧
    ((F w.2.2 ∧ (sys M sem E).Div w) ∨ ∃ v' x, (sys M sem E).move w true v' ∧
      Tracks (E := E) K x v' ∧ Possible M sem E F K x)

private theorem progress_reach {w : StX} (hr : (sys M sem E).Reach v w)
    (h : Progress M sem E F K w) : Progress M sem E F K v := by
  obtain ⟨z, hr', h⟩ := h
  exact ⟨z, hr.trans hr', h⟩

include law closed in
/-- An edit may invalidate the remaining finite prefix, but then the new
prefix starts with less budget. Otherwise induction on the prefix suffices. -/
private theorem progress (n : Nat) :
    ∀ (x : PosX) (v : StX), x.2.2 = n → Tracks (E := E) K x v →
      Possible M sem E F K x → Progress M sem E F K v := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro x v hn h ⟨G, hg, hw⟩
    obtain ⟨z, hr, hz⟩ := wins_iff_due.1 hw
    clear hw
    induction hr using Relation.ReflTransGen.head_induction_on generalizing v with
    | refl =>
      rcases hz with ⟨hf, hd⟩ | ⟨w, hm, hi⟩
      · exact ⟨v, Sys.Reach.refl v, Or.inl ⟨tracks_halt law h hf,
          halted_div law closed h hf ⟨G, hg, Or.inr ⟨z, Sys.Reach.refl _, hf, hd⟩⟩⟩⟩
      · obtain ⟨v', hm', h'⟩ := tracks_move law h hg hm
        exact ⟨v, Sys.Reach.refl v, Or.inr ⟨v', w, hm', h', G, hg, Or.inl hi⟩⟩
    | @head x y htr hr ih' =>
      have hy : Possible M sem E F K y := ⟨G, hg, wins_iff_due.2 ⟨z, hr, hz⟩⟩
      rcases htr with hs | ⟨b, hm⟩
      · obtain ⟨v', y', hs', h', hp', hq, hcost⟩ := tracks_turn law closed h hg hs hy
        refine progress_reach (Sys.Reach.step hs') ?_
        rcases hcost with ⟨ey, en⟩ | hf | hlt
        · subst y'
          exact ih' v' (en.trans hn) h'
        · have hf' : F y'.2.1 := hq.symm ▸ hf
          exact ⟨v', Sys.Reach.refl _, Or.inl
            ⟨tracks_halt law h' hf', halted_div law closed h' hf' hp'⟩⟩
        · exact ih _ (hn ▸ hlt) y' v' rfl h' hp'
      · obtain ⟨v', hm', h'⟩ := tracks_move law h hg hm
        obtain ⟨_, _, _, _, _, _, _, _, hb | en⟩ := hm
        · subst b
          exact ⟨v, Sys.Reach.refl _, Or.inr ⟨v', y, hm', h', hy⟩⟩
        · exact progress_reach (Sys.Reach.move hm') (ih' v' (en.trans hn) h')

include law closed in
/-- From any initial history, a winning auxiliary run yields an ordinary
infinite marked run or a run that reaches a halt and then diverges. -/
theorem Possible.extract {σ : CfgX} {q : E.Q} {n : Nat}
    (hp : Possible M sem E F K (σ, q, n)) (D : Finset 𝔸) :
    (sys M sem E).Inf (D, σ, q) ∨
      ∃ y, (sys M sem E).Reach (D, σ, q) y ∧ F y.2.2 ∧ (sys M sem E).Div y := by
  by_cases hd : ∃ y, (sys M sem E).Reach (D, σ, q) y ∧ F y.2.2 ∧ (sys M sem E).Div y
  · exact Or.inr hd
  · refine Or.inl ⟨fun v => (sys M sem E).Reach (D, σ, q) v ∧
      ∃ x, Tracks (E := E) K x v ∧ Possible M sem E F K x,
      ⟨Sys.Reach.refl _, (σ, q, n), ⟨1, fun _ _ => rfl, by rw [one_smul, one_smul]⟩, hp⟩, ?_⟩
    rintro v ⟨hr, x, h, hx⟩
    obtain ⟨w, hw, hh | ⟨v', y, hm, h', hy⟩⟩ := progress law closed x.2.2 x v rfl h hx
    · exact (hd ⟨w, hr.trans hw, hh⟩).elim
    · exact ⟨w, v', hw, hm, (hr.trans hw).trans (Sys.Reach.move hm), y, h', hy⟩

end SSA.PoolBisim.Proofs
