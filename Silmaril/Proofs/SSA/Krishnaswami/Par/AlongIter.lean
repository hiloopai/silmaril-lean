module

public import Silmaril.SSA.Krishnaswami.Par.AlongIter.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/AlongIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Env

variable {𝔸 : Type*} [DecidableEq 𝔸] {W : Type*} [NomSepAlg 𝔸 W]

theorem Named.proof_flag {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    E.flag.Named G where
  frame := fun π hπ q => hN.frame π hπ (q : E.Q × Bool).1
  move := fun π hπ q N acc q' hm =>
    ⟨hN.move π hπ (q : E.Q × Bool).1 N acc (q' : E.Q × Bool).1 hm.1, hm.2⟩
  made := fun s q N acc q' hs hq hm π hπ => by
    have h1 := hN.made s (q : E.Q × Bool).1 N acc (q' : E.Q × Bool).1 hs
      (fun π hπ => congrArg Prod.fst (hq π hπ)) hm.1 π hπ
    exact Prod.ext h1 rfl

omit [DecidableEq 𝔸] [NomSepAlg 𝔸 W] in
theorem proof_supports_flag {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {s : Set 𝔸} {q : E.Q}
    (b : Bool) : Supports s (E.withFlag q b) ↔ Supports s q :=
  ⟨fun h π hπ => congrArg Prod.fst (h π hπ), fun h π hπ => Prod.ext (h π hπ) rfl⟩

end Env

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M} {c c' : X → Tree S.R (Y ⊕ X)} {sc : Finset 𝔸}

local notation "res" e:max => Tree.bind e (Sum.elim Tree.ret (Tree.dagger c))

section Plain

variable {E : Env 𝔸 W}

theorem AExits.proof_inv {Z : Type u} [Nominal 𝔸 Z] {D : Finset 𝔸} {e : Tree S.R Z} {h h' : W}
    {q q'' : E.Q} {B N : Finset 𝔸} {z : Z} (r : M.AExits E D e h q B N z h' q'') :
    (e = Tree.ret z ∧ B = ∅ ∧ N = ∅ ∧ h' = h ∧ q'' = q) ∨
    (∃ w B₀ e₁ w' h₁ B', Join h (E.frame q) w ∧ M.Step e w B₀ e₁ w' ∧ Join h₁ (E.frame q) w' ∧
      Disjoint B₀ D ∧ M.AExits E (D ∪ B₀) e₁ h₁ q B' N z h' q'' ∧ B = B₀ ∪ B') ∨
    (∃ N₀ acc q₀ w N', E.move q N₀ acc q₀ ∧ Join h (E.frame q₀) w ∧ Disjoint N₀ D ∧
      Disjoint N₀ (supp h) ∧ M.AExits E (D ∪ N₀) e h q₀ B N' z h' q'' ∧ N = N₀ ∪ N') := by
  cases r with
  | ret => exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
  | step hj hs hj' hd r => exact Or.inr (Or.inl ⟨_, _, _, _, _, _, hj, hs, hj', hd, r, rfl⟩)
  | move hm hj hd hdh r => exact Or.inr (Or.inr ⟨_, _, _, _, _, hm, hj, hd, hdh, r, rfl⟩)

theorem ARExits.proof_step {D : Finset 𝔸} {e e₁ : Tree S.R (Y ⊕ X)} {h h₁ w w' h' : W} {q q'' : E.Q}
    {B B' N : Finset 𝔸} {y : Y} (hj : Join h (E.frame q) w) (hs : M.Step e w B e₁ w')
    (hj' : Join h₁ (E.frame q) w') (hd : Disjoint B D)
    (r : M.ARExits c E (D ∪ B) e₁ h₁ q B' N y h' q'') :
    M.ARExits c E D e h q (B ∪ B') N y h' q'' := by
  cases r with
  | done e₁ => exact .done (AExits.step hj hs hj' hd e₁)
  | next e₁ r' =>
    rw [← Finset.union_assoc]
    refine .next (AExits.step hj hs hj' hd e₁) ?_
    rwa [Finset.union_assoc D] at r'

theorem ARExits.proof_move {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {h w h' : W} {q q' q'' : E.Q}
    {B N N' : Finset 𝔸} {y : Y} {acc : Bool} (hm : E.move q N acc q')
    (hj : Join h (E.frame q') w)
    (hd : Disjoint N D) (hdh : Disjoint N (supp h))
    (r : M.ARExits c E (D ∪ N) e h q' B N' y h' q'') :
    M.ARExits c E D e h q B (N ∪ N') y h' q'' := by
  cases r with
  | done e₁ => exact .done (AExits.move hm hj hd hdh e₁)
  | next e₁ r' =>
    rw [← Finset.union_assoc]
    refine .next (AExits.move hm hj hd hdh e₁) ?_
    convert r' using 1
    grind

theorem ARExits.proof_ret_inr {D : Finset 𝔸} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {x' : X}
    {y : Y} (r : M.ARExits c E D (c x') h q B N y h' q'') :
    M.ARExits c E D (Tree.ret (Sum.inr x')) h q B N y h' q'' := by
  have := ARExits.next (AExits.ret D (Sum.inr x') h q)
    (by rwa [Finset.union_empty, Finset.union_empty])
  rwa [Finset.empty_union, Finset.empty_union] at this

theorem ARExits.proof_silent {D : Finset 𝔸} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {x x' : X}
    {y : Y} (hs : Tree.Silent c x x') (r : M.ARExits c E D (c x') h q B N y h' q'') :
    M.ARExits c E D (c x) h q B N y h' q'' := by
  induction hs with
  | refl => exact r
  | step h1 _ ih => rw [h1]; exact (ih r).proof_ret_inr

theorem ARRuns.proof_step {D : Finset 𝔸} {e e₁ : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y}
    {h h₁ w w' h' : W} {q q' : E.Q} {B B' N : Finset 𝔸} (hj : Join h (E.frame q) w)
    (hs : M.Step e w B e₁ w') (hj' : Join h₁ (E.frame q) w') (hd : Disjoint B D)
    (r : M.ARRuns c E (D ∪ B) e₁ h₁ q B' N t' h' q') :
    M.ARRuns c E D e h q (B ∪ B') N t' h' q' := by
  cases r with
  | here r₁ => exact .here (ARuns.step hj hs hj' hd r₁)
  | next e₁ r' =>
    rw [← Finset.union_assoc]
    refine .next (AExits.step hj hs hj' hd e₁) ?_
    rwa [Finset.union_assoc D] at r'

theorem ARRuns.proof_move {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y} {h w h' : W}
    {q q₀ q' : E.Q} {B N N' : Finset 𝔸} {acc : Bool} (hm : E.move q N acc q₀)
    (hj : Join h (E.frame q₀) w) (hd : Disjoint N D) (hdh : Disjoint N (supp h))
    (r : M.ARRuns c E (D ∪ N) e h q₀ B N' t' h' q') :
    M.ARRuns c E D e h q B (N ∪ N') t' h' q' := by
  cases r with
  | here r₁ => exact .here (ARuns.move hm hj hd hdh r₁)
  | next e₁ r' =>
    rw [← Finset.union_assoc]
    refine .next (AExits.move hm hj hd hdh e₁) ?_
    convert r' using 1
    grind

theorem ARRuns.proof_ret_inr {D : Finset 𝔸} {t' : Tree S.R Y} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} {x' : X} (r : M.ARRuns c E D (c x') h q B N t' h' q') :
    M.ARRuns c E D (Tree.ret (Sum.inr x')) h q B N t' h' q' := by
  have := ARRuns.next (AExits.ret D (Sum.inr x') h q)
    (by rwa [Finset.union_empty, Finset.union_empty])
  rwa [Finset.empty_union, Finset.empty_union] at this

theorem ARRuns.proof_silent {D : Finset 𝔸} {t' : Tree S.R Y} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} {x x' : X} (hs : Tree.Silent c x x')
    (r : M.ARRuns c E D (c x') h q B N t' h' q') : M.ARRuns c E D (c x) h q B N t' h' q' := by
  induction hs with
  | refl => exact r
  | step h1 _ ih => rw [h1]; exact (ih r).proof_ret_inr

theorem ALoopDiv.proof_unfold {D : Finset 𝔸} {x : X} {h : W} {q : E.Q}
    (hl : M.ALoopDiv c E D x h q) : M.ARDiv c E D (c x) h q := by
  obtain ⟨𝓓, h0, hstep⟩ := hl
  rcases hstep D x h q h0 with h1 | ⟨B, N, x', h', q', e, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨B, N, x', h', q', e, 𝓓, h2, hstep⟩

theorem ARDiv.proof_loop {D : Finset 𝔸} {x : X} {h : W} {q : E.Q}
    (hr : M.ARDiv c E D (c x) h q) : M.ALoopDiv c E D x h q := by
  refine ⟨fun D x h q => M.ARDiv c E D (c x) h q, hr, ?_⟩
  rintro D x h q (h1 | ⟨B, N, x', h', q', e, hl⟩)
  · exact Or.inl h1
  · exact Or.inr ⟨B, N, x', h', q', e, hl.proof_unfold⟩

theorem ALoopDiv.proof_silent {D : Finset 𝔸} {x x' : X} {h : W} {q : E.Q}
    (hs : Tree.Silent c x x') (hl : M.ALoopDiv c E.still D x h q) :
    M.ALoopDiv c E.still D x' h q := by
  induction hs with
  | refl => exact hl
  | @step x x₁ x' h1 _ ih =>
    apply ih
    have hr := hl.proof_unfold
    rw [h1] at hr
    rcases hr with hd | ⟨B, N, x₂, h', q', e, hl'⟩
    · exact (ADiv.not_ret hd).elim
    · obtain ⟨rfl, hz, rfl⟩ := e.of_ret
      obtain rfl := Sum.inr.inj hz
      obtain ⟨rfl, rfl⟩ := e.runs.still_state
      rwa [Finset.union_empty, Finset.union_empty] at hl'

/-- What remains of a loop whose rounds do not end. -/
private def ALoopInv (M : Machine 𝔸 S W) (c : X → Tree S.R (Y ⊕ X)) (E : Env 𝔸 W)
    (sc : Finset 𝔸) (D : Finset 𝔸) (t : Tree S.R Y) (h : W) (q : E.Q) : Prop :=
  ∃ e : Tree S.R (Y ⊕ X), t = Tree.bind e (Sum.elim Tree.ret (Tree.dagger c)) ∧ sc ⊆ D ∧
    M.ARDiv c E.still D e h q

/-- A tree that is not `ret (inr _)`, with `ARDiv`: the rest of the loop is `⊥`, or there is a
step. -/
private theorem ARDiv.progress (hc : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸}
    {e : Tree S.R (Y ⊕ X)} {h : W} {q : E.Q} (hsc : sc ⊆ D) (hr : M.ARDiv c E.still D e h q)
    (hterm : ∀ x', e ≠ Tree.ret (Sum.inr x')) :
    res e = ⊥ ∨
      ∃ w B t' w' h', Join h (E.frame q) w ∧ M.Step (res e) w B t' w' ∧
        Join h' (E.frame q) w' ∧ Disjoint B D ∧ ALoopInv M c E sc (D ∪ B) t' h' q := by
  have hd := hc.resume
  rcases hr with hdiv | ⟨B, N, x', h', q', ex, hl⟩
  · rcases hdiv.unfold with rfl | ⟨w, B, e₁, w', h₁, hj, hs, hj', hdis, hd'⟩
    · exact Or.inl (Tree.bot_bind _)
    · exact Or.inr ⟨w, B, _, w', h₁, hj, hs.bind hd (hdis.mono_right hsc), hj',
        hdis, e₁, rfl, hsc.trans Finset.subset_union_left, Or.inl hd'⟩
  · rcases ex.proof_inv with ⟨rfl, -⟩ | ⟨w, B₀, e₁, w', h₁, B', hj, hs, hj', hdis, ex', rfl⟩ |
      ⟨N₀, acc, q₀, w, N', hm, -⟩
    · exact (hterm x' rfl).elim
    · refine Or.inr ⟨w, B₀, _, w', h₁, hj, hs.bind hd (hdis.mono_right hsc), hj',
        hdis, e₁, rfl, hsc.trans Finset.subset_union_left, Or.inr ⟨B', N, x', h', q', ex', ?_⟩⟩
      rwa [Finset.union_assoc D]
    · exact hm.elim

theorem ALoopDiv.proof_div (hc : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} {x : X} {h : W}
    {q : E.Q} (hsc : sc ⊆ D) (hl : M.ALoopDiv c E.still D x h q) :
    M.ADiv E D (Tree.dagger c x) h q := by
  refine ADiv.coind (ALoopInv M c E sc) ⟨c x, Tree.dagger_fix c x, hsc, hl.proof_unfold⟩ ?_
  rintro D t h q ⟨e, rfl, hsc, hr⟩
  by_cases hx : ∃ x', e = Tree.ret (Sum.inr x')
  · obtain ⟨x', rfl⟩ := hx
    rcases hr with hdiv | ⟨B, N, x₂, h', q', ex, hl⟩
    · exact (ADiv.not_ret hdiv).elim
    · rcases ex.proof_inv with ⟨hz, rfl, rfl, rfl, rfl⟩ |
        ⟨w, B₀, e₁, w', h₁, B', hj, hs, -⟩ | ⟨N₀, acc, q₀, w, N', hm, -⟩
      · obtain rfl := Sum.inr.inj (Tree.ret_inj hz)
        rw [Finset.union_empty, Finset.union_empty] at hl
        by_cases hbot : Tree.dagger c x' = ⊥
        · left
          rw [Tree.ret_bind]
          exact hbot
        · obtain ⟨x'', hsil, hterm, heq⟩ := Tree.dagger_ne_bot hbot
          have e1 : res (Tree.ret (Sum.inr x')) = res (c x'') := by
            rw [Tree.ret_bind]
            exact heq.trans (Tree.dagger_fix c x'')
          rw [e1]
          exact ARDiv.progress hc hsc (hl.proof_silent hsil).proof_unfold hterm
      · exact (M.not_step_ret hs).elim
      · exact hm.elim
  · exact ARDiv.progress hc hsc hr fun x' h => hx ⟨x', h⟩

theorem ARuns.proof_flag {Z : Type u} [Nominal 𝔸 Z] {D : Finset 𝔸} {t t' : Tree S.R Z} {h h' : W}
    {q q' : E.Q} {B N : Finset 𝔸} (r : M.ARuns E D t h q B N t' h' q') :
    ∀ b : Bool, ∃ b' : Bool, M.ARuns E.flag D t h ((q, b) : E.Q × Bool) B N t' h'
      ((q', b') : E.Q × Bool) ∧ (b = true → b' = true) := by
  induction r with
  | refl D t h q => exact fun b => ⟨b, ARuns.refl (E := E.flag) D t h _, id⟩
  | step hj hs hj' hd _ ih =>
    intro b
    obtain ⟨b', r', hb⟩ := ih b
    exact ⟨b', ARuns.step (E := E.flag) hj hs hj' hd r', hb⟩
  | @move D t t'' h w h'' q q' q'' B N N' acc hm hj hd hdh _ ih =>
    intro b
    obtain ⟨b', r', hb⟩ := ih (b || acc)
    exact ⟨b', ARuns.move (E := E.flag) (q := ((q, b) : E.Q × Bool))
      (q' := ((q', b || acc) : E.Q × Bool)) ⟨hm, rfl⟩ hj hd hdh r',
      fun h => hb (by rw [h, Bool.true_or])⟩

theorem ARuns.proof_flag_marked {Z : Type u} [Nominal 𝔸 Z] {D : Finset 𝔸} {t t₁ t' : Tree S.R Z}
    {h h₁ h' w : W} {q q₁ q₂ q' : E.Q} {B₁ N₁ N₀ B₂ N₂ : Finset 𝔸}
    (r₁ : M.ARuns E D t h q B₁ N₁ t₁ h₁ q₁) (hm : E.move q₁ N₀ true q₂)
    (hj : Join h₁ (E.frame q₂) w) (hd : Disjoint N₀ (D ∪ B₁ ∪ N₁)) (hdh : Disjoint N₀ (supp h₁))
    (r₂ : M.ARuns E (D ∪ B₁ ∪ N₁ ∪ N₀) t₁ h₁ q₂ B₂ N₂ t' h' q') :
    M.ARuns E.flag D t h ((q, false) : E.Q × Bool) (B₁ ∪ B₂) (N₁ ∪ (N₀ ∪ N₂)) t' h'
      ((q', true) : E.Q × Bool) := by
  obtain ⟨b₁, r₁', -⟩ := r₁.proof_flag false
  obtain ⟨b₂, r₂', hb₂⟩ := r₂.proof_flag true
  obtain rfl := hb₂ rfl
  exact r₁'.trans (ARuns.move (E := E.flag) (q := ((q₁, b₁) : E.Q × Bool))
    (q' := ((q₂, true) : E.Q × Bool)) ⟨hm, (Bool.or_true b₁).symm⟩ hj hd hdh r₂')

theorem ARuns.proof_of_flag {Z : Type u} [Nominal 𝔸 Z] {D : Finset 𝔸} {t t' : Tree S.R Z} {h h' : W}
    {q q' : E.flag.Q} {B N : Finset 𝔸} (r : M.ARuns E.flag D t h q B N t' h' q') :
    M.ARuns E D t h (q : E.Q × Bool).1 B N t' h' (q' : E.Q × Bool).1 := by
  induction r with
  | refl D t h q => exact ARuns.refl (E := E) D t h _
  | step hj hs hj' hd _ ih => exact ARuns.step (E := E) hj hs hj' hd ih
  | move hm hj hd hdh _ ih => exact ARuns.move (E := E) hm.1 hj hd hdh ih

theorem ARuns.proof_marked {Z : Type u} [Nominal 𝔸 Z] {D : Finset 𝔸} {t t' : Tree S.R Z} {h h' : W}
    {q q' : E.flag.Q} {B N : Finset 𝔸} (r : M.ARuns E.flag D t h q B N t' h' q') :
    (q' : E.Q × Bool).2 = true → (q : E.Q × Bool).2 = true ∨
      ∃ s₁ s₂, (M.asys E).Reach (D, t, h, (q : E.Q × Bool).1) s₁ ∧
        (M.asys E).move s₁ true s₂ ∧
        (M.asys E).Reach s₂ (D ∪ B ∪ N, t', h', (q' : E.Q × Bool).1) := by
  induction r with
  | refl D t h q => exact fun hb => Or.inl hb
  | @step D t t₁ t' h h₁ w w' h' q q' B B' N hj hs hj' hd r ih =>
    intro hb
    rcases ih hb with h1 | ⟨s₁, s₂, r₁, hmv, r₂⟩
    · exact Or.inl h1
    · have e : D ∪ (B ∪ B') ∪ N = D ∪ B ∪ B' ∪ N := by grind
      rw [e]
      have hst : (M.asys E).step (D, t, h, (q : E.Q × Bool).1)
          (D ∪ B, t₁, h₁, (q : E.Q × Bool).1) :=
        (asys_step_iff (M := M)).2 ⟨w, B, w', hj, hs, hj', hd, rfl, rfl⟩
      exact Or.inr ⟨s₁, s₂, (Sys.Reach.step hst).trans r₁, hmv, r₂⟩
  | @move D t t' h w h' q q₀ q' B N N' acc hm hj hd hdh r ih =>
    intro hb
    have e : D ∪ B ∪ (N ∪ N') = D ∪ N ∪ B ∪ N' := by grind
    rw [e]
    have hmv₀ : (M.asys E).move (D, t, h, (q : E.Q × Bool).1) acc
        (D ∪ N, t, h, (q₀ : E.Q × Bool).1) :=
      (asys_move_iff (M := M)).2 ⟨N, w, hm.1, hj, hd, hdh, rfl, rfl, rfl⟩
    rcases ih hb with h1 | ⟨s₁, s₂, r₁, hmv, r₂⟩
    · by_cases hq : (q : E.Q × Bool).2 = true
      · exact Or.inl hq
      · have hacc : acc = true := by
          have h2 := hm.2
          rw [h1] at h2
          rcases Bool.or_eq_true_iff.1 h2.symm with h3 | h3
          · exact (hq h3).elim
          · exact h3
        subst hacc
        exact Or.inr ⟨_, _, Sys.Reach.refl _, hmv₀, r.proof_of_flag.reach⟩
    · exact Or.inr ⟨s₁, s₂, (Sys.Reach.move hmv₀).trans r₁, hmv, r₂⟩

theorem AExits.proof_dagger_next (hc : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} {x x' : X}
    {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} (hsc : sc ⊆ D)
    (e : M.AExits E D (c x) h q B N (Sum.inr x') h' q') :
    M.ARuns E D (Tree.dagger c x) h q B N (Tree.dagger c x') h' q' := by
  have := e.bind_ret hc.resume hsc
  rwa [← Tree.dagger_fix] at this

theorem proof_rsys_reach (hc : FunSupports (↑sc : Set 𝔸) c) {u u' : Finset 𝔸 × X × W × E.Q}
    (hr : (M.rsys c E).Reach u u') (hsc : sc ⊆ u.1) :
    sc ⊆ u'.1 ∧ (M.asys E).Reach (u.1, Tree.dagger c u.2.1, u.2.2.1, u.2.2.2)
      (u'.1, Tree.dagger c u'.2.1, u'.2.2.1, u'.2.2.2) := by
  induction hr with
  | refl => exact ⟨hsc, Sys.Reach.refl _⟩
  | @tail u₁ u₂ _ ht ih =>
    obtain ⟨hsc₁, r₁⟩ := ih
    rcases ht with hf | ⟨b, B, N, e, hD⟩
    · exact hf.elim
    · have r₂ := (AExits.proof_dagger_next hc hsc₁ (e.runs.proof_of_flag.exits rfl)).reach
      rw [← hD] at r₂
      exact ⟨by rw [hD]; exact hsc₁.trans (Finset.subset_union_left.trans
        Finset.subset_union_left), r₁.trans r₂⟩

theorem proof_rsys_inf (hc : FunSupports (↑sc : Set 𝔸) c) {u : Finset 𝔸 × X × W × E.Q}
    (hi : (M.rsys c E).Inf u) (hsc : sc ⊆ u.1) :
    M.AInfs E u.1 (Tree.dagger c u.2.1) u.2.2.1 u.2.2.2 := by
  refine Sys.inf_of_weak (U := M.rsys c E) (V := M.asys E)
    (R := fun u v => sc ⊆ u.1 ∧ v = (u.1, Tree.dagger c u.2.1, u.2.2.1, u.2.2.2)) ?_ ?_
    ⟨hsc, rfl⟩ hi
  · rintro u _ u' ⟨hsc, rfl⟩ hr
    obtain ⟨hsc', r⟩ := proof_rsys_reach hc hr hsc
    exact ⟨_, r, hsc', rfl⟩
  · rintro u _ u' ⟨hsc, rfl⟩ ⟨B, N, e, hD⟩
    rcases e.runs.proof_marked rfl with h0 | ⟨s₁, s₂, r₁, hmv, r₂⟩
    · exact (Bool.false_ne_true h0).elim
    · have hS := asys_bind (M := M) (E := E) hc.resume
      obtain ⟨v₁, hv₁, hR₁⟩ := hS.reach (v := (u.1, Tree.dagger c u.2.1, u.2.2.1, u.2.2.2))
        ⟨hsc, by rw [Tree.dagger_fix]⟩ r₁
      obtain ⟨b', v₂, hv₂, hb', hR₂⟩ := hS.move _ _ _ _ hR₁ hmv
      obtain rfl := hb' rfl
      obtain ⟨v₃, hv₃, hsc₃, rfl⟩ := hS.reach hR₂ r₂
      refine ⟨v₁, v₂, _, hv₁, hv₂, hv₃, ?_, ?_⟩
      · rw [hD]
        exact hsc₃
      · rw [hD]
        show _ = (_, Tree.dagger c u'.2.1, _, _)
        rw [Tree.ret_bind]
        rfl

end Plain

section Named

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

theorem AExits.proof_rounds (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} {t : Tree S.R Y} {h h' : W} {q q'' : E.Q}
    {B N : Finset 𝔸} {y : Y} (r : M.AExits E D t h q B N y h' q'') :
    ∀ e : Tree S.R (Y ⊕ X), t = res e → AKnown E D e h q → sc ⊆ D →
      M.ARExits c E D e h q B N y h' q'' := by
  induction r with
  | ret D y h q =>
    intro e he k hsc
    refine res_normal (t := Tree.ret y) (G := fun e => M.ARExits c E D e h q ∅ ∅ y h q) hc hsc
      (fun h => Tree.bot_ne_ret y h.symm) (fun x' x'' hsil r => (ARExits.proof_silent hsil r).proof_ret_inr)
      ?_ e D he k.tree subset_rfl
    intro e s he _ _ hterm
    rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at he
      exact (Tree.bot_ne_ret y he.symm).elim
    · cases z with
      | inl y' =>
        rw [Tree.ret_bind] at he
        obtain rfl : y = y' := Tree.ret_inj he
        exact .done (AExits.ret _ _ _ _)
      | inr x' => exact (hterm x' rfl).elim
    · rw [Tree.bind_node] at he
      exact (Tree.ret_ne_node y a _ he).elim
  | @step D t t' h h' w w' h'' q q'' B B' N y hj hs hj' hdis _ ih =>
    intro e he k hsc
    refine res_normal (t := t) (G := fun e => M.ARExits c E D e h q (B ∪ B') N y h'' q'') hc hsc
      (by rintro rfl; exact M.not_step_bot hs)
      (fun x' x'' hsil r => (ARExits.proof_silent hsil r).proof_ret_inr) ?_ e D he k.tree subset_rfl
    intro e s he hse hsD hterm
    subst he
    rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at hs
      exact (M.not_step_bot hs).elim
    · cases z with
      | inl y' =>
        rw [Tree.ret_bind] at hs
        exact (M.not_step_ret hs).elim
      | inr x' => exact (hterm x' rfl).elim
    · obtain ⟨b, rfl, hs'⟩ := hs.of_bind_node hse (hdis.mono_right hsD)
      have k' : AKnown E D (Tree.node a κ) h q :=
        ⟨k.env, hse.mono (Finset.coe_subset.2 hsD), k.part, k.state⟩
      exact ARExits.proof_step hj hs' hj' hdis
        (ih (κ b) rfl (k'.step hI hW hj hs' hj') (hsc.trans Finset.subset_union_left))
  | @move D t h w h'' q q' q'' B N N' y acc hm hj hdis hdh _ ih =>
    intro e he k hsc
    exact ARExits.proof_move hm hj hdis hdh (ih e he (k.move hm) (hsc.trans Finset.subset_union_left))

theorem ARuns.proof_rounds (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} {t t' : Tree S.R Y} {h h' : W}
    {q q' : E.Q} {B N : Finset 𝔸} (r : M.ARuns E D t h q B N t' h' q') :
    ∀ e : Tree S.R (Y ⊕ X), t = res e → AKnown E D e h q → sc ⊆ D →
      M.ARRuns c E D e h q B N t' h' q' := by
  induction r with
  | refl D t h q =>
    intro e he _ _
    subst he
    exact .here (ARuns.refl D e h q)
  | @step D t t₁ t' h h₁ w w' h' q q' B B' N hj hs hj' hdis _ ih =>
    intro e he k hsc
    refine res_normal (t := t) (G := fun e => M.ARRuns c E D e h q (B ∪ B') N t' h' q') hc hsc
      (by rintro rfl; exact M.not_step_bot hs)
      (fun x' x'' hsil r => (ARRuns.proof_silent hsil r).proof_ret_inr) ?_ e D he k.tree subset_rfl
    intro e s he hse hsD hterm
    subst he
    rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind] at hs
      exact (M.not_step_bot hs).elim
    · cases z with
      | inl y' =>
        rw [Tree.ret_bind] at hs
        exact (M.not_step_ret hs).elim
      | inr x' => exact (hterm x' rfl).elim
    · obtain ⟨b, rfl, hs'⟩ := hs.of_bind_node hse (hdis.mono_right hsD)
      have k' : AKnown E D (Tree.node a κ) h q :=
        ⟨k.env, hse.mono (Finset.coe_subset.2 hsD), k.part, k.state⟩
      exact ARRuns.proof_step hj hs' hj' hdis
        (ih (κ b) rfl (k'.step hI hW hj hs' hj') (hsc.trans Finset.subset_union_left))
  | @move D t t' h w h' q q₀ q' B N N' acc hm hj hdis hdh _ ih =>
    intro e he k hsc
    exact ARRuns.proof_move hm hj hdis hdh (ih e he (k.move hm) (hsc.trans Finset.subset_union_left))

theorem ADiv.proof_rounds (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} {x : X} {h : W} {q : E.Q}
    (hd : M.ADiv E D (Tree.dagger c x) h q) (hsc : sc ∪ supp x ⊆ D) (hh : supp h ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) : M.ALoopDiv c E.still D x h q := by
  refine ⟨fun D x h (q : E.Q) => M.ADiv E D (Tree.dagger c x) h q ∧ sc ∪ supp x ⊆ D ∧
    supp h ⊆ D ∧ E.Named D ∧ Supports (↑D : Set 𝔸) q, ⟨hd, hsc, hh, hN, hq⟩, ?_⟩
  rintro D x h q ⟨hd, hsc, hh, hN, hq⟩
  have kn : AKnown E D (c x) h q := ⟨hN, (hc.apply x).mono (Finset.coe_subset.2 hsc), hh, hq⟩
  rw [Tree.dagger_fix] at hd
  rcases ADiv.of_bind hI hW kn hd with h1 | ⟨B₁, z, h₁, e₁, hd₁⟩
  · exact Or.inl h1
  · have k₁ := e₁.known hI hW kn.still
    cases z with
    | inl y => exact (ADiv.not_ret (x := y) hd₁).elim
    | inr x' =>
      refine Or.inr ⟨B₁, ∅, x', h₁, q, e₁, ?_, ?_, k₁.part, hN.mono ?_, k₁.state⟩
      · rw [Finset.union_empty]
        exact hd₁
      · exact Finset.union_subset ((Finset.subset_union_left.trans hsc).trans
          (Finset.subset_union_left.trans Finset.subset_union_left))
          (supp_subset_of_supports_ret_inr k₁.tree)
      · exact Finset.subset_union_left.trans Finset.subset_union_left

/-- The names of the head of a round are known. -/
private def RKnown (sc : Finset 𝔸) (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q]
    (u : Finset 𝔸 × X × W × E.Q) : Prop :=
  sc ∪ supp u.2.1 ⊆ u.1 ∧ supp u.2.2.1 ⊆ u.1 ∧ E.Named u.1 ∧ Supports (↑u.1 : Set 𝔸) u.2.2.2

/-- A run of rounds to a configuration, a marked move, and an infinite run of the loop from
there: a run of rounds to a round with an infinite run or that exits the loop to one, or a run
of rounds, a marked round, and an infinite run of the loop from the head of the next. -/
private theorem ARRuns.inf_step (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)}
    {t₁ : Tree S.R Y} {h h₁ : W} {q q₁ : E.Q} {B N : Finset 𝔸}
    (r : M.ARRuns c E D e h q B N t₁ h₁ q₁) :
    ∀ x, e = c x → RKnown sc E (D, x, h, q) → ∀ N₀ q₂ w, E.move q₁ N₀ true q₂ →
      Join h₁ (E.frame q₂) w → Disjoint N₀ (D ∪ B ∪ N) → Disjoint N₀ (supp h₁) →
      M.AInfs E (D ∪ B ∪ N ∪ N₀) t₁ h₁ q₂ →
      (∃ u₁, (M.rsys c E).Reach (D, x, h, q) u₁ ∧ M.ATerm c E u₁) ∨
      ∃ u₁ u₂, (M.rsys c E).Reach (D, x, h, q) u₁ ∧ (M.rsys c E).move u₁ true u₂ ∧
        M.AInfs E u₂.1 (Tree.dagger c u₂.2.1) u₂.2.2.1 u₂.2.2.2 ∧ RKnown sc E u₂ := by
  induction r with
  | @here D e e' h h₁ q q₁ B N r₁ =>
    rintro x rfl ⟨hsc, hh, hN, hq⟩ N₀ q₂ w hmv hj hd hdh hi
    have kn : AKnown E D (c x) h q := ⟨hN, (hc.apply x).mono (Finset.coe_subset.2 hsc), hh, hq⟩
    rcases AInfs.of_bind hI hW ((r₁.known hI hW kn).move hmv) hi with
      h1 | ⟨B₂, N₂, z, h₂, q₃, e₂, hi₂⟩
    · exact Or.inl ⟨_, Sys.Reach.refl _, Or.inl (r₁.infs (AInfs.move hmv hj hd hdh h1))⟩
    · have ef := (r₁.trans (ARuns.move hmv hj hd hdh e₂.runs)).exits rfl
      have eD : D ∪ B ∪ N ∪ N₀ ∪ B₂ ∪ N₂ = D ∪ (B ∪ B₂) ∪ (N ∪ (N₀ ∪ N₂)) := by grind
      rw [eD] at hi₂
      cases z with
      | inl y => exact Or.inl ⟨_, Sys.Reach.refl _, Or.inr ⟨_, _, y, h₂, q₃, ef, hi₂⟩⟩
      | inr x₂ =>
        have k₂ := ef.known hI hW kn
        refine Or.inr ⟨_, (D ∪ (B ∪ B₂) ∪ (N ∪ (N₀ ∪ N₂)), x₂, h₂, q₃), Sys.Reach.refl _,
          ⟨_, _, (r₁.proof_flag_marked hmv hj hd hdh e₂.runs).exits rfl, rfl⟩, hi₂, ?_, k₂.part,
          k₂.env, k₂.state⟩
        exact Finset.union_subset ((Finset.subset_union_left.trans hsc).trans
          (Finset.subset_union_left.trans Finset.subset_union_left))
          (supp_subset_of_supports_ret_inr k₂.tree)
  | @next D e t₁ h h' h₁ q q' q₁ B₁ N₁ B₂ N₂ x' e₁ _ ih =>
    rintro x rfl ⟨hsc, hh, hN, hq⟩ N₀ q₂ w hmv hj hd hdh hi
    have kn : AKnown E D (c x) h q := ⟨hN, (hc.apply x).mono (Finset.coe_subset.2 hsc), hh, hq⟩
    have k₁ := e₁.known hI hW kn
    have eD : D ∪ (B₁ ∪ B₂) ∪ (N₁ ∪ N₂) = D ∪ B₁ ∪ N₁ ∪ B₂ ∪ N₂ := by grind
    rw [eD] at hd hi
    have hk' : RKnown sc E (D ∪ B₁ ∪ N₁, x', h', q') :=
      ⟨Finset.union_subset ((Finset.subset_union_left.trans hsc).trans
        (Finset.subset_union_left.trans Finset.subset_union_left))
        (supp_subset_of_supports_ret_inr k₁.tree), k₁.part, k₁.env, k₁.state⟩
    obtain ⟨b, r₁, -⟩ := e₁.runs.proof_flag false
    have hm₁ : (M.rsys c E).Reach (D, x, h, q) (D ∪ B₁ ∪ N₁, x', h', q') :=
      Sys.Reach.move (b := b) ⟨B₁, N₁, r₁.exits rfl, rfl⟩
    rcases ih x' rfl hk' N₀ q₂ w hmv hj hd hdh hi with ⟨u₁, hr, ht⟩ | ⟨u₁, u₂, hr, hm, hi', hk⟩
    · exact Or.inl ⟨u₁, hm₁.trans hr, ht⟩
    · exact Or.inr ⟨u₁, u₂, hm₁.trans hr, hm, hi', hk⟩

theorem AInfs.proof_rounds (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} {x : X} {h : W} {q : E.Q}
    (hi : M.AInfs E D (Tree.dagger c x) h q) (hsc : sc ∪ supp x ⊆ D) (hh : supp h ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) :
    (M.rsys c E).Inf (D, x, h, q) ∨
      ∃ u₁, (M.rsys c E).Reach (D, x, h, q) u₁ ∧ M.ATerm c E u₁ := by
  by_cases hT : ∃ u₁, (M.rsys c E).Reach (D, x, h, q) u₁ ∧ M.ATerm c E u₁
  · exact Or.inr hT
  · refine Or.inl ⟨fun u => M.AInfs E u.1 (Tree.dagger c u.2.1) u.2.2.1 u.2.2.2 ∧ RKnown sc E u ∧
      ¬ ∃ u₁, (M.rsys c E).Reach u u₁ ∧ M.ATerm c E u₁, ⟨hi, ⟨hsc, hh, hN, hq⟩, hT⟩, ?_⟩
    rintro ⟨D, x, h, q⟩ ⟨hi, hk, hT⟩
    obtain ⟨B, N, t₁, h₁, q₁, N₀, q₂, w, r, hmv, hj, hd, hdh, hi'⟩ := hi.unfold
    have kn : AKnown E D (c x) h q :=
      ⟨hk.2.2.1, (hc.apply x).mono (Finset.coe_subset.2 hk.1), hk.2.1, hk.2.2.2⟩
    have rr := r.proof_rounds hI hW hc (c x) (Tree.dagger_fix c x) kn
      (Finset.subset_union_left.trans hk.1)
    rcases rr.inf_step hI hW hc x rfl hk N₀ q₂ w hmv hj hd hdh hi' with
      hT' | ⟨u₁, u₂, hr, hm, hi₂, hk₂⟩
    · exact (hT hT').elim
    · exact ⟨u₁, u₂, hr, hm, hi₂, hk₂, fun ⟨u₃, hr₃, ht₃⟩ =>
        hT ⟨u₃, (hr.trans (Sys.Reach.move hm)).trans hr₃, ht₃⟩⟩

theorem ALoopDiv.proof_smul (hE : M.Equivariant) (hc : FunSupports (↑sc : Set 𝔸) c) {G : Finset 𝔸}
    (hN : E.Named G) (hsc : sc ⊆ G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸}
    {x : X} {h : W} {q : E.Q} (hl : M.ALoopDiv c E D x h q) :
    M.ALoopDiv c E (D.map π.toEmbedding) (π • x) (π • h) (π • q) := by
  have hcπ : ∀ x, π • c x = c (π • x) := hc π fun a ha => hπ a (hsc (Finset.mem_coe.1 ha))
  refine ⟨fun D₁ x₁ h₁ q₁ => ∃ D x h q, D₁ = D.map π.toEmbedding ∧ x₁ = π • x ∧ h₁ = π • h ∧
    q₁ = π • q ∧ M.ALoopDiv c E D x h q, ⟨D, x, h, q, rfl, rfl, rfl, rfl, hl⟩, ?_⟩
  rintro _ _ _ _ ⟨D, x, h, q, rfl, rfl, rfl, rfl, hl⟩
  rcases hl.proof_unfold with hd | ⟨B, N, x', h', q', e, hl'⟩
  · left
    have := hd.smul hE hN hπ
    rwa [hcπ] at this
  · right
    have e' := e.smul hE hN hπ
    rw [hcπ, Sum.smul_inr] at e'
    exact ⟨_, _, _, _, _, e', D ∪ B ∪ N, x', h', q',
      by rw [Finset.map_union, Finset.map_union], rfl, rfl, rfl, hl'⟩

end Named

section Dagger

variable {s : Finset 𝔸} {J : X → W → Prop} {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The image of a set by a product of permutations. -/
private theorem map_mul_perm (ρ π : FinPerm 𝔸) (B : Finset 𝔸) :
    B.map (ρ * π).toEmbedding = (B.map π.toEmbedding).map ρ.toEmbedding := by
  ext a
  rw [FinPerm.mem_map, FinPerm.mem_map, FinPerm.mem_map, mul_inv_rev, FinPerm.mul_apply]

theorem AExits.proof_agree {Z : Type u} [Nominal 𝔸 Z] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {s₀ : Finset 𝔸} {t t' : Tree S.R Z} {h : W}
    (hag : M.AgreeNom s₀ t t' h) (ht : Supports (↑s₀ : Set 𝔸) t)
    (ht' : Supports (↑s₀ : Set 𝔸) t') (hh : supp h ⊆ s₀) {G D D' : Finset 𝔸} {q : E.Q}
    (hsG : s₀ ⊆ G) (hN : E.Named G) (hq : Supports (↑G : Set 𝔸) q) (hf : E.Fits h q)
    (hG : G ⊆ D) (hG' : G ⊆ D') {B N : Finset 𝔸} {z : Z} {h₁ : W} {q₁ : E.Q}
    (e : M.AExits E D t h q B N z h₁ q₁) :
    ∃ (ρ : FinPerm 𝔸) (B' G₁ : Finset 𝔸), (∀ a ∈ G, ρ a = a) ∧
      M.AExits E D' t' h q B' (N.map ρ.toEmbedding) (ρ • z) (ρ • h₁) (ρ • q₁) ∧
      M.AExit s₀ t h (ρ • z) (ρ • h₁) ∧ G ⊆ G₁ ∧
      AKnown E G₁ (Tree.ret (ρ • z) : Tree S.R Z) (ρ • h₁) (ρ • q₁) ∧
      G₁ ⊆ (D ∪ B ∪ N).map ρ.toEmbedding ∧ G₁ ⊆ D' ∪ B' ∪ N.map ρ.toEmbedding := by
  have kG : AKnown E G t h q := ⟨hN, ht.mono (Finset.coe_subset.2 hsG), hh.trans hsG, hq⟩
  have kG' : AKnown E G t' h q := ⟨hN, ht'.mono (Finset.coe_subset.2 hsG), hh.trans hsG, hq⟩
  have hsD' : s₀ ⊆ D' := hsG.trans hG'
  have hN' : E.Named D' := hN.mono hG'
  have hq' : Supports (↑D' : Set 𝔸) q := hq.mono (Finset.coe_subset.2 hG')
  obtain ⟨ρ, hρG, e'⟩ := e.rename hE kG hG D'
  have ho' := (hag.exits E D' q hsD' hN' hq' hf _ _ _).1 ⟨_, _, _, e', rfl⟩
  obtain ⟨B', e'', -, -⟩ := ho'.exact hE (kG'.mono hG') e'.disjoint ∅
  have k₁ := e.known hI hW (kG.mono hG)
  have k₁'' := e''.known hI hW (kG'.mono hG')
  have hz : supp (ρ • z) ⊆ (D ∪ B ∪ N).map ρ.toEmbedding := by
    rw [← map_supp]
    exact Finset.map_subset_map.2 k₁.supp_ret
  have hh₁ : supp (ρ • h₁) ⊆ (D ∪ B ∪ N).map ρ.toEmbedding := by
    rw [← map_supp]
    exact Finset.map_subset_map.2 k₁.part
  have hGρ : G ⊆ (D ∪ B ∪ N).map ρ.toEmbedding :=
    FinPerm.subset_map_of_fixes hρG
      (hG.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hNρ : N.map ρ.toEmbedding ⊆ (D ∪ B ∪ N).map ρ.toEmbedding :=
    Finset.map_subset_map.2 Finset.subset_union_right
  have hGG₁ : G ⊆ G ∪ N.map ρ.toEmbedding ∪ supp (ρ • z) ∪ supp (ρ • h₁) :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  refine ⟨ρ, B', G ∪ N.map ρ.toEmbedding ∪ supp (ρ • z) ∪ supp (ρ • h₁), hρG, e'',
    ⟨E, inferInstance, D', q, _, _, _, hsD', hN', hq', hf, e'⟩, hGG₁,
    ⟨hN.mono hGG₁, ?_, Finset.subset_union_right, ?_⟩, ?_, ?_⟩
  · intro σ hσ
    rw [Tree.smul_ret, smul_eq_of_fixes_supp (fun a ha => hσ a (Finset.mem_coe.2
      (Finset.mem_union_left _ (Finset.mem_union_right _ ha))))]
  · exact (e''.state_supports hN hq).mono (Finset.coe_subset.2
      (Finset.subset_union_left.trans Finset.subset_union_left))
  · exact Finset.union_subset (Finset.union_subset (Finset.union_subset hGρ hNρ) hz) hh₁
  · have h1 := k₁''.supp_ret
    have h2 := k₁''.part
    intro a ha
    have h1' := @h1 a
    have h2' := @h2 a
    have hG'' := @hG' a
    simp only [Finset.mem_union] at ha h1' h2' ⊢
    grind

theorem AExits.proof_round_smul (hE : M.Equivariant) (hc : FunSupports (↑sc : Set 𝔸) c)
    {G : Finset 𝔸} (hN : E.Named G) (hsc : sc ⊆ G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a)
    {D : Finset 𝔸} {x x' : X} {h h' : W} {q q' : E.Q} {b : Bool} {B N : Finset 𝔸}
    (e : M.AExits E.flag D (c x) h (E.withFlag q false) B N (Sum.inr x') h'
      (E.withFlag q' b)) :
    M.AExits E.flag (D.map π.toEmbedding) (c (π • x)) (π • h) (E.withFlag (π • q) false)
      (B.map π.toEmbedding) (N.map π.toEmbedding) (Sum.inr (π • x')) (π • h')
      (E.withFlag (π • q') b) := by
  have e' := e.smul hE hN.proof_flag hπ
  rwa [hc π (fun a ha => hπ a (hsc (Finset.mem_coe.1 ha))), Sum.smul_inr] at e'

theorem ARExits.proof_agree (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑s : Set 𝔸) c) (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {y : Y}
    (r : M.ARExits c E D e h q B N y h' q'') :
    ∀ x, e = c x → J x h → s ∪ supp x ∪ supp h ⊆ D → E.Named D → Supports (↑D : Set 𝔸) q →
      E.Fits h q → M.AExitsTo E D (Tree.dagger c' x) h q N q'' (Res.mk B (y, h')) := by
  have hk := hc'.resume
  induction r with
  | @done D e h h' q q'' B N y e₁ =>
    rintro x rfl hx hsD hN hq hf
    have hsx : s ∪ supp x ⊆ D := Finset.subset_union_left.trans hsD
    have kn' : AKnown E D (c' x) h q :=
      ⟨hN, (hc'.apply x).mono (Finset.coe_subset.2 hsx), Finset.subset_union_right.trans hsD, hq⟩
    have ho' := ((hcc x h hx).exits E D q hsD hN hq hf N q'' _).1 ⟨B, Sum.inl y, h', e₁, rfl⟩
    have := AExitsTo.bind_of hE hI hW hk kn' (Finset.subset_union_left.trans hsx) e₁.disjoint ho'
      (show M.AExits E _ (Sum.elim Tree.ret (Tree.dagger c') (Sum.inl y)) h' q'' ∅ ∅ y h' q''
        from AExits.ret _ y h' q'')
    rwa [← Tree.dagger_fix, Finset.union_empty, Finset.union_empty] at this
  | @next D e h h₁ h' q q₁ q'' B₁ N₁ B₂ N₂ x' y e₁ _ ih =>
    rintro x rfl hx hsD hN hq hf
    have hsx : s ∪ supp x ⊆ D := Finset.subset_union_left.trans hsD
    have hhD : supp h ⊆ D := Finset.subset_union_right.trans hsD
    have kn : AKnown E D (c x) h q := ⟨hN, (hc.apply x).mono (Finset.coe_subset.2 hsx), hhD, hq⟩
    have kn' : AKnown E D (c' x) h q :=
      ⟨hN, (hc'.apply x).mono (Finset.coe_subset.2 hsx), hhD, hq⟩
    have k₁ := e₁.known hI hW kn
    have hx' : J x' h₁ := hJ x h x' h₁ hx
      ⟨E, inferInstance, D, q, B₁, N₁, q₁, hsD, hN, hq, hf, e₁⟩
    have hs₁ : s ∪ supp x' ∪ supp h₁ ⊆ D ∪ B₁ ∪ N₁ :=
      Finset.union_subset (Finset.union_subset ((Finset.subset_union_left.trans hsx).trans
        (Finset.subset_union_left.trans Finset.subset_union_left))
        (supp_subset_of_supports_ret_inr k₁.tree)) k₁.part
    obtain ⟨B₂', y', h₂', e₂', heq⟩ := ih x' rfl hx' hs₁ k₁.env k₁.state (e₁.fits hf)
    have ho' := ((hcc x h hx).exits E D q hsD hN hq hf N₁ q₁ _).1 ⟨B₁, Sum.inr x', h₁, e₁, rfl⟩
    have := AExitsTo.bind_of hE hI hW hk kn' (Finset.subset_union_left.trans hsx) e₁.disjoint ho'
      (show M.AExits E _ (Sum.elim Tree.ret (Tree.dagger c') (Sum.inr x')) h₁ q₁ B₂' N₂ y' h₂' q''
        from e₂')
    rw [← Tree.dagger_fix] at this
    rwa [show Res.mk (B₁ ∪ B₂) (y, h') = Res.mk (B₁ ∪ B₂') (y', h₂') by
      rw [← Res.nu_mk, heq, Res.nu_mk]]

theorem ALoopDiv.proof_agree (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑s : Set 𝔸) c) (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {D : Finset 𝔸} {x : X} {h : W} {q : E.Q} (hl : M.ALoopDiv c E.still D x h q) (hx : J x h)
    (hsD : s ∪ supp x ∪ supp h ⊆ D) (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q)
    (hf : E.Fits h q) : M.ALoopDiv c' E.still D x h q := by
  refine ⟨fun D' x h (q : E.Q) => J x h ∧ E.Fits h q ∧ ∃ G D, s ∪ supp x ∪ supp h ⊆ G ∧
    E.Named G ∧ Supports (↑G : Set 𝔸) q ∧ G ⊆ D ∧ G ⊆ D' ∧ M.ALoopDiv c E.still D x h q,
    ⟨hx, hf, D, D, hsD, hN, hq, subset_rfl, subset_rfl, hl⟩, ?_⟩
  rintro D' x h q ⟨hx, hf, G, D, hsG, hN, hq, hG, hG', hl⟩
  have hsx : s ∪ supp x ⊆ G := Finset.subset_union_left.trans hsG
  have hhG : supp h ⊆ G := Finset.subset_union_right.trans hsG
  have kG : AKnown E G (c x) h q := ⟨hN, (hc.apply x).mono (Finset.coe_subset.2 hsx), hhG, hq⟩
  rcases hl.proof_unfold with hd | ⟨B, N, x₁, h₁, q₁, e, hl₁⟩
  · left
    have h1 : M.ADivAt E.still D' (c x) h q q :=
      ADiv.divAt (E := E.still)
        (aDiv_still_iff.2 (ADiv.change (E := E) hE hI hW kG hG hG' (aDiv_still_iff.1 hd)))
    exact (ADivAt.of_still (((hcc x h hx).divAt E.still D' q (hsG.trans hG')
      (hN.mono hG').still (hq.mono (Finset.coe_subset.2 hG')) hf q).1 h1)).1
  · right
    obtain ⟨ρ, B', G₁, hρ, e', hex, hGG₁, k₁, hG₁, hG₁'⟩ :=
      AExits.proof_agree (E := E.still) hE hI hW (hcc x h hx)
        ((hc.apply x).mono (Finset.coe_subset.2 Finset.subset_union_left))
        ((hc'.apply x).mono (Finset.coe_subset.2 Finset.subset_union_left))
        Finset.subset_union_right hsG hN.still hq hf hG hG' e
    rw [Sum.smul_inr] at e' hex k₁
    exact ⟨B', _, ρ • x₁, ρ • h₁, ρ • q₁, e', hJ x h _ _ hx hex, e'.fits hf, G₁, _,
      Finset.union_subset (Finset.union_subset ((Finset.subset_union_left.trans hsx).trans hGG₁)
        (supp_subset_of_supports_ret_inr k₁.tree)) k₁.part,
      hN.mono hGG₁, k₁.state, hG₁, hG₁',
      hl₁.proof_smul hE hc hN.still (Finset.subset_union_left.trans hsx) hρ⟩

theorem ADiv.proof_agree_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑s : Set 𝔸) c) (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {D : Finset 𝔸} {x : X} {h : W} {q : E.Q} (hd : M.ADiv E D (Tree.dagger c x) h q)
    (hx : J x h) (hsD : s ∪ supp x ∪ supp h ⊆ D) (hN : E.Named D)
    (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) : M.ADiv E D (Tree.dagger c' x) h q :=
  ((hd.proof_rounds hI hW hc (Finset.subset_union_left.trans hsD)
    (Finset.subset_union_right.trans hsD) hN hq).proof_agree hE hI hW hc hc' hcc hJ hx hsD hN hq hf).proof_div
    hc' ((Finset.subset_union_left.trans Finset.subset_union_left).trans hsD)

theorem ARRuns.proof_agree_covers (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑s : Set 𝔸) c) (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARRuns c E D e h q B N t' h' q') :
    ∀ x, e = c x → J x h → s ∪ supp x ∪ supp h ⊆ D → E.Named D → Supports (↑D : Set 𝔸) q →
      E.Fits h q → M.ACovers E D (Tree.dagger c' x) h q q' := by
  have hk := hc'.resume
  induction r with
  | @here D e e' h h' q q' B N r₁ =>
    rintro x rfl hx hsD hN hq hf
    have hs : s ⊆ D := (Finset.subset_union_left.trans Finset.subset_union_left).trans hsD
    obtain ⟨B', N', e'', h'', r'⟩ :=
      aCovers_iff.1 (((hcc x h hx).covers E D q hsD hN hq hf q').1 r₁.covers)
    have := (r'.bind_left hk hs).covers
    rwa [← Tree.dagger_fix] at this
  | @next D e t' h h₁ h' q q₁ q' B₁ N₁ B₂ N₂ x' e₁ _ ih =>
    rintro x rfl hx hsD hN hq hf
    have hsx : s ∪ supp x ⊆ D := Finset.subset_union_left.trans hsD
    have hhD : supp h ⊆ D := Finset.subset_union_right.trans hsD
    have kn : AKnown E D (c x) h q := ⟨hN, (hc.apply x).mono (Finset.coe_subset.2 hsx), hhD, hq⟩
    have kn' : AKnown E D (c' x) h q :=
      ⟨hN, (hc'.apply x).mono (Finset.coe_subset.2 hsx), hhD, hq⟩
    have k₁ := e₁.known hI hW kn
    have hx' : J x' h₁ := hJ x h x' h₁ hx
      ⟨E, inferInstance, D, q, B₁, N₁, q₁, hsD, hN, hq, hf, e₁⟩
    have hs₁ : s ∪ supp x' ∪ supp h₁ ⊆ D ∪ B₁ ∪ N₁ :=
      Finset.union_subset (Finset.union_subset ((Finset.subset_union_left.trans hsx).trans
        (Finset.subset_union_left.trans Finset.subset_union_left))
        (supp_subset_of_supports_ret_inr k₁.tree)) k₁.part
    have hcv := ih x' rfl hx' hs₁ k₁.env k₁.state (e₁.fits hf)
    have ho' := ((hcc x h hx).exits E D q hsD hN hq hf N₁ q₁ _).1 ⟨B₁, Sum.inr x', h₁, e₁, rfl⟩
    have := AExitsTo.bind_covers hE hk kn' (Finset.subset_union_left.trans hsx) e₁.disjoint ho'
      (show M.ACovers E _ (Sum.elim Tree.ret (Tree.dagger c') (Sum.inr x')) h₁ q₁ q' from hcv)
    rwa [← Tree.dagger_fix] at this

theorem ARRuns.proof_agree_divAt (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑s : Set 𝔸) c) (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARRuns c E D e h q B N t' h' q') :
    ∀ x, e = c x → J x h → s ∪ supp x ∪ supp h ⊆ D → E.Named D → Supports (↑D : Set 𝔸) q →
      E.Fits h q → M.ADiv E (D ∪ B ∪ N) t' h' q' →
      M.ADivAt E D (Tree.dagger c' x) h q q' := by
  have hk := hc'.resume
  induction r with
  | @here D e e' h h' q q' B N r₁ =>
    rintro x rfl hx hsD hN hq hf hdiv
    have hsx : s ∪ supp x ⊆ D := Finset.subset_union_left.trans hsD
    have hhD : supp h ⊆ D := Finset.subset_union_right.trans hsD
    have hs : s ⊆ D := Finset.subset_union_left.trans hsx
    have kn : AKnown E D (c x) h q := ⟨hN, (hc.apply x).mono (Finset.coe_subset.2 hsx), hhD, hq⟩
    have kn' : AKnown E D (c' x) h q :=
      ⟨hN, (hc'.apply x).mono (Finset.coe_subset.2 hsx), hhD, hq⟩
    rcases ADiv.of_bind hI hW (r₁.known hI hW kn) hdiv with h1 | ⟨B₁, z, h₁, e₁, hd₁⟩
    · obtain ⟨B', N', e'', h'', r', hd''⟩ :=
        aDivAt_iff.1 (((hcc x h hx).divAt E D q hsD hN hq hf q').1 (r₁.divAt h1))
      have := (r'.bind_left hk hs).divAt (ADiv.bind_left hk
        (hs.trans (Finset.subset_union_left.trans Finset.subset_union_left)) hd'')
      rwa [← Tree.dagger_fix] at this
    · cases z with
      | inl y => exact (ADiv.not_ret (x := y) hd₁).elim
      | inr x₁ =>
        have ef := (r₁.trans e₁.of_still.runs).exits rfl
        rw [Finset.union_empty] at ef
        have eD : D ∪ B ∪ N ∪ B₁ = D ∪ (B ∪ B₁) ∪ N := by grind
        rw [eD] at hd₁
        have k₁ := ef.known hI hW kn
        have hx₁ : J x₁ h₁ := hJ x h x₁ h₁ hx ⟨E, inferInstance, D, q, _, _, q', hsD, hN, hq, hf, ef⟩
        have hs₁ : s ∪ supp x₁ ∪ supp h₁ ⊆ D ∪ (B ∪ B₁) ∪ N :=
          Finset.union_subset (Finset.union_subset ((Finset.subset_union_left.trans hsx).trans
            (Finset.subset_union_left.trans Finset.subset_union_left))
            (supp_subset_of_supports_ret_inr k₁.tree)) k₁.part
        have hd₂ := ADiv.proof_agree_dagger hE hI hW hc hc' hcc hJ
          (show M.ADiv E _ (Tree.dagger c x₁) h₁ q' from hd₁) hx₁ hs₁ k₁.env k₁.state
          (ef.fits hf)
        have ho' := ((hcc x h hx).exits E D q hsD hN hq hf N q' _).1
          ⟨B ∪ B₁, Sum.inr x₁, h₁, ef, rfl⟩
        have := AExitsTo.bind_divAt hE hI hW hk kn' hs ef.disjoint ho'
          (show M.ADivAt E _ (Sum.elim Tree.ret (Tree.dagger c') (Sum.inr x₁)) h₁ q' q' from
            ADiv.divAt hd₂)
        rwa [← Tree.dagger_fix] at this
  | @next D e t' h h₁ h' q q₁ q' B₁ N₁ B₂ N₂ x' e₁ _ ih =>
    rintro x rfl hx hsD hN hq hf hdiv
    have hsx : s ∪ supp x ⊆ D := Finset.subset_union_left.trans hsD
    have hhD : supp h ⊆ D := Finset.subset_union_right.trans hsD
    have kn : AKnown E D (c x) h q := ⟨hN, (hc.apply x).mono (Finset.coe_subset.2 hsx), hhD, hq⟩
    have kn' : AKnown E D (c' x) h q :=
      ⟨hN, (hc'.apply x).mono (Finset.coe_subset.2 hsx), hhD, hq⟩
    have k₁ := e₁.known hI hW kn
    have hx' : J x' h₁ := hJ x h x' h₁ hx
      ⟨E, inferInstance, D, q, B₁, N₁, q₁, hsD, hN, hq, hf, e₁⟩
    have hs₁ : s ∪ supp x' ∪ supp h₁ ⊆ D ∪ B₁ ∪ N₁ :=
      Finset.union_subset (Finset.union_subset ((Finset.subset_union_left.trans hsx).trans
        (Finset.subset_union_left.trans Finset.subset_union_left))
        (supp_subset_of_supports_ret_inr k₁.tree)) k₁.part
    have eD : D ∪ (B₁ ∪ B₂) ∪ (N₁ ∪ N₂) = D ∪ B₁ ∪ N₁ ∪ B₂ ∪ N₂ := by grind
    rw [eD] at hdiv
    have hdv := ih x' rfl hx' hs₁ k₁.env k₁.state (e₁.fits hf) hdiv
    have ho' := ((hcc x h hx).exits E D q hsD hN hq hf N₁ q₁ _).1 ⟨B₁, Sum.inr x', h₁, e₁, rfl⟩
    have := AExitsTo.bind_divAt hE hI hW hk kn' (Finset.subset_union_left.trans hsx)
      e₁.disjoint ho'
      (show M.ADivAt E _ (Sum.elim Tree.ret (Tree.dagger c') (Sum.inr x')) h₁ q₁ q' from hdv)
    rwa [← Tree.dagger_fix] at this

/-- The heads of a round of `c` and of a round of `c'`: the second is the first carried by a
permutation that fixes `G₀`, but for the names known; it is at a part of `J`, and its names
are known on both sides. -/
private def RRel (G₀ : Finset 𝔸) (J : X → W → Prop) (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q]
    (u v : Finset 𝔸 × X × W × E.Q) : Prop :=
  ∃ π : FinPerm 𝔸, (∀ a ∈ G₀, π a = a) ∧ v.2.1 = π • u.2.1 ∧ v.2.2.1 = π • u.2.2.1 ∧
    v.2.2.2 = π • u.2.2.2 ∧ J v.2.1 v.2.2.1 ∧ E.Fits v.2.2.1 v.2.2.2 ∧
    ∃ G, G₀ ⊆ G ∧ supp v.2.1 ∪ supp v.2.2.1 ⊆ G ∧ Supports (↑G : Set 𝔸) v.2.2.2 ∧
      G ⊆ u.1.map π.toEmbedding ∧ G ⊆ v.1

/-- A round of `c` is a round of `c'`, marked if it is. -/
private theorem rsys_agree (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑s : Set 𝔸) c) (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {G₀ : Finset 𝔸} (hN₀ : E.Named G₀) (hs₀ : s ⊆ G₀) :
    Sys.Sim (M.rsys c E) (M.rsys c' E) (RRel G₀ J E) where
  step := fun _ _ _ _ h => h.elim
  bot := fun _ _ _ h => h.elim
  move := by
    rintro ⟨D, x, h, q⟩ ⟨D', x', h', q'⟩ b ⟨D₁, x₁, h₁, q₁⟩
      ⟨π, hπ, hx', hh', hq', hx, hf, G, hG₀, hsG, hq, hG, hG'⟩ ⟨B, N, e, hD₁⟩
    dsimp only at hx' hh' hq' hx hf hsG hq hG hG' e hD₁
    subst hx' hh' hq' hD₁
    have eπ := AExits.proof_round_smul hE hc hN₀ hs₀ hπ e
    have hsG' : s ∪ supp (π • x) ∪ supp (π • h) ⊆ G := by
      rw [Finset.union_assoc]
      exact Finset.union_subset (hs₀.trans hG₀) hsG
    have hNG := hN₀.mono hG₀
    obtain ⟨ρ, B', G₁, hρ, e', hex, hGG₁, k₁, hG₁, hG₁'⟩ :=
      AExits.proof_agree (E := E.flag) hE hI hW (hcc _ _ hx)
        ((hc.apply _).mono (Finset.coe_subset.2 Finset.subset_union_left))
        ((hc'.apply _).mono (Finset.coe_subset.2 Finset.subset_union_left))
        Finset.subset_union_right hsG' hNG.proof_flag ((Env.proof_supports_flag false).2 hq) hf hG hG' eπ
    rw [Sum.smul_inr] at e' hex k₁
    refine ⟨b, (D' ∪ B' ∪ (N.map π.toEmbedding).map ρ.toEmbedding, ρ • π • x₁, ρ • π • h₁,
      ρ • π • q₁), ⟨B', _, e', rfl⟩, id, ρ * π, ?_, (mul_smul _ _ _).symm,
      (mul_smul _ _ _).symm, (mul_smul _ _ _).symm, hJ _ _ _ _ hx hex, e'.fits hf, G₁, hG₀.trans hGG₁, ?_,
      (Env.proof_supports_flag b).1 k₁.state, ?_, hG₁'⟩
    · intro a ha
      rw [FinPerm.mul_apply, hπ a ha, hρ a (hG₀ ha)]
    · exact Finset.union_subset (supp_subset_of_supports_ret_inr k₁.tree) k₁.part
    · show G₁ ⊆ (D ∪ B ∪ N).map (ρ * π).toEmbedding
      rw [map_mul_perm, Finset.map_union (f := π.toEmbedding),
        Finset.map_union (f := π.toEmbedding)]
      exact hG₁

/-- A round of `c` with an infinite run, or that exits the loop to one, gives an infinite run
of `c'†`. -/
private theorem ATerm.agree (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑s : Set 𝔸) c) (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    {G₀ : Finset 𝔸} (hN₀ : E.Named G₀) (hs₀ : s ⊆ G₀) {u v : Finset 𝔸 × X × W × E.Q}
    (ht : M.ATerm c E u) (hR : RRel G₀ J E u v) :
    M.AInfs E v.1 (Tree.dagger c' v.2.1) v.2.2.1 v.2.2.2 := by
  obtain ⟨D, x, h, q⟩ := u
  obtain ⟨D', x', h', q'⟩ := v
  obtain ⟨π, hπ, hx', hh', hq', hx, hf, G, hG₀, hsG, hq, hG, hG'⟩ := hR
  dsimp only at hx' hh' hq' hx hf hsG hq hG hG' ht ⊢
  subst hx' hh' hq'
  have hNG := hN₀.mono hG₀
  have hsG' : s ∪ supp (π • x) ∪ supp (π • h) ⊆ G := by
    rw [Finset.union_assoc]
    exact Finset.union_subset (hs₀.trans hG₀) hsG
  have hcπ : ∀ x, π • c x = c (π • x) := hc π fun a ha => hπ a (hs₀ (Finset.mem_coe.1 ha))
  have hs' : s ⊆ D' := (hs₀.trans hG₀).trans hG'
  have ht₁ := (hc.apply (π • x)).mono (Finset.coe_subset.2
    (Finset.subset_union_left (s₂ := supp (π • h))))
  have ht₁' := (hc'.apply (π • x)).mono (Finset.coe_subset.2
    (Finset.subset_union_left (s₂ := supp (π • h))))
  have kG : AKnown E G (c (π • x)) (π • h) (π • q) :=
    ⟨hNG, ht₁.mono (Finset.coe_subset.2 hsG'), Finset.subset_union_right.trans hsG', hq⟩
  rw [Tree.dagger_fix]
  rcases ht with hi | ⟨B, N, y, h₁, q₁, e, hi⟩
  · have h1 := hi.smul hE hN₀ hπ
    rw [hcπ] at h1
    have h2 := AInfs.change hE hI hW kG hG hG' h1
    exact AInfs.bind_left hc'.resume hs' (((hcc _ _ hx).infs E D' _ (hsG'.trans hG')
      (hNG.mono hG') (hq.mono (Finset.coe_subset.2 hG')) hf).1 h2)
  · have e₁ := e.smul hE hN₀ hπ
    rw [hcπ, Sum.smul_inl] at e₁
    have hi₁ := hi.smul hE hN₀ hπ
    rw [Tree.smul_ret, Finset.map_union, Finset.map_union] at hi₁
    obtain ⟨ρ, B', G₁, hρ, e', -, hGG₁, k₁, hG₁, hG₁'⟩ :=
      AExits.proof_agree hE hI hW (hcc _ _ hx) ht₁ ht₁' Finset.subset_union_right hsG' hNG hq hf hG
        hG' e₁
    rw [Sum.smul_inl] at e' k₁
    have hi₂ := hi₁.smul hE hNG hρ
    rw [Tree.smul_ret] at hi₂
    have k₂ : AKnown E G₁ (Tree.ret (ρ • π • y) : Tree S.R Y) (ρ • π • h₁) (ρ • π • q₁) :=
      ⟨k₁.env, fun σ hσ => by
        have h3 := k₁.tree σ hσ
        rw [Tree.smul_ret, Sum.smul_inl] at h3
        rw [Tree.smul_ret, Sum.inl.inj (Tree.ret_inj h3)], k₁.part, k₁.state⟩
    exact (e'.bind_ret hc'.resume hs').infs (AInfs.change hE hI hW k₂ hG₁ hG₁' hi₂)

variable (s) in
theorem AgreeNom.proof_dagger_aux (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑s : Set 𝔸) c) (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {x : X} {h : W} (hx : J x h) {D : Finset 𝔸} {q : E.Q} (hsD : s ∪ supp x ∪ supp h ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) :
    (∀ (N : Finset 𝔸) (q'' : E.Q) (o : Res 𝔸 (Y × W)),
      M.AExitsTo E D (Tree.dagger c x) h q N q'' o →
        M.AExitsTo E D (Tree.dagger c' x) h q N q'' o) ∧
    (∀ q' : E.Q, M.ACovers E D (Tree.dagger c x) h q q' →
      M.ACovers E D (Tree.dagger c' x) h q q') ∧
    (∀ q' : E.Q, M.ADivAt E D (Tree.dagger c x) h q q' →
      M.ADivAt E D (Tree.dagger c' x) h q q') ∧
    (M.AInfs E D (Tree.dagger c x) h q → M.AInfs E D (Tree.dagger c' x) h q) := by
  have hsx : s ∪ supp x ⊆ D := Finset.subset_union_left.trans hsD
  have hhD : supp h ⊆ D := Finset.subset_union_right.trans hsD
  have hs : s ⊆ D := Finset.subset_union_left.trans hsx
  have kn : AKnown E D (c x) h q := ⟨hN, (hc.apply x).mono (Finset.coe_subset.2 hsx), hhD, hq⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro N q'' o ⟨B, y, h', e, rfl⟩
    exact (e.proof_rounds hI hW hc (c x) (Tree.dagger_fix c x) kn hs).proof_agree hE hI hW hc hc' hcc hJ x rfl
      hx hsD hN hq hf
  · intro q' hcv
    obtain ⟨B, N, t', h', r⟩ := aCovers_iff.1 hcv
    exact (r.proof_rounds hI hW hc (c x) (Tree.dagger_fix c x) kn hs).proof_agree_covers hE hI hW hc hc' hcc
      hJ x rfl hx hsD hN hq hf
  · intro q' hdv
    obtain ⟨B, N, t', h', r, hdiv⟩ := aDivAt_iff.1 hdv
    exact (r.proof_rounds hI hW hc (c x) (Tree.dagger_fix c x) kn hs).proof_agree_divAt hE hI hW hc hc' hcc
      hJ x rfl hx hsD hN hq hf hdiv
  · intro hi
    have hR : RRel D J E (D, x, h, q) (D, x, h, q) :=
      ⟨1, fun _ _ => rfl, (one_smul _ _).symm, (one_smul _ _).symm, (one_smul _ _).symm, hx, hf,
        D, subset_rfl, Finset.union_subset (Finset.subset_union_right.trans hsx) hhD, hq,
        FinPerm.subset_map_of_fixes (fun _ _ => rfl) subset_rfl, subset_rfl⟩
    have hS := rsys_agree hE hI hW hc hc' hcc hJ hN hs
    rcases hi.proof_rounds hI hW hc hsx hhD hN hq with hinf | ⟨u₁, hr, ht⟩
    · exact proof_rsys_inf hc' (hS.inf hR hinf) hs
    · obtain ⟨v₁, hr', hR₁⟩ := hS.reach hR hr
      obtain ⟨hs₁, hr''⟩ := proof_rsys_reach hc' hr' hs
      exact Sys.Inf.of_reach hr'' (ht.agree hE hI hW hc hc' hcc hN hs hR₁)

end Dagger

theorem AgreeNom.proof_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s : Finset 𝔸} {J : X → W → Prop} (hc : FunSupports (↑s : Set 𝔸) c)
    (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {x : X} {h : W} (hx : J x h) :
    M.AgreeNom (s ∪ supp x ∪ supp h) (Tree.dagger c x) (Tree.dagger c' x) h := by
  have hcc' : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c' x) (c x) h :=
    fun x h hx => (hcc x h hx).symm
  have hJ' : ∀ x h x' h', J x h →
      M.AExit (s ∪ supp x ∪ supp h) (c' x) h (Sum.inr x') h' → J x' h' :=
    fun x h x' h' hx hex => hJ x h x' h' hx (hex.congr hE
      ((hc.apply x).mono (Finset.coe_subset.2 Finset.subset_union_left))
      Finset.subset_union_right (hcc' x h hx))
  have h1 := fun (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q)
      (hsD : s ∪ supp x ∪ supp h ⊆ D) (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q)
      (hf : E.Fits h q) =>
    AgreeNom.proof_dagger_aux s hE hI hW hc hc' hcc hJ hx hsD hN hq hf
  have h2 := fun (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q)
      (hsD : s ∪ supp x ∪ supp h ⊆ D) (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q)
      (hf : E.Fits h q) =>
    AgreeNom.proof_dagger_aux s hE hI hW hc' hc hcc' hJ' hx hsD hN hq hf
  exact ⟨fun E _ D q hsD hN hq hf N q'' o =>
      ⟨(h1 E D q hsD hN hq hf).1 N q'' o, (h2 E D q hsD hN hq hf).1 N q'' o⟩,
    fun E _ D q hsD hN hq hf q' =>
      ⟨(h1 E D q hsD hN hq hf).2.1 q', (h2 E D q hsD hN hq hf).2.1 q'⟩,
    fun E _ D q hsD hN hq hf q' =>
      ⟨(h1 E D q hsD hN hq hf).2.2.1 q', (h2 E D q hsD hN hq hf).2.2.1 q'⟩,
    fun E _ D q hsD hN hq hf =>
      ⟨(h1 E D q hsD hN hq hf).2.2.2, (h2 E D q hsD hN hq hf).2.2.2⟩⟩

end Machine

end SSA
