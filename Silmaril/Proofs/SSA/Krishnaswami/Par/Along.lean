module

public import Silmaril.SSA.Krishnaswami.Par.Along.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Along.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

theorem AgreeAlong.proof_symm {c c' : Tree S.R X} {h : W} (hag : M.AgreeAlong c c' h) :
    M.AgreeAlong c' c h :=
  ⟨fun E D q hf N q'' o => (hag.exits E D q hf N q'' o).symm,
    fun E D q hf q' => (hag.covers E D q hf q').symm,
    fun E D q hf q' => (hag.divAt E D q hf q').symm,
    fun E D q hf => (hag.infs E D q hf).symm⟩

section Runs

variable {E : Env 𝔸 W}

theorem AExits.proof_fits {D : Finset 𝔸} {c : Tree S.R X} {h h' : W}
    {q q'' : E.Q} {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q'')
    (hf : E.Fits h q) : E.Fits h' q'' := by
  induction e with
  | ret D x h q => exact hf
  | step _ _ hj' _ _ ih => exact ih ⟨_, hj'⟩
  | move _ hj _ _ _ ih => exact ih ⟨_, hj⟩

theorem AExits.proof_names_disjoint {D : Finset 𝔸} {c : Tree S.R X} {h h' : W}
    {q q'' : E.Q} {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q'') :
    Disjoint N D := by
  induction e with
  | ret D x h q => exact Finset.disjoint_empty_left _
  | step _ _ _ _ _ ih => exact ih.mono_right Finset.subset_union_left
  | move _ _ hd _ _ ih =>
    rw [Finset.disjoint_union_left]
    exact ⟨hd, ih.mono_right Finset.subset_union_left⟩

theorem AExits.proof_disjoint {D : Finset 𝔸} {c : Tree S.R X} {h h' : W}
    {q q'' : E.Q} {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q'') :
    Disjoint B (D ∪ N) := by
  induction e with
  | ret D x h q => exact Finset.disjoint_empty_left _
  | step _ _ _ hd e ih =>
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_union_right.2 ⟨hd, ?_⟩, ih.mono_right ?_⟩
    · exact (e.proof_names_disjoint.mono_right Finset.subset_union_right).symm
    · exact Finset.union_subset_union_left Finset.subset_union_left
  | move _ _ _ _ _ ih =>
    refine ih.mono_right ?_
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    tauto

theorem AExits.proof_runs {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸}
    {x : X} (e : M.AExits E D c h q B N x h' q') :
    M.ARuns E D c h q B N (Tree.ret x) h' q' := by
  induction e with
  | ret D x h q => exact ARuns.refl D _ h q
  | step hj hs hj' hd _ ih => exact ARuns.step hj hs hj' hd ih
  | move hm hj hd hdh _ ih => exact ARuns.move hm hj hd hdh ih

theorem ARuns.proof_exits {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') :
    ∀ {x : X}, c' = Tree.ret x → M.AExits E D c h q B N x h' q' := by
  induction r with
  | refl D c h q =>
    rintro x rfl
    exact AExits.ret D x h q
  | step hj hs hj' hd _ ih => exact fun hx => AExits.step hj hs hj' hd (ih hx)
  | move hm hj hd hdh _ ih => exact fun hx => AExits.move hm hj hd hdh (ih hx)

theorem ARuns.proof_fits {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') (hf : E.Fits h q) : E.Fits h' q' := by
  induction r with
  | refl D c h q => exact hf
  | step _ _ hj' _ _ ih => exact ih ⟨_, hj'⟩
  | move _ hj _ _ _ ih => exact ih ⟨_, hj⟩

theorem ARuns.proof_trans {D : Finset 𝔸} {c c₁ : Tree S.R X} {h h₁ : W} {q q₁ : E.Q}
    {B₁ N₁ : Finset 𝔸} (r₁ : M.ARuns E D c h q B₁ N₁ c₁ h₁ q₁) :
    ∀ {B₂ N₂ : Finset 𝔸} {c₂ : Tree S.R X} {h₂ : W} {q₂ : E.Q},
      M.ARuns E (D ∪ B₁ ∪ N₁) c₁ h₁ q₁ B₂ N₂ c₂ h₂ q₂ →
      M.ARuns E D c h q (B₁ ∪ B₂) (N₁ ∪ N₂) c₂ h₂ q₂ := by
  induction r₁ with
  | refl D c h q =>
    intro B₂ N₂ c₂ h₂ q₂ r₂
    rw [Finset.union_empty, Finset.union_empty] at r₂
    rwa [Finset.empty_union, Finset.empty_union]
  | @step D c c' c'' h h' w w' h'' q q'' B B' N hj hs hj' hdis _ ih =>
    intro B₂ N₂ c₂ h₂ q₂ r₂
    rw [Finset.union_assoc]
    refine ARuns.step hj hs hj' hdis (ih ?_)
    rwa [← Finset.union_assoc D] at r₂
  | @move D c c'' h w h'' q q' q'' B N N' acc hm hj hdis hdh _ ih =>
    intro B₂ N₂ c₂ h₂ q₂ r₂
    rw [Finset.union_assoc]
    refine ARuns.move hm hj hdis hdh (ih ?_)
    have e : D ∪ N ∪ B ∪ N' = D ∪ B ∪ (N ∪ N') := by grind
    rwa [e]

theorem proof_asys_step_iff {D D' : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q} :
    (M.asys E).step (D, c, h, q) (D', c', h', q') ↔
      ∃ w B w', Join h (E.frame q) w ∧ M.Step c w B c' w' ∧ Join h' (E.frame q) w' ∧
        Disjoint B D ∧ D' = D ∪ B ∧ q' = q :=
  Iff.rfl

theorem proof_asys_move_iff {D D' : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {acc : Bool} :
    (M.asys E).move (D, c, h, q) acc (D', c', h', q') ↔
      ∃ N w, E.move q N acc q' ∧ Join h (E.frame q') w ∧ Disjoint N D ∧ Disjoint N (supp h) ∧
        D' = D ∪ N ∧ c' = c ∧ h' = h :=
  Iff.rfl

theorem ARuns.proof_reach {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') :
    (M.asys E).Reach (D, c, h, q) (D ∪ B ∪ N, c', h', q') := by
  induction r with
  | refl D c h q =>
    rw [Finset.union_empty, Finset.union_empty]
    exact Sys.Reach.refl _
  | @step D c c' c'' h h' w w' h'' q q'' B B' N hj hs hj' hd _ ih =>
    have e : D ∪ (B ∪ B') ∪ N = D ∪ B ∪ B' ∪ N := by grind
    rw [e]
    exact (Sys.Reach.step (proof_asys_step_iff.2 ⟨w, B, w', hj, hs, hj', hd, rfl, rfl⟩)).trans ih
  | @move D c c'' h w h'' q q' q'' B N N' acc hm hj hd hdh _ ih =>
    have e : D ∪ B ∪ (N ∪ N') = D ∪ N ∪ B ∪ N' := by grind
    rw [e]
    exact (Sys.Reach.move (proof_asys_move_iff.2 ⟨N, w, hm, hj, hd, hdh, rfl, rfl, rfl⟩)).trans ih

theorem ARuns.proof_of_reach {D D' : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    (r : (M.asys E).Reach (D, c, h, q) (D', c', h', q')) :
    ∃ B N, M.ARuns E D c h q B N c' h' q' ∧ D' = D ∪ B ∪ N := by
  suffices key : ∀ s s' : Finset 𝔸 × Tree S.R X × W × E.Q, (M.asys E).Reach s s' →
      ∃ B N, M.ARuns E s.1 s.2.1 s.2.2.1 s.2.2.2 B N s'.2.1 s'.2.2.1 s'.2.2.2 ∧
        s'.1 = s.1 ∪ B ∪ N from key _ _ r
  intro s s' r
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨∅, ∅, ARuns.refl _ _ _ _, by simp⟩
  | @head a b hab _ ih =>
    obtain ⟨D, c, h, q⟩ := a
    obtain ⟨D₁, c₁, h₁, q₁⟩ := b
    obtain ⟨B', N', r', hD'⟩ := ih
    dsimp only at r' hD' ⊢
    rcases hab with hs | ⟨acc, hm⟩
    · obtain ⟨w, B, w', hj, hst, hj', hd, rfl, rfl⟩ := proof_asys_step_iff.1 hs
      refine ⟨B ∪ B', N', ARuns.step hj hst hj' hd r', ?_⟩
      rw [hD']
      grind
    · obtain ⟨N, w, hmv, hj, hd, hdh, rfl, rfl, rfl⟩ := proof_asys_move_iff.1 hm
      refine ⟨B', N ∪ N', ARuns.move hmv hj hd hdh r', ?_⟩
      rw [hD']
      grind

theorem proof_aCovers_iff {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.Q} :
    M.ACovers E D c h q q' ↔ ∃ B N c' h', M.ARuns E D c h q B N c' h' q' :=
  ⟨fun ⟨_, c', h', r⟩ => by
      obtain ⟨B, N, r', -⟩ := ARuns.proof_of_reach r
      exact ⟨B, N, c', h', r'⟩,
    fun ⟨_, _, c', h', r⟩ => ⟨_, c', h', r.proof_reach⟩⟩

theorem proof_aDivAt_iff {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.Q} :
    M.ADivAt E D c h q q' ↔
      ∃ B N c' h', M.ARuns E D c h q B N c' h' q' ∧ M.ADiv E (D ∪ B ∪ N) c' h' q' :=
  ⟨fun ⟨_, c', h', r, hd⟩ => by
      obtain ⟨B, N, r', rfl⟩ := ARuns.proof_of_reach r
      exact ⟨B, N, c', h', r', hd⟩,
    fun ⟨_, _, c', h', r, hd⟩ => ⟨_, c', h', r.proof_reach, hd⟩⟩

theorem ADiv.proof_coind (I : Finset 𝔸 → Tree S.R X → W → E.Q → Prop) {D : Finset 𝔸}
    {c : Tree S.R X} {h : W} {q : E.Q} (h0 : I D c h q)
    (hstep : ∀ D c h q, I D c h q → c = ⊥ ∨
      ∃ w B c' w' h', Join h (E.frame q) w ∧ M.Step c w B c' w' ∧ Join h' (E.frame q) w' ∧
        Disjoint B D ∧ I (D ∪ B) c' h' q) : M.ADiv E D c h q :=
  ⟨fun s => I s.1 s.2.1 s.2.2.1 s.2.2.2, h0, fun ⟨D, c, h, q⟩ hs => by
    rcases hstep D c h q hs with h0 | ⟨w, B, c', w', h', hj, hst, hj', hd, hI⟩
    · exact Or.inl h0
    · exact Or.inr ⟨(D ∪ B, c', h', q), proof_asys_step_iff.2 ⟨w, B, w', hj, hst, hj', hd, rfl, rfl⟩,
        hI⟩⟩

theorem ADiv.proof_unfold {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q}
    (hd : M.ADiv E D c h q) : c = ⊥ ∨
      ∃ w B c' w' h', Join h (E.frame q) w ∧ M.Step c w B c' w' ∧ Join h' (E.frame q) w' ∧
        Disjoint B D ∧ M.ADiv E (D ∪ B) c' h' q := by
  rcases Sys.Div.unfold hd with hb | ⟨⟨D', c', h', q'⟩, hs, hd'⟩
  · exact Or.inl hb
  · obtain ⟨w, B, w', hj, hst, hj', hdis, rfl, rfl⟩ := proof_asys_step_iff.1 hs
    exact Or.inr ⟨w, B, c', w', h', hj, hst, hj', hdis, hd'⟩

theorem AInfs.proof_unfold {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q}
    (hi : M.AInfs E D c h q) :
    ∃ B N c₁ h₁ q₁ N₀ q₂ w, M.ARuns E D c h q B N c₁ h₁ q₁ ∧ E.move q₁ N₀ true q₂ ∧
      Join h₁ (E.frame q₂) w ∧ Disjoint N₀ (D ∪ B ∪ N) ∧ Disjoint N₀ (supp h₁) ∧
      M.AInfs E (D ∪ B ∪ N ∪ N₀) c₁ h₁ q₂ := by
  obtain ⟨⟨D₁, c₁, h₁, q₁⟩, ⟨D₂, c₂, h₂, q₂⟩, hr, hm, hi'⟩ := Sys.Inf.unfold hi
  obtain ⟨B, N, r, rfl⟩ := ARuns.proof_of_reach hr
  obtain ⟨N₀, w, hmv, hj, hd, hdh, rfl, rfl, rfl⟩ := proof_asys_move_iff.1 hm
  exact ⟨B, N, _, _, q₁, N₀, q₂, w, r, hmv, hj, hd, hdh, hi'⟩

theorem AInfs.proof_coind (I : Finset 𝔸 → Tree S.R X → W → E.Q → Prop) {D : Finset 𝔸}
    {c : Tree S.R X} {h : W} {q : E.Q} (h0 : I D c h q)
    (hstep : ∀ D c h q, I D c h q → ∃ B N c₁ h₁ q₁ N₀ q₂ w, M.ARuns E D c h q B N c₁ h₁ q₁ ∧
      E.move q₁ N₀ true q₂ ∧ Join h₁ (E.frame q₂) w ∧ Disjoint N₀ (D ∪ B ∪ N) ∧
      Disjoint N₀ (supp h₁) ∧ I (D ∪ B ∪ N ∪ N₀) c₁ h₁ q₂) : M.AInfs E D c h q :=
  ⟨fun s => I s.1 s.2.1 s.2.2.1 s.2.2.2, h0, fun ⟨D, c, h, q⟩ hs => by
    obtain ⟨B, N, c₁, h₁, q₁, N₀, q₂, w, r, hmv, hj, hd, hdh, hI⟩ := hstep D c h q hs
    exact ⟨(D ∪ B ∪ N, c₁, h₁, q₁), (D ∪ B ∪ N ∪ N₀, c₁, h₁, q₂), r.proof_reach,
      proof_asys_move_iff.2 ⟨N₀, w, hmv, hj, hd, hdh, rfl, rfl, rfl⟩, hI⟩⟩

theorem ADiv.proof_not_ret {D : Finset 𝔸} {x : X} {h : W} {q : E.Q} :
    ¬ M.ADiv E D (Tree.ret x : Tree S.R X) h q := fun hd => by
  rcases hd.proof_unfold with h0 | ⟨w, B, c', w', h', -, hs, -⟩
  · exact Tree.bot_ne_ret x h0.symm
  · exact M.not_step_ret hs

end Runs

theorem PersInv.proof_right_step (hW : NomSepAlg.W1 𝔸 W) {L : Tree S.R Y → W → Prop}
    (hL : M.PersInv L) {c₂ c₂' : Tree S.R Y} {h₁ h₂ u r₁ w wm : W} {N : Finset 𝔸}
    (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hs : M.Step c₂ w N c₂' wm) :
    ∃ h₂' r₁', L c₂' h₂' ∧ M.Step c₂ h₂ N c₂' h₂' ∧ Join h₂' u r₁' ∧ Join h₁ r₁' wm ∧
      Disjoint N (supp u) ∧ Disjoint N (supp h₁) := by
  obtain ⟨r₂, hr₂, hw₂⟩ := join_swap hu hw
  obtain ⟨h₂', hw', hc₂'⟩ := hL.frame hc₂ hw₂ hs
  obtain ⟨r₁', hr₁', hw₁'⟩ := join_swap hr₂ hw'
  have hd := hs.disjoint
  rw [hW _ _ _ hw₂, hW _ _ _ hr₂] at hd
  exact ⟨h₂', r₁', hc₂', hL.step_alone hc₂ hw₂ hs hw', hr₁', hw₁',
    hd.mono_right (by intro a ha; simp only [Finset.mem_union]; tauto),
    hd.mono_right (by intro a ha; simp only [Finset.mem_union]; tauto)⟩

theorem PersInv.proof_pool_step (hW : NomSepAlg.W1 𝔸 W) {L : Tree S.R Y → W → Prop}
    (hL : M.PersInv L) {c₂ c₂' : Tree S.R Y} {h k k₁ u g g₁ w w₁ : W} {N : Finset 𝔸}
    (hc₂ : L c₂ k) (hku : Join k u g) (hj : Join h g w) (hs : M.Step c₂ k N c₂' k₁)
    (hk₁ : Join k₁ u g₁) (hj₁ : Join h g₁ w₁) (hdu : Disjoint N (supp u))
    (hdh : Disjoint N (supp h)) : L c₂' k₁ ∧ M.Step c₂ w N c₂' w₁ := by
  obtain ⟨r₂, hr₂, hw₂⟩ := join_swap hku hj
  obtain ⟨r₂', hr₂', hw₂'⟩ := join_swap hk₁ hj₁
  rw [join_func hr₂' hr₂] at hw₂'
  obtain ⟨k'', hk'', hc₂'⟩ := hL.frame hc₂ (join_emp k) hs
  rw [join_func hk'' (join_emp k'')] at hs
  refine ⟨by rw [join_func hk'' (join_emp k'')]; exact hc₂', ?_⟩
  rw [join_func hk'' (join_emp k'')] at hw₂'
  exact hL.move hc₂ (join_emp k) hs (join_emp k'') hw₂ hw₂'
    (by rw [hW _ _ _ hr₂, Finset.disjoint_union_right]; exact ⟨hdh, hdu⟩)

theorem PExits.proof_along (hW : NomSepAlg.W1 𝔸 W) {J : Tree S.R X → W → Prop}
    {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J) (hL : M.PersInv L) {D : Finset 𝔸}
    {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w w' : W} {B : Finset 𝔸} {x : X} {y : Y}
    (h : M.PExits D c₁ c₂ w B x y w') :
    ∀ {h₁ h₂ u r₁ : W}, J c₁ h₁ → L c₂ h₂ → Join h₂ u r₁ → Join h₁ r₁ w →
      ∃ B₁ N h₁' k' g', M.AExits (M.threadEnv u Y) D c₁ h₁ (c₂, h₂, r₁) B₁ N x h₁'
          (Tree.ret y, k', g') ∧
        M.Exits c₂ h₂ N y k' ∧ Join k' u g' ∧ Join h₁' g' w' ∧ B = B₁ ∪ N := by
  induction h with
  | ret D x y w =>
    intro h₁ h₂ u r₁ _ _ hu hw
    exact ⟨∅, ∅, h₁, h₂, r₁, AExits.ret D x h₁ _, Exits.ret y h₂, hu, hw, by simp⟩
  | step hps hd _ ih =>
    intro h₁ h₂ u r₁ hc₁ hc₂ hu hw
    cases hps with
    | left hs =>
      obtain ⟨h₁', hw', hc₁'⟩ := hJ.frame hc₁ hw hs
      obtain ⟨B₁, N, k₁, k', g', ea, e₂, hk', hj', rfl⟩ := ih hc₁' hc₂ hu hw'
      exact ⟨_, N, k₁, k', g', AExits.step hw hs hw' hd ea, e₂, hk', hj',
        (Finset.union_assoc _ _ _).symm⟩
    | right hs =>
      obtain ⟨h₂', r₁', hc₂', sa, hr₁', hw₁', hdu, hdh⟩ := hL.proof_right_step hW hc₂ hu hw hs
      obtain ⟨B₁, N, k₁, k', g', ea, e₂, hk', hj', rfl⟩ := ih hc₁ hc₂' hr₁' hw₁'
      exact ⟨B₁, _, k₁, k', g', AExits.move (acc := true) ⟨sa, hr₁', hdu⟩ hw₁' hd hdh ea, Exits.step sa e₂,
        hk', hj', Finset.union_left_comm _ _ _⟩

theorem AExits.proof_pool (hW : NomSepAlg.W1 𝔸 W) {L : Tree S.R Y → W → Prop} (hL : M.PersInv L)
    {u : W} {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q'' : (M.threadEnv u Y).Q}
    {B₁ N : Finset 𝔸} {x : X} (e : M.AExits (M.threadEnv u Y) D c h q B₁ N x h' q'') :
    ∀ {c₂ : Tree S.R Y} {k g w : W} {y : Y} {k' g' : W}, q = (c₂, k, g) →
      q'' = (Tree.ret y, k', g') → L c₂ k → Join k u g → Join h g w →
      ∃ w', Join h' g' w' ∧ M.PExits D c c₂ w (B₁ ∪ N) x y w' := by
  induction e with
  | ret D x h q =>
    intro c₂ k g w y k' g' hq hq'' _ _ hj
    subst hq
    simp only [Prod.mk.injEq] at hq''
    obtain ⟨rfl, rfl, rfl⟩ := hq''
    exact ⟨w, hj, by rw [Finset.union_empty]; exact PExits.ret D x y w⟩
  | step hjw hs hjw' hd _ ih =>
    intro c₂ k g w y k' g' hq hq'' hc₂ hku hj
    subst hq
    obtain rfl := join_func hjw hj
    obtain ⟨w', hj', hp⟩ := ih rfl hq'' hc₂ hku hjw'
    exact ⟨w', hj', by rw [Finset.union_assoc]; exact PExits.step (PStep.left hs) hd hp⟩
  | @move D c h w₁ h'' q q' q'' B N N' x acc hm hjw hd hdh _ ih =>
    intro c₂ k g w y k' g' hq hq'' hc₂ hku hj
    subst hq
    obtain ⟨c₂', k₁, g₁⟩ := q'
    obtain ⟨hs, hk₁, hdu⟩ := hm
    obtain ⟨hc₂', hstep⟩ := hL.proof_pool_step hW hc₂ hku hj hs hk₁ hjw hdu hdh
    obtain ⟨w', hj', hp⟩ := ih rfl hq'' hc₂' hk₁ hjw
    exact ⟨w', hj', by
      rw [Finset.union_left_comm]; exact PExits.step (PStep.right hstep) hd hp⟩

section Pool

variable {u : W}

theorem proof_threadEnv_move_true {s s' : Finset 𝔸 × Tree S.R X × W × (M.threadEnv u Y).Q}
    {acc : Bool} (hm : (M.asys (M.threadEnv u Y)).move s acc s') :
    (M.asys (M.threadEnv u Y)).move s true s' := by
  obtain ⟨N, w, hmv, rest⟩ := hm
  exact ⟨N, w, hmv, rest⟩

theorem proof_tsys_sim :
    Sys.Sim (M.asys (X := X) (M.threadEnv u Y)) ((M.tsys X u Y).apart fun _ => True) Eq :=
  Sys.Sim.of_le (fun _ _ hs => hs)
    (fun _ _ _ hm => ⟨true, Or.inl ⟨proof_threadEnv_move_true hm, fun _ => trivial⟩, fun _ => rfl⟩)
    (fun _ hb => hb)

theorem proof_tsys_sim' :
    Sys.Sim ((M.tsys X u Y).apart fun _ => True) (M.asys (X := X) (M.threadEnv u Y)) Eq :=
  Sys.Sim.of_le (fun _ _ hs => hs)
    (fun _ _ _ hm => by
      rcases hm with ⟨hm, -⟩ | hm
      · exact ⟨true, hm, fun _ => rfl⟩
      · exact hm.elim)
    (fun _ hb => hb)

theorem proof_tsys_sreach {s s' : Finset 𝔸 × Tree S.R X × W × (M.threadEnv u Y).Q}
    (hr : (M.asys (M.threadEnv u Y)).Reach s s') : (M.tsys X u Y).joined.SReach s s' :=
  Sys.rtg_mono (fun _ _ h => h.elim Or.inl fun ⟨_, hm⟩ => Or.inr (proof_threadEnv_move_true hm)) hr

theorem proof_tsys_reach {s s' : Finset 𝔸 × Tree S.R X × W × (M.threadEnv u Y).Q}
    (hr : (M.tsys X u Y).joined.SReach s s') : (M.asys (M.threadEnv u Y)).Reach s s' :=
  Sys.rtg_mono (fun _ _ h => h.elim Or.inl fun hm => Or.inr ⟨true, hm⟩) hr

theorem PDiv.proof_joined (hW : NomSepAlg.W1 𝔸 W) {J : Tree S.R X → W → Prop}
    {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J) (hL : M.PersInv L) {D : Finset 𝔸}
    {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w h₁ h₂ r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂)
    (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hd : M.PDiv D c₁ c₂ w) :
    (M.tsys X u Y).joined.Div (D, c₁, h₁, (c₂, h₂, r₁)) := by
  refine ⟨fun s => ∃ w, J s.2.1 s.2.2.1 ∧ L s.2.2.2.1 s.2.2.2.2.1 ∧
    Join s.2.2.2.2.1 u s.2.2.2.2.2 ∧ Join s.2.2.1 s.2.2.2.2.2 w ∧ M.PDiv s.1 s.2.1 s.2.2.2.1 w,
    ⟨w, hc₁, hc₂, hu, hw, hd⟩, ?_⟩
  rintro ⟨D, c, h, c₂, k, g⟩ ⟨w, hc, hc₂, hku, hj, hd⟩
  rcases hd.unfold with h0 | h0 | ⟨B, c', c₂', w', hps, hdis, hd'⟩
  · exact Or.inl (Or.inl h0)
  · exact Or.inl (Or.inr h0)
  · cases hps with
    | left hs =>
      obtain ⟨h', hj', hc'⟩ := hJ.frame hc hj hs
      exact Or.inr ⟨(D ∪ B, c', h', (c₂, k, g)),
        Or.inl ((proof_asys_step_iff (M := M)).2 ⟨w, B, w', hj, hs, hj', hdis, rfl, rfl⟩),
        w', hc', hc₂, hku, hj', hd'⟩
    | right hs =>
      obtain ⟨k₁, g₁, hc₂', sa, hk₁, hj₁, hdu, hdh⟩ := hL.proof_right_step hW hc₂ hku hj hs
      exact Or.inr ⟨(D ∪ B, c, h, (c₂', k₁, g₁)),
        Or.inr ((proof_asys_move_iff (M := M)).2 ⟨B, w', ⟨sa, hk₁, hdu⟩, hj₁, hdis, hdh, rfl, rfl, rfl⟩),
        w', hc, hc₂', hk₁, hj₁, hd'⟩

theorem PDiv.proof_of_joined (hW : NomSepAlg.W1 𝔸 W) {L : Tree S.R Y → W → Prop} (hL : M.PersInv L)
    {D : Finset 𝔸} {c : Tree S.R X} {c₂ : Tree S.R Y} {h k g w : W} (hc₂ : L c₂ k)
    (hku : Join k u g) (hj : Join h g w)
    (hd : (M.tsys X u Y).joined.Div (D, c, h, (c₂, k, g))) : M.PDiv D c c₂ w := by
  refine ⟨fun D c c₂ w => ∃ h k g, L c₂ k ∧ Join k u g ∧ Join h g w ∧
    (M.tsys X u Y).joined.Div (D, c, h, (c₂, k, g)), ⟨h, k, g, hc₂, hku, hj, hd⟩, ?_⟩
  rintro D c c₂ w ⟨h, k, g, hc₂, hku, hj, hd⟩
  rcases hd.unfold with (h0 | h0) | ⟨⟨D', c', h', c₂', k₁, g₁⟩, hs | hm, hd'⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h0)
  · obtain ⟨w₀, B, w', hjw, hst, hjw', hdis, rfl, hq⟩ := (proof_asys_step_iff (M := M)).1 hs
    obtain ⟨rfl, rfl, rfl⟩ : c₂' = c₂ ∧ k₁ = k ∧ g₁ = g := by
      simpa only [Prod.mk.injEq] using hq
    obtain rfl := join_func hjw hj
    exact Or.inr (Or.inr ⟨B, c', c₂', w', PStep.left hst, hdis, h', k₁, g₁, hc₂, hku, hjw', hd'⟩)
  · obtain ⟨N, w₁, ⟨hst, hk₁, hdu⟩, hjw, hdis, hdh, rfl, rfl, rfl⟩ := (proof_asys_move_iff (M := M)).1 hm
    obtain ⟨hc₂', hstep⟩ := hL.proof_pool_step hW hc₂ hku hj hst hk₁ hjw hdu hdh
    exact Or.inr (Or.inr ⟨N, c', c₂', w₁, PStep.right hstep, hdis, h', k₁, g₁, hc₂', hk₁, hjw,
      hd'⟩)

theorem PDiv.proof_shows (hW : NomSepAlg.W1 𝔸 W) {J : Tree S.R X → W → Prop}
    {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J) (hL : M.PersInv L) {D : Finset 𝔸}
    {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w h₁ h₂ r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂)
    (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hd : M.PDiv D c₁ c₂ w) :
    (∃ q', M.ADivAt (M.threadEnv u Y) D c₁ h₁ (c₂, h₂, r₁) q') ∨
      (∃ q' : (M.threadEnv u Y).Q, M.ACovers (M.threadEnv u Y) D c₁ h₁ (c₂, h₂, r₁) q' ∧
        q'.1 = ⊥) ∨
      M.AInfs (M.threadEnv u Y) D c₁ h₁ (c₂, h₂, r₁) := by
  rcases Sys3.div_cases (fun _ => True) (hd.proof_joined hW hJ hL hc₁ hc₂ hu hw) with
    ⟨⟨D', c', h', q'⟩, hr, hd'⟩ | ⟨⟨D', c', h', q'⟩, hr, hb⟩ | hinf
  · exact Or.inl ⟨q', D', c', h', proof_tsys_reach hr, proof_tsys_sim'.div rfl hd'⟩
  · exact Or.inr (Or.inl ⟨q', ⟨D', c', h', proof_tsys_reach hr⟩, hb⟩)
  · exact Or.inr (Or.inr (proof_tsys_sim'.inf rfl
      (Sys3.inf_apart_of_infB (F := fun _ => True) (fun _ _ _ _ => trivial) trivial hinf)))

theorem PDiv.proof_of_divAt (hW : NomSepAlg.W1 𝔸 W) {L : Tree S.R Y → W → Prop} (hL : M.PersInv L)
    {D : Finset 𝔸} {c : Tree S.R X} {c₂ : Tree S.R Y} {h k g w : W} (hc₂ : L c₂ k)
    (hku : Join k u g) (hj : Join h g w) {q' : (M.threadEnv u Y).Q}
    (hd : M.ADivAt (M.threadEnv u Y) D c h (c₂, k, g) q') : M.PDiv D c c₂ w := by
  obtain ⟨D', c', h', hr, hd'⟩ := hd
  exact PDiv.proof_of_joined hW hL hc₂ hku hj (Sys.Div.of_sreach (proof_tsys_sreach hr)
    (Sys3.div_joined_of_apart (F := fun _ => True) (proof_tsys_sim.div rfl hd')))

theorem PDiv.proof_of_covers (hW : NomSepAlg.W1 𝔸 W) {L : Tree S.R Y → W → Prop} (hL : M.PersInv L)
    {D : Finset 𝔸} {c : Tree S.R X} {c₂ : Tree S.R Y} {h k g w : W} (hc₂ : L c₂ k)
    (hku : Join k u g) (hj : Join h g w) {q' : (M.threadEnv u Y).Q}
    (hc : M.ACovers (M.threadEnv u Y) D c h (c₂, k, g) q') (hb : q'.1 = ⊥) :
    M.PDiv D c c₂ w := by
  obtain ⟨D', c', h', hr⟩ := hc
  exact PDiv.proof_of_joined hW hL hc₂ hku hj (Sys.Div.of_sreach (proof_tsys_sreach hr)
    (Sys.Div.of_bot (S := (M.tsys X u Y).joined) (Or.inr hb)))

theorem PDiv.proof_of_infs (hW : NomSepAlg.W1 𝔸 W) {L : Tree S.R Y → W → Prop} (hL : M.PersInv L)
    {D : Finset 𝔸} {c : Tree S.R X} {c₂ : Tree S.R Y} {h k g w : W} (hc₂ : L c₂ k)
    (hku : Join k u g) (hj : Join h g w) (hi : M.AInfs (M.threadEnv u Y) D c h (c₂, k, g)) :
    M.PDiv D c c₂ w :=
  PDiv.proof_of_joined hW hL hc₂ hku hj (Sys3.div_of_inf_apart (F := fun _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ hm => hm) trivial (proof_tsys_sim.inf rfl hi))

theorem PDiv.proof_congr_along (hW : NomSepAlg.W1 𝔸 W) {J : Tree S.R X → W → Prop}
    {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J) (hL : M.PersInv L) {D : Finset 𝔸}
    {c₁ c₁' : Tree S.R X} {c₂ : Tree S.R Y} {w h₁ h₂ r₁ : W}
    (hcov : ∀ q', M.ACovers (M.threadEnv u Y) D c₁ h₁ (c₂, h₂, r₁) q' →
      M.ACovers (M.threadEnv u Y) D c₁' h₁ (c₂, h₂, r₁) q')
    (hdiv : ∀ q', M.ADivAt (M.threadEnv u Y) D c₁ h₁ (c₂, h₂, r₁) q' →
      M.ADivAt (M.threadEnv u Y) D c₁' h₁ (c₂, h₂, r₁) q')
    (hinf : M.AInfs (M.threadEnv u Y) D c₁ h₁ (c₂, h₂, r₁) →
      M.AInfs (M.threadEnv u Y) D c₁' h₁ (c₂, h₂, r₁))
    (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    (hd : M.PDiv D c₁ c₂ w) : M.PDiv D c₁' c₂ w := by
  rcases hd.proof_shows hW hJ hL hc₁ hc₂ hu hw with ⟨q', h1⟩ | ⟨q', h1, hb⟩ | h1
  · exact PDiv.proof_of_divAt hW hL hc₂ hu hw (hdiv q' h1)
  · exact PDiv.proof_of_covers hW hL hc₂ hu hw (hcov q' h1) hb
  · exact PDiv.proof_of_infs hW hL hc₂ hu hw (hinf h1)

end Pool

theorem _root_.SSA.Nom.Res.proof_mk_join_congr (hW : NomSepAlg.W1 𝔸 W) {B₁ B₁' N F : Finset 𝔸}
    {x x' : X} {y : Y} {h₁ h₁' g w w' : W} (h : Res.mk B₁ (x, h₁) = Res.mk B₁' (x', h₁'))
    (hB : Disjoint B₁ F) (hB' : Disjoint B₁' F) (hy : supp y ⊆ F) (hg : supp g ⊆ F)
    (hN : N ⊆ F) (hj : Join h₁ g w) (hj' : Join h₁' g w') :
    Res.mk (N ∪ B₁) ((x, y), w) = Res.mk (N ∪ B₁') ((x', y), w') := by
  obtain ⟨π, hπ, hF, hfix, hmem⟩ := Res.exists_perm_of_mk_eq h F hB hB'
  have hπy : π • y = y := smul_eq_of_fixes_supp fun a ha => hF a (hy ha)
  have hπg : π • g = g := smul_eq_of_fixes_supp fun a ha => hF a (hg ha)
  have hx : π • x = x' := congrArg Prod.fst hπ
  have hh : π • h₁ = h₁' := congrArg Prod.snd hπ
  have hw : π • w = w' := by
    have := NomSepAlg.join_smul π hj
    rw [hh, hπg] at this
    exact join_func this hj'
  rw [Res.mk_eq_mk]
  refine ⟨π, ?_, fun a ha => ?_⟩
  · change ((π • x, π • y), π • w) = ((x', y), w')
    rw [hx, hπy, hw]
  · change a ∈ supp (𝔸 := 𝔸) ((x, y), w) at ha
    by_cases haF : a ∈ F
    · have hna : a ∉ B₁ := fun hb => Finset.disjoint_left.1 hB hb haF
      have hna' : a ∉ B₁' := fun hb => Finset.disjoint_left.1 hB' hb haF
      refine ⟨fun _ => hF a haF, ?_⟩
      rw [hF a haF]
      simp [hna, hna']
    · have hxw : a ∈ supp (𝔸 := 𝔸) (x, h₁) := by
        rw [supp_prod, supp_prod, hW _ _ _ hj] at ha
        rw [supp_prod]
        simp only [Finset.mem_union] at ha ⊢
        rcases ha with (h | h) | h | h
        · exact Or.inl h
        · exact (haF (hy h)).elim
        · exact Or.inr h
        · exact (haF (hg h)).elim
      have hπa : π a ∉ N := fun hb => by
        have h1 : π (π a) = π a := hF _ (hN hb)
        exact haF (π.injective h1 ▸ hN hb)
      have ha₂ : a ∉ N := fun hb => haF (hN hb)
      refine ⟨fun hn => hfix a hxw fun hb => hn (Finset.mem_union_right _ hb), ?_⟩
      change a ∈ N ∪ B₁ ↔ π a ∈ N ∪ B₁'
      simp only [Finset.mem_union, ha₂, hπa, false_or]
      exact hmem a hxw

theorem PExitsTo.proof_congr_along (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.PersInv L) {c₁ c₁' : Tree S.R X} {h₁ : W}
    (himp : ∀ (E : Env 𝔸 W) (D : Finset 𝔸) (q : E.Q), E.Fits h₁ q → ∀ (N : Finset 𝔸)
      (q'' : E.Q) (o : Res 𝔸 (X × W)),
      M.AExitsTo E D c₁ h₁ q N q'' o → M.AExitsTo E D c₁' h₁ q N q'' o)
    {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ u r₁ : W} {s₂ : Finset 𝔸} (hc₁ : J c₁ h₁)
    (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hD : s₂ ∪ supp w ⊆ D) {o : Res 𝔸 ((X × Y) × W)} (h : M.PExitsTo D c₁ c₂ w o) :
    M.PExitsTo D c₁' c₂ w o := by
  obtain ⟨B, x, y, w', hp, rfl⟩ := h
  obtain ⟨B₁, N, h₁', k', g', ea, e₂, hk', hj', rfl⟩ := hp.proof_along hW hJ hL hc₁ hc₂ hu hw
  obtain ⟨B₁', x', h'', ea', heq⟩ := himp _ D _ ⟨w, hw⟩ N _ _ ⟨B₁, x, h₁', ea, rfl⟩
  obtain ⟨w'', hj'', hp'⟩ := ea'.proof_pool hW hL rfl rfl hc₂ hu hw
  refine ⟨B₁' ∪ N, x', y, w'', hp', ?_⟩
  have hw₀ := hW _ _ _ hw
  have hr₁ := hW _ _ _ hu
  have hsup := e₂.supp_subset_union hI hs₂
  rw [supp_prod] at hsup
  have hF : s₂ ∪ supp h₂ ∪ N ⊆ D ∪ N := by
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with (ha | ha) | ha
    · exact Or.inl (hD (by simp [ha]))
    · exact Or.inl (hD (by simp [hw₀, hr₁, ha]))
    · exact Or.inr ha
  rw [Finset.union_comm B₁ N, Finset.union_comm B₁' N]
  refine Res.proof_mk_join_congr hW (F := D ∪ N) heq ea.proof_disjoint ea'.proof_disjoint
    (fun a ha => hF (hsup (Finset.mem_union_left _ ha))) ?_ Finset.subset_union_right hj' hj''
  intro a ha
  rw [hW _ _ _ hk'] at ha
  rcases Finset.mem_union.1 ha with ha | ha
  · exact hF (hsup (Finset.mem_union_right _ ha))
  · exact Finset.mem_union_left _ (hD (by simp [hw₀, hr₁, ha]))

theorem proof_par_congr_along (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J J' : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hJ' : M.PersInv J') (hL : M.PersInv L) {c₁ c₁' : Tree S.R X} {h₁ : W}
    (hag : M.AgreeAlong c₁ c₁' h₁) {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ u r₁ : W}
    {s₂ : Finset 𝔸} (hc₁ : J c₁ h₁) (hc₁' : J' c₁' h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hD : s₂ ∪ supp w ⊆ D) :
    (∀ o, M.PExitsTo D c₁ c₂ w o ↔ M.PExitsTo D c₁' c₂ w o) ∧
      (M.PDiv D c₁ c₂ w ↔ M.PDiv D c₁' c₂ w) := by
  have hf : (M.threadEnv u Y).Fits h₁ (c₂, h₂, r₁) := ⟨w, hw⟩
  refine ⟨fun o => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact PExitsTo.proof_congr_along hI hW hJ hL (fun E D q hf N q'' o => (hag.exits E D q hf N q'' o).1)
      hc₁ hc₂ hu hw hs₂ hD
  · exact PExitsTo.proof_congr_along hI hW hJ' hL (fun E D q hf N q'' o => (hag.exits E D q hf N q'' o).2)
      hc₁' hc₂ hu hw hs₂ hD
  · exact PDiv.proof_congr_along hW hJ hL (fun q' => (hag.covers _ D _ hf q').1)
      (fun q' => (hag.divAt _ D _ hf q').1) (hag.infs _ D _ hf).1 hc₁ hc₂ hu hw
  · exact PDiv.proof_congr_along hW hJ' hL (fun q' => (hag.covers _ D _ hf q').2)
      (fun q' => (hag.divAt _ D _ hf q').2) (hag.infs _ D _ hf).2 hc₁' hc₂ hu hw

end Machine

end SSA
