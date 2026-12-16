module

public import Silmaril.SSA.Krishnaswami9BA.RA.Along.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Along.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)
  {X : Type} [Nominal 𝔸 X]

theorem proof_eraseEnv_liftEnv (E₀ : Env 𝔸 W) : R.eraseEnv (R.liftEnv E₀) = E₀ := by
  obtain ⟨Q, frame, move⟩ := E₀
  have e : (fun q => R.erase (R.lift (frame q))) = frame := funext fun q => R.erase_lift _
  show (⟨Q, fun q => R.erase (R.lift (frame q)), move⟩ : Env 𝔸 W) = _
  rw [e]

theorem proof_eraseEnv_named {E : Env 𝔸 Mem} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) : (R.eraseEnv E).Named G where
  frame := fun π hπ q => by
    exact (congrArg R.erase (hN.frame π hπ q)).trans (R.erase_smul π _)
  move := hN.move
  made := hN.made

theorem NamesIn.proof_mono {E : Env 𝔸 Mem} [MulAction (FinPerm 𝔸) E.Q] {G G' : Finset 𝔸}
    (h : NamesIn E G) (hG : G ⊆ G') : NamesIn E G' :=
  ⟨fun s q hs => h.frame s q (hG.trans hs), fun s q N acc q' hs => h.made s q N acc q' (hG.trans hs)⟩

theorem proof_liftEnv_namesIn {E₀ : Env 𝔸 W} [MulAction (FinPerm 𝔸) E₀.Q] {G : Finset 𝔸}
    (hN : E₀.Named G) : NamesIn (R.liftEnv E₀) G :=
  ⟨fun _ q hs hq => by
    show supp (R.lift (E₀.frame q)) ⊆ _
    rw [R.supp_lift]
    exact (hN.mono hs).supp_frame hq, hN.made⟩

variable {R}

theorem proof_safe_node {V : RA.View 𝔸} {p g m : Mem} {a : S.Act} {κ : S.R a → Tree S.R X}
    (hc : R.Cur V p) (hnf : ¬ M.Faults (Tree.node a κ) (R.erase p)) (hj : Join p g m) :
    R.MR.step (⟨a.kind, (a.arg, V)⟩ : (S.withView 𝔸).Act) m ≠ none :=
  R.act_safe a.kind a.arg hc hj fun e => hnf ⟨_, _, a, κ, Machine.Reaches.refl _ _, rfl, e⟩

theorem proof_tstep_erase {V V' : RA.View 𝔸} {c c' : Tree S.R X} {p g m m' : Mem} {B : Finset 𝔸}
    (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) (hj : Join p g m)
    (hs : R.TStep V c m B V' c' m') :
    M.Step c (R.erase m) B c' (R.erase m') ∧ V ≤ V' ∧
      ∃ p', Join p' g m' ∧ R.Cur V' p' ∧ ¬ M.Faults c' (R.erase p') := by
  obtain ⟨a, κ, b, rfl, hact, hav, -, rfl⟩ := hs
  obtain ⟨⟨O, hstep, hmem, hsub, hdw⟩, hVV⟩ := R.act_erase a.kind a.arg V m B b V' m' hact
  have hS : M.Step (Tree.node a κ) (R.erase m) B (κ b) (R.erase m') :=
    ⟨a, κ, O, b, rfl, hstep, hmem, hsub, hav, hdw, rfl⟩
  have h0 : M.step a (R.erase p) ≠ none := fun e =>
    hnf ⟨_, _, a, κ, Machine.Reaches.refl _ _, rfl, e⟩
  obtain ⟨p', hj', hc', -, -⟩ := R.act_cur a.kind a.arg hc hj h0 B b V' m' hact
  refine ⟨hS, hVV, p', hj', hc', ?_⟩
  have hP := Machine.persInv_acts (M := M) (X := X) R.sc_w1 (𝒜 := fun _ => True)
    (fun a _ => (R.sc_localAct a).persAct)
  obtain ⟨h', hjh, -, hnf'⟩ := hP.frame
    ⟨⟨fun _ => True, trivial, fun _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩⟩, hnf⟩
    (R.erase_join hj) hS
  rwa [join_cancel (R.erase_join hj') hjh]

theorem proof_tstep_lift {V : RA.View 𝔸} {c c' : Tree S.R X} {p g m : Mem} {w' : W} {B : Finset 𝔸}
    (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) (hj : Join p g m)
    (hs : M.Step c (R.erase m) B c' w') (hdV : Disjoint B (supp V)) (hdm : Disjoint B (supp m)) :
    ∃ V' m', R.TStep V c m B V' c' m' ∧ R.erase m' = w' := by
  obtain ⟨a, κ, O, b, rfl, hstep, hmem, hsub, hav, hdw, rfl⟩ := hs
  have hda : Disjoint B (supp (𝔸 := 𝔸) a.arg) := by
    obtain ⟨s, hs, hd⟩ := hav
    rw [← ActSig.supp_act]
    exact hd.mono_right (supp_subset (Tree.supports_node_act hs))
  obtain ⟨V', m', hact, e⟩ := R.act_lift a.kind a.arg V m (proof_safe_node hc hnf hj) B b w'
    ⟨O, hstep, hmem, hsub, hdw⟩ hda hdV hdm
  exact ⟨V', m', ⟨a, κ, b, rfl, hact, hav, hdV, rfl⟩, e⟩

theorem proof_tstep_names {V V' : RA.View 𝔸} {c c' : Tree S.R X} {m m' : Mem} {B G : Finset 𝔸}
    (hs : R.TStep V c m B V' c' m') (hc : Supports (↑G : Set 𝔸) c) (hV : supp V ⊆ G)
    (hm : supp m ⊆ G) :
    Supports (↑(G ∪ B) : Set 𝔸) c' ∧ supp V' ⊆ G ∪ B ∧ supp m' ⊆ G ∪ B := by
  obtain ⟨a, κ, b, rfl, hact, hav, hdV, rfl⟩ := hs
  obtain ⟨⟨O₀, hstep₀, hmem₀, hsub₀, hdw₀⟩, -⟩ := R.act_erase a.kind a.arg V m B b V' m' hact
  have hS : M.Step (Tree.node a κ) (R.erase m) B (κ b) (R.erase m') :=
    ⟨a, κ, O₀, b, rfl, hstep₀, hmem₀, hsub₀, hav, hdw₀, rfl⟩
  have h1 := (hS.supports R.sc_noInvent hc).1
  rw [Finset.union_eq_left.2 ((R.supp_erase m).trans hm)] at h1
  obtain ⟨O, hstep, hmem, -, -⟩ := hact
  have ho := R.noInvent _ m O hstep _ hmem
  rw [Res.supp_mk, supp_actV] at ho
  have ha : supp (𝔸 := 𝔸) a.arg ⊆ G := by
    rw [← ActSig.supp_act]
    exact supp_subset (Tree.supports_node_act hc)
  have key : supp (𝔸 := 𝔸) (((b, V'), m') : (S.Ret a.kind × RA.View 𝔸) × Mem) ⊆ G ∪ B := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_right _ hxB
    · have h2 := ho (Finset.mem_sdiff.2 ⟨hx, hxB⟩)
      simp only [Finset.mem_union] at h2 ⊢
      rcases h2 with (h2 | h2) | h2
      · exact Or.inl (ha h2)
      · exact Or.inl (hV h2)
      · exact Or.inl (hm h2)
  refine ⟨h1, fun x hx => key ?_, fun x hx => key ?_⟩
  · rw [supp_prod, supp_prod]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  · rw [supp_prod]
    exact Finset.mem_union_right _ hx

section Erase

variable {E : Env 𝔸 Mem}

theorem ARuns.proof_erase {D : Finset 𝔸} {V V' : RA.View 𝔸} {c c' : Tree S.R X} {p p' : Mem}
    {q q' : E.Q} {B N : Finset 𝔸} (r : R.ARuns E D V c p q B N V' c' p' q') :
    R.Cur V p → ¬ M.Faults c (R.erase p) →
      M.ARuns (R.eraseEnv E) D c (R.erase p) q B N c' (R.erase p') q' ∧ V ≤ V' ∧ R.Cur V' p' ∧
        ¬ M.Faults c' (R.erase p') := by
  induction r with
  | refl D V c p q => exact fun hc hnf => ⟨Machine.ARuns.refl (E := R.eraseEnv E) D c _ q, fun _ => le_rfl, hc, hnf⟩
  | step hj hs hj' hd _ ih =>
    intro hc hnf
    obtain ⟨hS, hVV, p₁, hj₁, hc₁, hnf₁⟩ := proof_tstep_erase hc hnf hj hs
    obtain rfl := join_cancel hj₁ hj'
    obtain ⟨r', hVV', hc', hnf'⟩ := ih hc₁ hnf₁
    exact ⟨Machine.ARuns.step (E := R.eraseEnv E) (R.erase_join hj) hS (R.erase_join hj') hd r',
      fun a => (hVV a).trans (hVV' a), hc', hnf'⟩
  | move hm hj hd hdp _ _ ih =>
    intro hc hnf
    obtain ⟨r', hVV', hc', hnf'⟩ := ih hc hnf
    exact ⟨Machine.ARuns.move (E := R.eraseEnv E) hm (R.erase_join hj) hd
      (hdp.mono_right (R.supp_erase _)) r', hVV', hc', hnf'⟩

theorem ARuns.proof_reach {D : Finset 𝔸} {V V' : RA.View 𝔸} {c c' : Tree S.R X} {p p' : Mem}
    {q q' : E.Q} {B N : Finset 𝔸} (r : R.ARuns E D V c p q B N V' c' p' q') :
    (R.asys E).Reach (D, V, c, p, q) (D ∪ B ∪ N, V', c', p', q') := by
  induction r with
  | refl D V c p q =>
    rw [Finset.union_empty, Finset.union_empty]
    exact Sys.Reach.refl _
  | @step D V V' V'' c c' c'' p p' m m' p'' q q'' B B' N hj hs hj' hd _ ih =>
    have e : D ∪ (B ∪ B') ∪ N = D ∪ B ∪ B' ∪ N := by rw [Finset.union_assoc D B B']
    rw [e]
    exact (Sys.Reach.step (S := R.asys E) (s := (D, V, c, p, q)) (s' := (D ∪ B, V', c', p', q))
      ⟨m, B, m', hj, hs, hj', hd, rfl, rfl⟩).trans ih
  | @move D V V'' c c'' p m p'' q q' q'' B N N' acc hm hj hd hdp hdV _ ih =>
    have e : D ∪ B ∪ (N ∪ N') = D ∪ N ∪ B ∪ N' := by
      ext x
      simp only [Finset.mem_union]
      tauto
    rw [e]
    exact (Sys.Reach.move (S := R.asys E) (s := (D, V, c, p, q)) (s' := (D ∪ N, V, c, p, q'))
      (b := acc) ⟨N, m, hm, hj, hd, hdp, hdV, rfl, rfl, rfl, rfl⟩).trans ih

theorem proof_sim_erase : Sys.Sim (R.asys (X := X) E) (M.asys (R.eraseEnv E)) (ERel R E) where
  step := by
    rintro ⟨D, V, c, p, q⟩ _ ⟨D', V', c', p', q'⟩ ⟨rfl, hc, hnf⟩ ⟨m, B, m', hj, hs, hj', hd, hD, hq⟩
    dsimp only at hc hnf hj hs hj' hd hD hq
    subst hD
    obtain rfl := hq.symm
    obtain ⟨hS, -, p₁, hj₁, hc₁, hnf₁⟩ := proof_tstep_erase hc hnf hj hs
    obtain rfl := join_cancel hj₁ hj'
    exact ⟨(D ∪ B, c', R.erase p₁, q),
      ⟨R.erase m, B, R.erase m', R.erase_join hj, hS, R.erase_join hj', hd, rfl, rfl⟩,
      rfl, hc₁, hnf₁⟩
  move := by
    rintro ⟨D, V, c, p, q⟩ _ acc ⟨D', V', c', p', q'⟩ ⟨rfl, hc, hnf⟩
      ⟨N, m, hm, hj, hd, hdp, hdV, hD, hV, hc', hp⟩
    dsimp only at hc hnf hm hj hd hdp hdV hD hV hc' hp
    subst hD
    obtain rfl := hV.symm
    obtain rfl := hc'.symm
    obtain rfl := hp.symm
    exact ⟨acc, (D ∪ N, c, R.erase p, q'),
      ⟨N, R.erase m, hm, R.erase_join hj, hd, hdp.mono_right (R.supp_erase _), rfl, rfl, rfl⟩,
      fun h => h, rfl, hc, hnf⟩
  bot := by
    rintro ⟨D, V, c, p, q⟩ _ ⟨rfl, -, -⟩ hb
    exact hb

end Erase

section Lift

variable {E : Env 𝔸 Mem} [MulAction (FinPerm 𝔸) E.Q]

theorem proof_step_lift {D : Finset 𝔸} {V : RA.View 𝔸} {c c' : Tree S.R X} {p : Mem} {q : E.Q}
    {w w' h' : W} {B : Finset 𝔸} (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p))
    (k : RKnown E D V c p q) (hj : Join (R.erase p) (R.erase (E.frame q)) w)
    (hs : M.Step c w B c' w') (hj' : Join h' (R.erase (E.frame q)) w') (hd : Disjoint B D) :
    ∃ m V' m' p', Join p (E.frame q) m ∧ R.TStep V c m B V' c' m' ∧ Join p' (E.frame q) m' ∧
      R.erase p' = h' ∧ R.Cur V' p' ∧ ¬ M.Faults c' (R.erase p') ∧ RKnown E (D ∪ B) V' c' p' q := by
  obtain ⟨m, hjm, rfl⟩ := R.join_of_erase hj
  have hm : supp m ⊆ D := by
    rw [R.w1 _ _ _ hjm]
    exact Finset.union_subset k.part (k.env.frame D q subset_rfl k.state)
  obtain ⟨V', m', hts, rfl⟩ := proof_tstep_lift hc hnf hjm hs (hd.mono_right k.view) (hd.mono_right hm)
  obtain ⟨-, -, p₁, hj₁, hc₁, hnf₁⟩ := proof_tstep_erase hc hnf hjm hts
  obtain ⟨hc', hV', hm'⟩ := proof_tstep_names hts k.tree k.view hm
  have hp₁ : supp p₁ ⊆ D ∪ B := fun x hx =>
    hm' (by rw [R.w1 _ _ _ hj₁]; exact Finset.mem_union_left _ hx)
  exact ⟨m, V', m', p₁, hjm, hts, hj₁, join_cancel (R.erase_join hj₁) hj', hc₁, hnf₁,
    k.env.proof_mono Finset.subset_union_left, hc', hV', hp₁,
    k.state.mono (Finset.coe_subset.2 Finset.subset_union_left)⟩

theorem RKnown.proof_move {D N : Finset 𝔸} {V : RA.View 𝔸} {c : Tree S.R X} {p : Mem} {q q' : E.Q}
    {acc : Bool} (k : RKnown E D V c p q) (hm : E.move q N acc q') :
    RKnown E (D ∪ N) V c p q' :=
  ⟨k.env.proof_mono Finset.subset_union_left, k.tree.mono (Finset.coe_subset.2 Finset.subset_union_left),
    k.view.trans Finset.subset_union_left, k.part.trans Finset.subset_union_left,
    k.env.made D q N acc q' subset_rfl k.state hm⟩

theorem ARuns.proof_lift {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : (R.eraseEnv E).Q}
    {B N : Finset 𝔸} (r : M.ARuns (R.eraseEnv E) D c h q B N c' h' q') :
    ∀ {V : RA.View 𝔸} {p : Mem}, h = R.erase p → R.Cur V p → ¬ M.Faults c (R.erase p) →
      RKnown E D V c p q →
      ∃ V' p', R.ARuns E D V c p q B N V' c' p' q' ∧ R.erase p' = h' := by
  induction r with
  | refl D c h q =>
    rintro V p rfl - - -
    exact ⟨V, p, ARuns.refl D V c p q, rfl⟩
  | step hj hs hj' hd _ ih =>
    rintro V p rfl hc hnf k
    obtain ⟨m, V', m', p₁, hjm, hts, hj₁, e, hc₁, hnf₁, k₁⟩ := proof_step_lift hc hnf k hj hs hj' hd
    obtain ⟨V'', p'', r', e'⟩ := ih e.symm hc₁ hnf₁ k₁
    exact ⟨V'', p'', ARuns.step hjm hts hj₁ hd r', e'⟩
  | move hm hj hd hdh _ ih =>
    rintro V p rfl hc hnf k
    obtain ⟨m, hjm, -⟩ := R.join_of_erase hj
    obtain ⟨V'', p'', r', e'⟩ := ih rfl hc hnf (k.proof_move hm)
    exact ⟨V'', p'', ARuns.move hm hjm hd (hd.mono_right k.part) (hd.mono_right k.view) r', e'⟩

theorem proof_sim_lift : Sys.Sim (M.asys (R.eraseEnv E)) (R.asys (X := X) E) (LRel R E) where
  step := by
    rintro _ ⟨D, V, c, p, q⟩ ⟨D', c', h', q'⟩ ⟨⟨rfl, hc, hnf⟩, k⟩ ⟨w, B, w', hj, hs, hj', hd, hD, hq⟩
    dsimp only at hc hnf k hj hs hj' hd hD hq
    subst hD
    obtain rfl := hq.symm
    obtain ⟨m, V', m', p₁, hjm, hts, hj₁, rfl, hc₁, hnf₁, k₁⟩ := proof_step_lift hc hnf k hj hs hj' hd
    exact ⟨(D ∪ B, V', c', p₁, q), ⟨m, B, m', hjm, hts, hj₁, hd, rfl, rfl⟩,
      ⟨rfl, hc₁, hnf₁⟩, k₁⟩
  move := by
    rintro _ ⟨D, V, c, p, q⟩ acc ⟨D', c', h', q'⟩ ⟨⟨rfl, hc, hnf⟩, k⟩
      ⟨N, w, hm, hj, hd, hdh, hD, hc', hh⟩
    dsimp only at hc hnf k hm hj hd hdh hD hc' hh
    subst hD hh
    obtain rfl := hc'.symm
    obtain ⟨m, hjm, -⟩ := R.join_of_erase hj
    exact ⟨acc, (D ∪ N, V, c, p, q'),
      ⟨N, m, hm, hjm, hd, hd.mono_right k.part, hd.mono_right k.view, rfl, rfl, rfl, rfl⟩,
      fun h => h, ⟨rfl, hc, hnf⟩, k.proof_move hm⟩
  bot := by
    rintro _ ⟨D, V, c, p, q⟩ ⟨⟨rfl, -, -⟩, -⟩ hb
    exact hb

end Lift

theorem ARuns.proof_lift_frames {E₀ : Env 𝔸 W} [MulAction (FinPerm 𝔸) E₀.Q] {D : Finset 𝔸}
    {V : RA.View 𝔸} {c c' : Tree S.R X} {p : Mem} {h' : W} {q q' : E₀.Q} {B N : Finset 𝔸}
    (r : M.ARuns E₀ D c (R.erase p) q B N c' h' q') (hc : R.Cur V p)
    (hnf : ¬ M.Faults c (R.erase p)) (hN : E₀.Named D) (hct : Supports (↑D : Set 𝔸) c)
    (hV : supp V ⊆ D) (hp : supp p ⊆ D) (hq : Supports (↑D : Set 𝔸) q) :
    ∃ V' p', R.ARuns (R.liftEnv E₀) D V c p q B N V' c' p' q' ∧ R.erase p' = h' := by
  have k : RKnown (R.liftEnv E₀) D V c p q := ⟨proof_liftEnv_namesIn R hN, hct, hV, hp, hq⟩
  have r' : M.ARuns (R.eraseEnv (R.liftEnv E₀)) D c (R.erase p) q B N c' h' q' := by
    clear k hN hq
    obtain ⟨Q, frame, move⟩ := E₀
    have e : (fun q => R.erase (R.lift (frame q))) = frame := funext fun q => R.erase_lift _
    show M.ARuns (⟨Q, fun q => R.erase (R.lift (frame q)), move⟩ : Env 𝔸 W) D c (R.erase p) q B N
      c' h' q'
    rw [e]
    exact r
  exact ARuns.proof_lift r' rfl hc hnf k

section Shows

variable {E : Env 𝔸 Mem} {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree S.R X} {p : Mem} {q : E.Q}

theorem proof_erel_refl (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) :
    ERel R E (D, V, c, p, q) (D, c, R.erase p, q) :=
  ⟨rfl, hc, hnf⟩

theorem AExitsTo.proof_erase {N : Finset 𝔸} {q'' : E.Q} {o : Res 𝔸 (X × W)}
    (h : R.AExitsTo E D V c p q N q'' o) (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) :
    M.AExitsTo (R.eraseEnv E) D c (R.erase p) q N q'' o := by
  obtain ⟨B, V', x, p', r, rfl⟩ := h
  exact ⟨B, x, R.erase p', (r.proof_erase hc hnf).1.exits rfl, rfl⟩

theorem ACovers.proof_erase {q' : E.Q} (h : R.ACovers E D V c p q q') (hc : R.Cur V p)
    (hnf : ¬ M.Faults c (R.erase p)) : M.ACovers (R.eraseEnv E) D c (R.erase p) q q' := by
  obtain ⟨D', V', c', p', r⟩ := h
  obtain ⟨_, r', rfl, -, -⟩ := proof_sim_erase.reach (proof_erel_refl hc hnf) r
  exact ⟨_, _, _, r'⟩

theorem ADivAt.proof_erase {q' : E.Q} (h : R.ADivAt E D V c p q q') (hc : R.Cur V p)
    (hnf : ¬ M.Faults c (R.erase p)) : M.ADivAt (R.eraseEnv E) D c (R.erase p) q q' := by
  obtain ⟨D', V', c', p', r, hd⟩ := h
  obtain ⟨t, r', hrel⟩ := proof_sim_erase.reach (proof_erel_refl hc hnf) r
  have hd' := proof_sim_erase.div hrel hd
  obtain ⟨rfl, -, -⟩ := hrel
  exact ⟨_, _, _, r', hd'⟩

variable [MulAction (FinPerm 𝔸) E.Q]

theorem proof_aExitsTo_iff (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) (k : RKnown E D V c p q)
    {N : Finset 𝔸} {q'' : E.Q} {o : Res 𝔸 (X × W)} :
    R.AExitsTo E D V c p q N q'' o ↔ M.AExitsTo (R.eraseEnv E) D c (R.erase p) q N q'' o := by
  refine ⟨fun h => h.proof_erase hc hnf, ?_⟩
  rintro ⟨B, x, h', e, rfl⟩
  obtain ⟨V', p', r, rfl⟩ := ARuns.proof_lift e.runs rfl hc hnf k
  exact ⟨B, V', x, p', r, rfl⟩

theorem proof_aCovers_iff (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) (k : RKnown E D V c p q)
    {q' : E.Q} :
    R.ACovers E D V c p q q' ↔ M.ACovers (R.eraseEnv E) D c (R.erase p) q q' := by
  refine ⟨fun h => h.proof_erase hc hnf, ?_⟩
  rintro ⟨D', c', h', r⟩
  obtain ⟨⟨D₁, V₁, c₁, p₁, q₁⟩, r', ⟨e, -, -⟩, -⟩ :=
    proof_sim_lift.reach (R := LRel R E) (v := (D, V, c, p, q)) ⟨proof_erel_refl hc hnf, k⟩ r
  obtain ⟨rfl, rfl, -, rfl⟩ := Prod.mk.inj e |>.imp_right fun h =>
    (Prod.mk.inj h).imp_right fun h => Prod.mk.inj h
  exact ⟨_, _, _, _, r'⟩

theorem proof_aDivAt_iff (hc : R.Cur V p) (hnf : ¬ M.Faults c (R.erase p)) (k : RKnown E D V c p q)
    {q' : E.Q} :
    R.ADivAt E D V c p q q' ↔ M.ADivAt (R.eraseEnv E) D c (R.erase p) q q' := by
  refine ⟨fun h => h.proof_erase hc hnf, ?_⟩
  rintro ⟨D', c', h', r, hd⟩
  obtain ⟨⟨D₁, V₁, c₁, p₁, q₁⟩, r', hrel⟩ :=
    proof_sim_lift.reach (R := LRel R E) (v := (D, V, c, p, q)) ⟨proof_erel_refl hc hnf, k⟩ r
  have hd' := proof_sim_lift.div hrel hd
  obtain ⟨⟨e, -, -⟩, -⟩ := hrel
  obtain ⟨rfl, rfl, -, rfl⟩ := Prod.mk.inj e |>.imp_right fun h =>
    (Prod.mk.inj h).imp_right fun h => Prod.mk.inj h
  exact ⟨_, _, _, _, r', hd'⟩

end Shows

end Over

end RAV

end SSA
