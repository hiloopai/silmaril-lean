module

public import Silmaril.SSA.Krishnaswami.Run.Div.Thms
public import Silmaril.SSA.Krishnaswami.Par.GhostAlong.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Embed.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Pool.Thms
import Silmaril.SSA.Krishnaswami.Thread.SafeDNames.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/lab-assertions-threads.md` §§10.5, 10.8.
New Silmaril proofs for a diverging thread and closed scheduler observations.
See NOTICES/KrishnaswamiSSA for provenance. -/

public section

universe u

namespace SSA.Machine

open Nom
open scoped Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W} {w : W}
  {σ : St 𝔸 S X} {i : Thr 𝔸} {c : Tree S.R Y} {D : Finset 𝔸}

namespace ParallelProofs

private theorem only_bot : M.DivOnly (⊥ : Tree S.R X) w := by
  refine ⟨M.not_faults_bot, M.diverges_bot, ?_⟩
  rintro _ ⟨_, _, _, he, _⟩
  exact M.not_exits_bot he

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem const_bottom :
    FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸) (fun _ : Y => (⊥ : Tree S.R X)) :=
  fun π _ _ => Tree.smul_bot π

private theorem div_then_bot (hE : M.Equivariant) (hd : M.Diverges c w ∨ ∃ o, M.ExitsTo c w o) :
    M.Diverges (c.bind fun _ => (⊥ : Tree S.R X)) w := by
  rcases hd with hd | ⟨_, B, y, v, he, _⟩
  · exact Diverges.bind_left hE const_bottom hd
  · exact Diverges.bind_right const_bottom he (Finset.disjoint_empty_right B) M.diverges_bot

theorem out_then_bot_iff (hE : M.Equivariant) (hc : Supports (↑D : Set 𝔸) c) :
    M.out (c.bind fun _ => (⊥ : Tree S.R X)) w = M.out (⊥ : Tree S.R X) w ↔
      ¬ M.Faults c w ∧ (M.Diverges c w ∨ ∃ o, M.ExitsTo c w o) := by
  constructor
  · intro eq
    obtain ⟨nf, hd, _⟩ := DivOnly.of_out_eq only_bot eq
    refine ⟨fun hf => nf (Halts.bind_left hE hE.fault const_bottom hf), ?_⟩
    rcases Diverges.of_bind hE hc hd ∅ with d | ⟨B, y, v, he, _⟩
    · exact .inl d
    · exact .inr ⟨_, B, y, v, he, rfl⟩
  · rintro ⟨nf, hd⟩
    refine DivOnly.out_eq ⟨fun hf => ?_, div_then_bot hE hd, ?_⟩ only_bot
    · rcases Halts.of_bind hE hE.fault hc hf ∅ with f | ⟨_, _, _, _, _, f⟩
      · exact nf f
      · exact M.not_faults_bot f
    · rintro _ ⟨_, _, _, he, _⟩
      obtain ⟨_, _, _, _, _, _, _, bad, _⟩ := he.of_bind hE hc ∅
      exact M.not_exits_bot bad

theorem poolDiverges_of_thr (hE : M.Equivariant) (hI : M.NoInvent)
    {d : Tree S.R X} (ht : σ.tree i = some (Tree.thr d))
    (hd : M.Diverges d w) : M.PoolDiverges σ w := by
  have hs : Supports (↑(supp (𝔸 := 𝔸) σ) : Set 𝔸) d := by
    intro π fix
    apply Tree.thr_injective (𝔸 := 𝔸)
    rw [← Tree.smul_thr]
    exact St.supports_tree (supp_supports σ) ht π fix
  refine ⟨fun τ v => ∃ d : Tree S.R X, ∃ E : Finset 𝔸,
    τ.tree i = some (Tree.thr d) ∧ Supports (↑E : Set 𝔸) d ∧ M.Diverges d v, ⟨d, supp σ, ht, hs, hd⟩, ?_⟩
  rintro τ v ⟨q, E, hq, he, hd⟩
  rcases (hd.divD hE hI he (supp τ)).unfold with rfl | ⟨B, q', v', st, dis, dv⟩
  · exact .inl ⟨i, by rwa [Tree.thr_bot] at hq⟩
  obtain ⟨E', he'⟩ := st.fs he
  obtain ⟨⟨k, a⟩, f, O, b, rfl, step, mem, sub, _, hw, rfl⟩ := st
  rw [Tree.thr_node] at hq
  refine .inr ⟨B, _, v', PoolStep.base hq ⟨O, step, mem, sub, hw⟩ dis, f b, E', ?_, he', dv.diverges⟩
  exact St.tree_setTree_self (St.mem_threads.mpr ⟨_, hq⟩) ⟨E', Tree.thr_supports he'⟩

/-- An active thread without any returning or stopping leaf. Track it
through changes to the scheduler, even across detachment. -/
private def Live (Y : Type u) (σ : St 𝔸 S X) (i : Thr 𝔸) : Prop :=
  ∃ c : Tree S.R Y, σ.tree i = some (Tree.thr (c.bind fun _ => (⊥ : Tree S.R X)))

omit [Infinite 𝔸] [Nominal 𝔸 Y] in
private theorem Live.shape (h : Live Y σ i) :
    σ.tree i = some ⊥ ∨ ∃ (k : S.Kind) (v : S.Arg k) (f : S.Ret k → Tree S.R Y),
      σ.tree i = some (Tree.node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) fun r =>
        Tree.thr ((f r).bind fun _ => (⊥ : Tree S.R X))) := by
  obtain ⟨e, ht⟩ := h
  rcases Tree.cases e with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, f, rfl⟩
  · exact .inl (by rwa [Tree.bot_bind, Tree.thr_bot] at ht)
  · exact .inl (by rwa [Tree.ret_bind, Tree.thr_bot] at ht)
  · exact .inr ⟨k, v, f, by rwa [Tree.bind_node, Tree.thr_node] at ht⟩

omit [Infinite 𝔸] [Nominal 𝔸 Y] in
private theorem Live.enabled (h : Live Y σ i) : σ.Enabled i := by
  rcases h.shape with bot | ⟨k, v, f, eq⟩
  · exact ⟨_, bot, σ.enabledT_bot⟩
  · exact ⟨_, eq, σ.enabledT_base k v _⟩

omit [Infinite 𝔸] [Nominal 𝔸 Y] in
private theorem Live.other (h : Live Y σ i) {j : Thr 𝔸} {k : ThrKind.{u}} {v : ThrKind.Arg 𝔸 k}
    {κ : (thrSig 𝔸 S).R ⟨.inr k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree j = some (Tree.node ⟨.inr k, v⟩ κ)) : i ≠ j := by
  rintro rfl
  rcases h.shape with bot | ⟨k', v', f, eq⟩
  · exact Tree.bot_ne_node _ _ (Option.some.inj (bot.symm.trans ht))
  · exact Sum.inl_ne_inr (congrArg ActSig.Act.kind (Tree.node_act_inj (Option.some.inj (eq.symm.trans ht))))

omit [Nominal 𝔸 Y] in
private theorem Live.step (h : Live Y σ i) {τ : St 𝔸 S X} {v : W} {B : Finset 𝔸}
    (st : M.PoolStep σ w B τ v) : Live Y τ i := by
  have same : ∀ τ : St 𝔸 S X, τ.tree i = σ.tree i → Live Y τ i :=
    fun _ e => h.imp fun _ ht => e.trans ht
  cases st with
  | @base j k a κ _ _ _ b ht _ _ =>
    by_cases e : i = j
    · subst j
      rcases h.shape with bot | ⟨k', a', f, eq⟩
      · exact (Tree.bot_ne_node _ _ (Option.some.inj (bot.symm.trans ht))).elim
      have en := Option.some.inj (ht.symm.trans eq)
      have ea := Tree.node_act_inj en
      cases Sum.inl.inj (congrArg ActSig.Act.kind ea)
      cases ea
      have hb : Supports (↑(supp (𝔸 := 𝔸) σ ∪ supp b) : Set 𝔸) b :=
        supports_mono Finset.subset_union_right (supp_supports b)
      have hs : HasSupp (κ b) := ⟨supp σ ∪ supp b,
        Tree.supports_sub_of_supports (St.supports_tree (supp_supports σ) ht) Finset.subset_union_left
          hb⟩
      exact ⟨f b, (St.tree_setTree_self (St.mem_threads.mpr ⟨_, ht⟩) hs).trans
        (congrArg some (congrFun (Tree.node_inj en) b))⟩
    · exact same _ (St.tree_setTree_of_ne e _)
  | fork ht fr _ =>
    apply same
    rw [St.tree_addThr_of_ne, St.tree_setTree_of_ne (h.other ht)]
    rintro rfl
    obtain ⟨e, he⟩ := h
    exact fr (St.thr_dom_subset (supp_supports σ) (St.inl_mem_threads.mp (St.mem_threads.mpr ⟨_, he⟩)))
  | join ht ready =>
    apply same
    rw [St.tree_dropThr_of_ne, St.tree_setTree_of_ne (h.other ht)]
    rintro rfl
    obtain ⟨e, he, ok⟩ := h.enabled
    obtain ⟨q, hq, done⟩ := ready
    rw [St.tree_inl, hq] at he
    exact ok.1 (Option.some.inj he ▸ done)
  | detach ht _ => exact same _ ((St.tree_detach ..).trans (St.tree_setTree_of_ne (h.other ht) _))
  | newlock ht _ _ => exact same _ (St.tree_setTree_of_ne (h.other ht) _)
  | acquire ht _ => exact same _ (St.tree_setTree_of_ne (h.other ht) _)
  | release ht _ => exact same _ (St.tree_setTree_of_ne (h.other ht) _)
  | destroy ht _ => exact same _ (St.tree_setTree_of_ne (h.other ht) _)

omit [Nominal 𝔸 Y] in
theorem not_poolExits_then_bot (ht : σ.tree i = some (Tree.thr (c.bind fun _ => (⊥ : Tree S.R X))))
    {B : Finset 𝔸} {x : X} {v : W} : ¬ M.PoolExits σ w B x v := by
  intro he
  have h : Live Y σ i := ⟨c, ht⟩
  clear ht
  induction he with
  | done hdone => exact St.not_done_of_enabled h.enabled ⟨_, hdone⟩
  | step st _ ih => exact ih (h.step st)

private theorem pool_only (hE : M.Equivariant) (nf : ¬ M.PoolFaults σ w) (dv : M.PoolDiverges σ w)
    (no : ∀ B x v, ¬ M.PoolExits σ w B x v) : M.withSched.out (run σ) w = some {none} := by
  rw [← M.withSched.out_bot (X := X) w]
  refine DivOnly.out_eq ⟨fun f => nf ((faults_run_iff hE).mp f), diverges_of_poolDiverges hE dv, ?_⟩ only_bot
  intro o he
  obtain ⟨_, _, _, run, _⟩ := (exitsTo_run_iff hE).mp he
  exact no _ _ _ run

theorem out_run_then_bot (hE : M.Equivariant) (hI : M.NoInvent)
    (ht : σ.tree i = some (Tree.thr (c.bind fun _ => (⊥ : Tree S.R X))))
    (nf : ¬ M.PoolFaults σ w) (hd : M.Diverges c w ∨ ∃ o, M.ExitsTo c w o) :
    M.withSched.out (run σ) w = some {none} := by
  have dv := poolDiverges_of_thr hE hI ht (div_then_bot hE hd)
  refine pool_only hE nf dv fun _ _ _ run => ?_
  exact not_poolExits_then_bot ht run

theorem out_run_bot (hE : M.Equivariant) (ht : σ.tree i = some ⊥) (nf : ¬ M.PoolFaults σ w) :
    M.withSched.out (run σ) w = some {none} := by
  have dv : M.PoolDiverges σ w := ⟨fun τ _ => τ.tree i = some ⊥, ht, fun _ _ h => .inl ⟨i, h⟩⟩
  refine pool_only hE nf dv fun _ _ _ run => ?_
  exact not_poolExits_then_bot (c := (⊥ : Tree S.R X)) (by rwa [Tree.bot_bind, Tree.thr_bot]) run

theorem out_run_exhale_bot {Srt : Type u} {El : Srt → Type u} [∀ t, Nominal 𝔸 (El t)] {t : Srt}
    {F : Fam 𝔸 (El t) W} {τ : St 𝔸 (ghostSig 𝔸 S El W) X}
    (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (ht : τ.tree i = some (Tree.thr ((exhaleT S t F).bind fun _ => ⊥)))
    (nf : ¬ (M.withGhostT El).PoolFaults τ w) :
    (M.withGhostT El).withSched.out (run τ) w = some {none} := by
  have ok : (M.withGhostT El).step (exhA S t F) w ≠ none := by
    intro bad
    erw [exhaleT, Tree.op, Tree.bind_node, Tree.thr_node] at ht
    exact nf ⟨τ, w, .refl .., .base ht bad⟩
  have hf : F.Determinate := by
    by_contra hn
    exact ok (only_step_not (M := M.withGhost El) (a := exhA S t F) hn w)
  have e := withGhostT_step_exhale (M₀ := M) hf w
  obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.mp ok
  have hn := orFault_ne_none (e.symm.trans_ne ok)
  rw [orFault_eq_some (e.symm.trans hO)] at hn
  obtain ⟨o, ho⟩ := hn
  exact out_run_then_bot (withGhostT_equivariant hE) (withGhostT_noInvent hI hW) ht nf
    (.inr ⟨o, exitsTo_op_iff.mpr ⟨O, hO, ho⟩⟩)

end ParallelProofs

end SSA.Machine
