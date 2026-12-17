module

public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackRun.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackInvStep.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackInvThr.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackInvEnv.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackStepOwn.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackStepOut.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackStepStop.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackThrBase.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackThrNode.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackOwn.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackEnv.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackEnvE.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackMid.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackAct.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackBind.Thms
public import Silmaril.SSA.KrishnaswamiUnifCounting.Thread.PoolLazyBackPub.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackOk.lean
   Revision 710257e12e8dac0ef061768bb347ce4983dafd56. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V710257e1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] in
private theorem move_cont_false {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ : Part 𝔸 W Fml} {t : 𝔸} {z : Z}
    {r : Part 𝔸 W Fml} {o : Option Fml} (h : Move sem σ g (.cont t z r o) σ₁ g₁)
    (hout : σ.out = FMap.empty) : False := by
  cases h with
  | cont ho _ _ =>
    rw [hout] at ho
    simp [FMap.empty] at ho

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] in
private theorem move_not_cont {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml Z} (h : Move sem σ g l σ₁ g₁) (hout : σ.out = FMap.empty) :
    ∀ (t : 𝔸) (z : Z) (r : Part 𝔸 W Fml) (o : Option Fml), l ≠ .cont t z r o := by
  rintro t z r o rfl
  exact move_cont_false h hout

private theorem LzBd.given_nonempty {Q : Type u} [MulAction (FinPerm 𝔸) Q]
    {x y : LzSt 𝔸 S W Fml Y Q} {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) : l.given.Nonempty := by
  induction h with
  | one _ hu _ _ => exact ⟨_, hu⟩
  | more _ _ hu _ _ => exact ⟨_, hu⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem LzPub.given_eq {E' : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E'.Q]
    {y x₁ : LzSt 𝔸 S W Fml Y E'.Q} {l : MvLbl 𝔸 W Fml Z} (h : LzPub sem E' y l x₁) :
    l.given = ∅ := by
  cases h <;> rfl

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem bsEnv_keep {E' : SSA.Pool.Env 𝔸 W Fml Y} {σa σb : Cfg 𝔸 S W Fml Y} {ga gb : Part 𝔸 W Fml}
    {qa qb : E'.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Y} {acc : Bool}
    (h : BsEnv sem E' (σa, ga, qa) B N l acc (σb, gb, qb)) (hσ : σb = σa) :
    E'.move qa B N l acc qb ∧
      (∀ l₀, l = .node l₀ → Disjoint l₀.new (σa.pool.dom ∪ σa.out.dom)) ∧
      MvOk sem (E'.part qa) l (E'.part qb) ∧ BigJoin (σa.part (E'.part qb)) σa.slots gb := by
  cases h with
  | env hm hnew hok hprod => exact ⟨hm, hnew, hok, hprod⟩
  | @take _ _ _ _ _ _ _ s _ _ _ _ hs _ _ _ =>
    exfalso
    have := congrArg (fun c : Cfg 𝔸 S W Fml Y => c.out.val s) hσ
    simp [Cfg.dropTok, Cfg.dropOut, hs] at this

private def BackRestOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (fz : Z → Y) (own : W → Finset 𝔸) (G : Finset 𝔸)
    (F : E.Q → Prop) (bs : List (𝔸 × 𝔸))
    (gh : BkGh 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Z) (g z : Part 𝔸 W Fml)
    (y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Z)
    (acc : Bool) (σ₁ : Cfg 𝔸 S W Fml Z) (g₁ : Part 𝔸 W Fml)
    (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) : Prop :=
  ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
    LzBackT M sem E F fz bs gh D σ g y D' σ' x' →
    BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E F).part y.env) (E.part y.env.env) →
    Supports (↑D : Set 𝔸) σ → Supports (↑D : Set 𝔸) y →
    FitsAt sem σ g z → Disjoint l.names y.wait → Disjoint l.names x₁.wait →
    Move sem σ g l σ₁ g₁ → Fits sem σ₁ g₁ → Disjoint B (D ∪ supp z.1) →
    σ.out = FMap.empty → σ₁.out = FMap.empty → PrAt bs x₁ →
    g.2 = y.shown.2 → g₁.2 = x₁.shown.2 → N ⊆ x₁.seen → HeapOk bs g₁ x₁ →
    BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x₁
      ((SSA.SC.Pool.Env.liberal M sem E F).part x₁.env) (E.part x₁.env.env) →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F fz bs gh (D ∪ N ∪ supp z.1) σ₁ x₁.shown x₁ D'' σ'' x'' ∧
      ((acc = false ∧ (D'', σ'', x'') = (D', σ', x')) ∨
        ((sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).step (D', σ', x') (D'', σ'', x'') ∧
          (acc = true → F y.env.env)) ∨
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (D', σ', x') acc (D'', σ'', x''))

private theorem BackRestAt.ok {gh : BkGh 𝔸} {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z}
    {g g₁ z : Part 𝔸 W Fml} {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
    (h : BackRestAt M sem E fz own G F bs gh D σ g z y B N l acc σ₁ g₁ x₁) :
    BackRestOk M sem E fz own G F bs gh D σ g z y B N l acc σ₁ g₁ x₁ := by
  intro D' σ' x' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  obtain ⟨D'', σ'', x'', hB, hd⟩ := h D' σ' x' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  exact ⟨D'', σ'', x'', hB, Or.inr hd⟩

private theorem BackStayAt.ok {gh : BkGh 𝔸} {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z}
    {g g₁ z : Part 𝔸 W Fml} {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
    (h : BackStayAt M sem E fz own G F bs gh D σ g z y B N l σ₁ g₁ x₁) (hacc : acc = false) :
    BackRestOk M sem E fz own G F bs gh D σ g z y B N l acc σ₁ g₁ x₁ := by
  intro D' σ' x' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  exact ⟨D', σ', x', h D' σ' x' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18,
    Or.inl ⟨hacc, rfl⟩⟩

private theorem back_rest_thr (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (SSA.SC.Pool.Env.liberal M sem E F).Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml Z}
    (hT : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G Rs y B N l x₁) {acc : Bool}
    (hacc : acc = true → F (y.env : LibSt 𝔸 S W Fml Y E.Q).env)
    (hhid : Disjoint l.names (y.env : LibSt 𝔸 S W Fml Y E.Q).free)
    (hg : (g = y.shown ∧ g₁ = x₁.shown) ∨ l.given.Nonempty) (hzD : supp z.1 ⊆ D) :
    BackRestAt M sem E fz own G F bs gh D σ g z y B N l acc σ₁ g₁ x₁ ∧
      BackInvRestAt M sem E own G F gh D σ g z y B N l σ₁ g₁ x₁ := by
  cases hT with
  | @out σ₂ σ₂' g₂ g₂' k q s B N V P sn bd l l₀ hl hbs hmade hrel hstp hprod =>
    have hg1 := fun he : l.given = ∅ =>
      hg.resolve_right (by rw [he]; exact Finset.not_nonempty_empty)
    by_cases hb : ∃ (k : S.Kind) (v : S.Arg k)
        (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
        σ₂.pool.val s = some (Tree.node ⟨.inl k, v⟩ κ, p)
    · obtain ⟨k, v, κ, p, hb⟩ := hb
      exact ⟨back_thr_out_base H hl hbs hmade hrel hstp hprod hhid hzD hb hacc,
        backInv_thr_out H hl hbs hmade hrel hstp hprod hhid⟩
    · exact ⟨back_thr_out_node H hl hbs hmade hrel hstp hprod hhid
        hzD hg1 (fun k v κ p h => hb ⟨k, v, κ, p, h⟩) hacc,
        backInv_thr_out H hl hbs hmade hrel hstp hprod hhid⟩
  | own hpe hst hna hj hjk hprod hsh hsup =>
    exact ⟨back_thr_own H hpe hst hna hj hjk hprod hsh hsup hzD hacc,
      backInv_thr_own H hpe hst hna hj hjk hprod hsh hsup⟩
  | resume =>
    refine ⟨?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ hmove _ _ hout
      exact (move_cont_false hmove hout).elim
    · intro _ _ _ _ _ _ hmove _ _ hout
      exact (move_cont_false hmove hout).elim

private theorem back_rest (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {acc : Bool}
    (hmv : (Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free)
      Rs fun x => F x.env).move y B N l acc x₁)
    (hg : (g = y.shown ∧ g₁ = x₁.shown) ∨ l.given.Nonempty) (hzD : supp z.1 ⊆ D) :
    BackRestOk M sem E fz own G F bs gh D σ g z y B N l acc σ₁ g₁ x₁ ∧
      BackInvRestAt M sem E own G F gh D σ g z y B N l σ₁ g₁ x₁ := by
  obtain ⟨hm, -, -, -, hstpR⟩ := hmv
  have hgE : l.given = ∅ → g = y.shown ∧ g₁ = x₁.shown := fun he =>
    hg.resolve_right (by rw [he]; exact Finset.not_nonempty_empty)
  rcases hm with ⟨hT, hF, hhid⟩ | ⟨hP, rfl, rfl, rfl, hhid⟩ | ⟨l₀, hl, hE, hkeep⟩
  · obtain ⟨h1, h2⟩ := back_rest_thr H hT hF hhid hg hzD
    exact ⟨h1.ok, h2⟩
  · rcases hg with ⟨rfl, rfl⟩ | hne
    · exact ⟨(back_pub_at H hP hhid).ok rfl, backInv_pub H hP hhid⟩
    · rw [LzPub.given_eq hP] at hne
      exact absurd hne Finset.not_nonempty_empty
  · obtain ⟨hm', hnew, hok, hprod⟩ := bsEnv_keep hE hkeep.1
    rcases hm' with ⟨hlb, hF⟩ | ⟨hE', hfp⟩
    · exact ⟨BackRestAt.ok fun D' σ' x' hB hI => back_env_thr (hacc := hF) H hl hlb hnew hok hprod
          hkeep hzD hgE hstpR hI.libOld D' σ' x' hB hI,
        backInv_env_thr H hl hlb hnew hok hprod hkeep⟩
    · exact ⟨(back_env_E H hl hE' hfp hnew hok hprod hkeep hzD hgE hstpR).ok,
        backInv_env_E H hl hE' hfp hnew hok hprod hkeep⟩

private theorem back_step_tact (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs F).Q} {z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R Z} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {T' : Tbl 𝔸 W Fml}
    (ht : σ.pool.val t = some (c, p)) (hn : NodeOf c l B N c')
    (hact : TAct sem σ.toTbl p l T' p') (hσ₁ : σ₁ = (σ.withTbl T').setThr t c' p') :
    BackStepAt M sem E fz own G Rs F bs gh D σ q z t B N σ₁ := by
  by_cases hin : l.made ≠ ∅ ∨ (Lbl.ent l) ∈ gh.Pc
  · exact back_step_tact_own H ht hn hact hσ₁ hin
  · obtain ⟨h1, h2⟩ := not_or.1 hin
    exact back_step_tact_out H ht hn hact hσ₁ (not_not.1 h1) h2

theorem proof_backInvOk (H : BackHyp M sem E fz own G) : BackInvOk M sem E own G Rs F := by
  intro v v' htr hK hsh hsh' hsafe hout hout' hI
  let _ : MulAction (FinPerm 𝔸) (Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E F) G
      (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs fun x => F x.env).Q :=
    inferInstanceAs (MulAction (FinPerm 𝔸) (LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)))
  obtain ⟨⟨D, σ, q⟩, gh⟩ := v
  rcases htr with hs | ⟨acc, hm, hg⟩
  · cases hs with
    | mk hfit hst hd => exact backInv_step H hI hK hsafe hsh hfit hst hd hout hout'
  · obtain ⟨s', gh'⟩ := v'
    dsimp only at hg
    subst hg
    rcases q with x | xg
    · obtain ⟨D₁, σ₁, q₁⟩ := s'
      have hDx : Supports (↑D : Set 𝔸) x := supports_lzOf hK.state
      cases hm with
      | @mk _ _ _ _ _ B N l z hfit hmv hmove hfits hd =>
        rcases q₁ with x₁ | ⟨x₁, g'⟩
        · exact (back_rest (bs := []) H hmv (Or.inl ⟨rfl, rfl⟩) (Known.supp_whole hK hfit)).2 hI
            hK.pool hDx hfit hmv.2.1 hmv.2.2.1 hmove hfits hd hout hout' rfl rfl
        · obtain ⟨y₀, hbd, hmv₀, -⟩ := hmv
          have hgiven : l.given ⊆ D := hmove.given_subset hK.pool
          have hI₀ := BackInv.bind H.ownEq hI hbd hgiven
          have hDy₀ : Supports (↑D : Set 𝔸) y₀ := by
            have := (LzBd.made hbd).2 D hDx
            rwa [Finset.union_eq_left.2 hgiven] at this
          exact (back_rest (bs := []) (g := x.shown) H hmv₀ (Or.inr (LzBd.given_nonempty hbd))
            (Known.supp_whole hK hfit)).2 hI₀
            hK.pool hDy₀ hfit hmv₀.2.1 hmv₀.2.2.1 hmove hfits hd hout hout'
            (LzBd.shown_tok (_root_.SSA.V6807f849.SC.Pool.BackInv.shWait hI) hbd).symm hsh'
    · exact backInv_inr H hI hK hm

theorem proof_backStepOk (H : BackHyp M sem E fz own G) : BackStepOk M sem E fz own G Rs F bs := by
  intro D σ q gh v D' σ' x' hB hI hK hsh hbk hsafe hout hout' hpr hI'
  cases hbk with
  | @mk _ _ σ₁ _ t B N z _ hfit hst hd =>
    have key : BackStepAt M sem E fz own G Rs F bs gh D σ q z t B N σ₁ := by
      have hst0 := hst
      cases hst0 with
      | base ht _ _ _ _ => exact back_step_base_at H ht
      | fork ht _ _ _ _ _ _ _ _ => exact back_step_fork H ht
      | stop ht _ _ _ => exact back_step_stop H ht
      | stopRest ht _ _ _ _ => exact back_step_stop H ht
      | ret _ =>
        exfalso
        have := congrArg (fun m => m.val t) hout'
        simp [Cfg.putOut] at this
      | join ht hact => exact back_step_tact H ht NodeOf.join hact rfl
      | detach ht hact => exact back_step_tact H ht NodeOf.detach hact rfl
      | newlock ht hact => exact back_step_tact H ht NodeOf.newlock hact rfl
      | acquire ht hact => exact back_step_tact H ht NodeOf.acquire hact rfl
      | release ht hact => exact back_step_tact H ht NodeOf.release hact rfl
      | destroy ht hact => exact back_step_tact H ht NodeOf.destroy hact rfl
    exact key D' σ' x' hB hI hK hsh hfit hst hd hsafe hout hout' hpr hI'

theorem proof_backMoveOk (H : BackHyp M sem E fz own G) : BackMoveOk M sem E fz own G Rs F bs := by
  intro D σ q gh acc v D' σ' x' hB hI hK hm hout hout' hpr hI' hsh'
  let _ : MulAction (FinPerm 𝔸) (Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E F) G
      (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs fun x => F x.env).Q :=
    inferInstanceAs (MulAction (FinPerm 𝔸) (LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)))
  rcases q with x | xg
  · obtain ⟨D₁, σ₁, q₁⟩ := v
    have hDx : Supports (↑D : Set 𝔸) x := supports_lzOf hK.state
    cases hm with
    | @mk _ _ _ _ _ B N l z hfit hmv hmove hfits hd =>
      rcases q₁ with x₁ | ⟨x₁, g'⟩
      · exact (back_rest (bs := bs) H hmv (Or.inl ⟨rfl, rfl⟩) (Known.supp_whole hK hfit)).1 D' σ' x'
          hB hI hK.pool hDx hfit hmv.2.1 hmv.2.2.1 hmove hfits hd hout hout' hpr rfl rfl hmv.2.2.2.1
          (heapOk_inl H hI' hpr) hI'
      · obtain ⟨y₀, hbd, hmv₀, hok⟩ := hmv
        have hgiven : l.given ⊆ D := hmove.given_subset hK.pool
        have hpr₀ : PrAt bs y₀ := by
          obtain ⟨hb, hw, hs⟩ := rest_move_keeps hmv₀ (move_not_cont hmove hout)
          exact PrAt.of_keeps hb hw hs hpr
        obtain ⟨hB₀, hI₀⟩ :=
          LzBack.iff.1 (LzBack.bind H.ownEq (LzBack.iff.2 ⟨hB, hI⟩) hbd hgiven hpr₀)
        have hDy₀ : Supports (↑D : Set 𝔸) y₀ := by
          have := (LzBd.made hbd).2 D hDx
          rwa [Finset.union_eq_left.2 hgiven] at this
        have hheap :=
          heapOk_mid H hI hK.pool hDx hfit hbd hmv₀ hok hmove hfits hd hout hout' hpr hI' hsh'
        have he : y₀.env.env = x.env.env := hB₀.env_eq.symm.trans hB.env_eq
        obtain ⟨D'', σ'', x'', hB'', hrun⟩ :=
          (back_rest (bs := bs) (g := x.shown) H hmv₀ (Or.inr (LzBd.given_nonempty hbd))
            (Known.supp_whole hK hfit)).1 D' σ' x' hB₀
            hI₀ hK.pool hDy₀ hfit hmv₀.2.1 hmv₀.2.2.1 hmove hfits hd hout hout' hpr
            (LzBd.shown_tok (_root_.SSA.V6807f849.SC.Pool.BackInv.shWait hI) hbd).symm hsh' hmv₀.2.2.2.1 hheap hI'
        refine ⟨D'', σ'', x'', LzBackT.reheap hB'' hheap, ?_⟩
        rcases hrun with h | ⟨h1, h2⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h1, fun h => he ▸ h2 h⟩)
        · exact Or.inr (Or.inr h)
  · obtain ⟨hacc, hB'⟩ := back_move_inr_at H hB hI hK hm hpr
    subst hacc
    exact ⟨D', σ', x', hB', Or.inl ⟨rfl, rfl⟩⟩

private theorem shownAt_of_move
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸} {acc : Bool}
    (h : (bkSys M sem (Env.lazyOf M sem E G Rs F)).move v acc v') :
    ShownAt M sem E G Rs F v.1.2.2 := by
  obtain ⟨⟨D, σ, q⟩, gh⟩ := v
  obtain ⟨⟨D₁, σ₁, q₁⟩, gh₁⟩ := v'
  obtain ⟨hm, -⟩ := h
  rcases q with x | ⟨x, g⟩
  · rfl
  · cases hm with
    | mk _ hmv hmove _ _ =>
      rcases q₁ with x₁ | ⟨x₁, g₁⟩
      · obtain ⟨rfl, -, -, rfl, -⟩ := hmv
        cases hmove with
        | quiet h => exact h.symm
      · exact hmv.elim

theorem proof_shownAt_of_seq
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧ (bkSys M sem (Env.lazyOf M sem E G Rs F)).move (f j) true (f (j + 1))) :
    ∀ i, ShownAt M sem E G Rs F (f i).1.2.2 := by
  have key : ∀ n i, (bkSys M sem (Env.lazyOf M sem E G Rs F)).move (f (i + n)) true (f (i + n + 1)) →
      ShownAt M sem E G Rs F (f i).1.2.2 := by
    intro n
    induction n with
    | zero => exact fun i h => shownAt_of_move h
    | succ n ih =>
      intro i h
      rcases htr i with hs | ⟨acc, hm⟩
      · have hst : ∀ v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) ×
            BkGh 𝔸,
            (bkSys M sem (Env.lazyOf M sem E G Rs F)).step v v' → v'.1.2.2 = v.1.2.2 := by
          rintro ⟨⟨D, σ, q⟩, gh⟩ v' hs
          cases hs
          rfl
        have he : (f (i + 1)).1.2.2 = (f i).1.2.2 := hst _ _ hs
        rw [← he]
        exact ih (i + 1) (by rwa [Nat.add_right_comm, Nat.add_assoc])
      · exact shownAt_of_move hm
  intro i
  obtain ⟨j, hij, hj⟩ := hmk i
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact key n i hj

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
private theorem bk_tr_step_ok {L : SSA.Pool.Env 𝔸 W Fml Z}
    (v s' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) (gh : BkGh 𝔸) (h : (sys M sem L).tr v s') :
    ∃ gh', (bkSys M sem L).tr (v, gh) (s', gh') ∧
      ((sys M sem L).move v true s' → (bkSys M sem L).move (v, gh) true (s', gh')) := by
  by_cases hm : ∃ acc, (sys M sem L).move v acc s'
  · obtain ⟨acc, hm⟩ := hm
    exact ⟨gh, Or.inr ⟨acc, hm, rfl⟩, fun h' => ⟨h', rfl⟩⟩
  · rcases h with hs | hm'
    · obtain ⟨D, σ, q⟩ := v
      cases hs with
      | mk hf hst hd =>
        exact ⟨_, Or.inl (BkStep.mk (gh := gh) hf hst hd), fun h' => absurd ⟨true, h'⟩ hm⟩
    · exact absurd hm' hm

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
private theorem bk_seq {L : SSA.Pool.Env 𝔸 W Fml Z} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q}
    (h : (sys M sem L).Inf u) (gh : BkGh 𝔸) :
    ∃ f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) × BkGh 𝔸, f 0 = (u, gh) ∧
      (∀ i, (bkSys M sem L).tr (f i) (f (i + 1))) ∧
      (∀ i, ∃ j, i ≤ j ∧ (bkSys M sem L).move (f j) true (f (j + 1))) ∧
      ∀ i, (sys M sem L).Reach u (f i).1 := by
  obtain ⟨f, hf0, htr, hmk⟩ := h.exists_seq
  let hg : ℕ → BkGh 𝔸 := fun i => Nat.rec gh
    (fun i g => Classical.choose (bk_tr_step_ok (sem := sem) (f i) (f (i + 1)) g (htr i))) i
  have hgs : ∀ i, hg (i + 1) =
      Classical.choose (bk_tr_step_ok (sem := sem) (f i) (f (i + 1)) (hg i) (htr i)) := fun _ => rfl
  have hspec : ∀ i, (bkSys M sem L).tr (f i, hg i) (f (i + 1), hg (i + 1)) ∧
      ((sys M sem L).move (f i) true (f (i + 1)) →
        (bkSys M sem L).move (f i, hg i) true (f (i + 1), hg (i + 1))) := by
    intro i
    rw [hgs]
    exact Classical.choose_spec (bk_tr_step_ok (sem := sem) (f i) (f (i + 1)) (hg i) (htr i))
  refine ⟨fun i => (f i, hg i), by simp [hf0, hg], fun i => (hspec i).1, fun i => ?_, fun i => ?_⟩
  · obtain ⟨j, hij, hj⟩ := hmk i
    exact ⟨j, hij, (hspec j).2 hj⟩
  · show (sys M sem L).Reach u (f i)
    induction i with
    | zero => rw [hf0]; exact Sys.Reach.refl _
    | succ i ih => exact Relation.ReflTransGen.tail ih (htr i)

theorem proof_back_inf (H : BackHyp M sem E fz own G)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs fun _ => False).Q}
    (hInf : (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Inf u)
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Reach u v →
      v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs fun _ => False)).Reach u v →
      SafeActs M v.2.1)
    (hK : @Known 𝔸 _ _ S W _ Fml _ Z _ _ _ (Env.lazyOf M sem E G Rs fun _ => False)
      (Env.lazyOfMulAction M sem E G Rs fun _ => False) u.1 u.2.1 u.2.2)
    (hI : BackInvAt M sem E own G Rs (fun _ => False) (u, ⟨∅⟩)) :
    ∃ bs : List (𝔸 × 𝔸), PrAt bs (lzOf u.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E (fun _ => False) fz bs ⟨∅⟩ u.1 u.2.1
          ((Env.lazyOf M sem E G Rs fun _ => False).part u.2.2) (lzOf u.2.2) D' σ' x' →
        (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x') := by
  obtain ⟨f, hf0, htr, hmk, hreach⟩ := bk_seq hInf ⟨∅⟩
  have hout' : ∀ i, (f i).1.2.1.out = FMap.empty := fun i => hout _ (hreach i)
  have hsafe' : ∀ i, SafeActs M (f i).1.2.1 := fun i => hsafe _ (hreach i)
  have hK' : ∀ i, @Known 𝔸 _ _ S W _ Fml _ Z _ _ _ (Env.lazyOf M sem E G Rs fun _ => False)
      (Env.lazyOfMulAction M sem E G Rs fun _ => False) (f i).1.1 (f i).1.2.1
      (f i).1.2.2 :=
    fun i => Known.reach H.w1 (hreach i) hK
  have h0 : ∀ c ∈ (lzOf (f 0).1.2.2).bound,
      c.1 ∉ (lzOf (f 0).1.2.2).wait ∧ c.2 ∉ (lzOf (f 0).1.2.2).wait := by
    rw [hf0]
    exact _root_.SSA.V6807f849.SC.Pool.BackInv.bdWait hI
  obtain ⟨bs, hpr⟩ := prAt_of_seq htr hout' h0
  have hsh := proof_shownAt_of_seq htr hmk
  have hInv := backInv_of_seq (proof_backInvOk H) htr hout' hK' hsh hsafe' (by rw [hf0]; exact hI)
  refine ⟨bs, by have := hpr 0; rwa [hf0] at this, fun D' σ' x' hB => ?_⟩
  exact back_inf_of (proof_backStepOk H) (proof_backMoveOk H) htr hmk hout' hsafe' hpr hK' hsh hInv
    (by rw [hf0]; exact hB)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
private theorem bk_tr_live {L : SSA.Pool.Env 𝔸 W Fml Z}
    (v s' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) (gh : BkGh 𝔸) (h : (sys M sem L).tr v s') :
    ∃ gh', (bkSys M sem L).tr (v, gh) (s', gh') ∧
      ((sys M sem L).step v s' ∨ (sys M sem L).move v true s' →
        (bkSys M sem L).step (v, gh) (s', gh') ∨ (bkSys M sem L).move (v, gh) true (s', gh')) := by
  by_cases hm : (sys M sem L).move v true s'
  · exact ⟨gh, Or.inr ⟨true, hm, rfl⟩, fun _ => Or.inr ⟨hm, rfl⟩⟩
  · by_cases hs : (sys M sem L).step v s'
    · obtain ⟨D, σ, q⟩ := v
      cases hs with
      | mk hf hst hd =>
        exact ⟨_, Or.inl (BkStep.mk (gh := gh) hf hst hd),
          fun _ => Or.inl (BkStep.mk (gh := gh) hf hst hd)⟩
    · rcases h with h | ⟨acc, h⟩
      · exact absurd h hs
      · exact ⟨gh, Or.inr ⟨acc, h, rfl⟩,
          fun h' => h'.elim (fun h' => absurd h' hs) fun h' => absurd h' hm⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
private theorem bk_live_seq {L : SSA.Pool.Env 𝔸 W Fml Z} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q}
    (h : (V6807f849.Sys.live (sys M sem L)).Inf u) (gh : BkGh 𝔸) :
    ∃ f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q) × BkGh 𝔸, f 0 = (u, gh) ∧
      (∀ i, (bkSys M sem L).tr (f i) (f (i + 1))) ∧
      (∀ i, ∃ j, i ≤ j ∧ ((bkSys M sem L).step (f j) (f (j + 1)) ∨
        (bkSys M sem L).move (f j) true (f (j + 1)))) ∧
      ∀ i, (sys M sem L).Reach u (f i).1 := by
  obtain ⟨f, hf0, htr, hmk⟩ := V6807f849.Sys.live_inf_seq h
  let hg : ℕ → BkGh 𝔸 := fun i => Nat.rec gh
    (fun i g => Classical.choose (bk_tr_live (sem := sem) (f i) (f (i + 1)) g (htr i))) i
  have hgs : ∀ i, hg (i + 1) =
      Classical.choose (bk_tr_live (sem := sem) (f i) (f (i + 1)) (hg i) (htr i)) := fun _ => rfl
  have hspec : ∀ i, (bkSys M sem L).tr (f i, hg i) (f (i + 1), hg (i + 1)) ∧
      ((sys M sem L).step (f i) (f (i + 1)) ∨ (sys M sem L).move (f i) true (f (i + 1)) →
        (bkSys M sem L).step (f i, hg i) (f (i + 1), hg (i + 1)) ∨
          (bkSys M sem L).move (f i, hg i) true (f (i + 1), hg (i + 1))) := by
    intro i
    rw [hgs]
    exact Classical.choose_spec (bk_tr_live (sem := sem) (f i) (f (i + 1)) (hg i) (htr i))
  refine ⟨fun i => (f i, hg i), by simp [hf0, hg], fun i => (hspec i).1, fun i => ?_, fun i => ?_⟩
  · obtain ⟨j, hij, hj⟩ := hmk i
    exact ⟨j, hij, (hspec j).2 hj⟩
  · show (sys M sem L).Reach u (f i)
    induction i with
    | zero => rw [hf0]; exact Sys.Reach.refl _
    | succ i ih => exact Relation.ReflTransGen.tail ih (htr i)

theorem proof_back_live (H : BackHyp M sem E fz own G) {u : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hF : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → F (lzOf v.2.2).env.env)
    (hL : (V6807f849.Sys.live (sys M sem (Env.lazyOf M sem E G Rs F))).Inf u)
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → SafeActs M v.2.1)
    (hsh : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → ShownAt M sem E G Rs F v.2.2)
    (hK : Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2)
    (hI : BackInvAt M sem E own G Rs F (u, ⟨∅⟩)) :
    ∃ bs : List (𝔸 × 𝔸), PrAt bs (lzOf u.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E F fz bs ⟨∅⟩ u.1 u.2.1 ((Env.lazyOf M sem E G Rs F).part u.2.2) (lzOf u.2.2)
          D' σ' x' →
        (V6807f849.Sys.live (sys M sem (SSA.SC.Pool.Env.liberal M sem E F))).Inf (D', σ', x') := by
  obtain ⟨f, hf0, htr, hlv, hreach⟩ := bk_live_seq hL ⟨∅⟩
  have hout' : ∀ i, (f i).1.2.1.out = FMap.empty := fun i => hout _ (hreach i)
  have hsafe' : ∀ i, SafeActs M (f i).1.2.1 := fun i => hsafe _ (hreach i)
  have hsh' : ∀ i, ShownAt M sem E G Rs F (f i).1.2.2 := fun i => hsh _ (hreach i)
  have hF' : ∀ i, F (lzOf (f i).1.2.2).env.env := fun i => hF _ (hreach i)
  have hK' : ∀ i, Known (Env.lazyOf M sem E G Rs F) (f i).1.1 (f i).1.2.1 (f i).1.2.2 :=
    fun i => Known.reach H.w1 (hreach i) hK
  have h0 : ∀ c ∈ (lzOf (f 0).1.2.2).bound,
      c.1 ∉ (lzOf (f 0).1.2.2).wait ∧ c.2 ∉ (lzOf (f 0).1.2.2).wait := by
    rw [hf0]
    exact _root_.SSA.V6807f849.SC.Pool.BackInv.bdWait hI
  obtain ⟨bs, hpr⟩ := prAt_of_seq htr hout' h0
  have hInv := backInv_of_seq (proof_backInvOk H) htr hout' hK' hsh' hsafe' (by rw [hf0]; exact hI)
  refine ⟨bs, by have := hpr 0; rwa [hf0] at this, fun D' σ' x' hB => ?_⟩
  exact back_live_of (proof_backStepOk H) (proof_backMoveOk H) htr hlv hF' hout' hsafe' hpr hK' hsh' hInv
    (by rw [hf0]; exact hB)

end

end SSA.V710257e1.SC.Pool
