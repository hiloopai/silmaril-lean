module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackOk.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyBackInvThr.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyBackInvEnv.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyBackPub.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackOk.lean
   Revision 30ccd958f37d44b101d9d423e986ba6e81917c83. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V30ccd958.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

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
    g.2 = (LzSt.shown y).2 → g₁.2 = (LzSt.shown x₁).2 → N ⊆ x₁.seen → HeapOk bs g₁ x₁ →
    BackInv sem own G gh (D ∪ N ∪ supp z.1) σ₁ x₁
      ((SSA.SC.Pool.Env.liberal M sem E F).part x₁.env) (E.part x₁.env.env) →
    ∃ (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E F fz bs gh (D ∪ N ∪ supp z.1) σ₁ (LzSt.shown x₁) x₁ D'' σ'' x'' ∧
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
    (hg : (g = (LzSt.shown y) ∧ g₁ = (LzSt.shown x₁)) ∨ l.given.Nonempty) (hzD : supp z.1 ⊆ D) :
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
    · intro _ _ _ _ _ _ hmove _ hout
      exact (move_cont_false hmove hout).elim

private theorem back_rest (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml}
    {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {acc : Bool}
    (hmv : (Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free)
      Rs fun x => F x.env).move y B N l acc x₁)
    (hg : (g = (LzSt.shown y) ∧ g₁ = (LzSt.shown x₁)) ∨ l.given.Nonempty) (hzD : supp z.1 ⊆ D) :
    BackRestOk M sem E fz own G F bs gh D σ g z y B N l acc σ₁ g₁ x₁ ∧
      BackInvRestAt M sem E own G F gh D σ g z y B N l σ₁ g₁ x₁ := by
  obtain ⟨hm, -, -, -, hstpR⟩ := hmv
  have hgE : l.given = ∅ → g = (LzSt.shown y) ∧ g₁ = (LzSt.shown x₁) := fun he =>
    hg.resolve_right (by rw [he]; exact Finset.not_nonempty_empty)
  rcases hm with ⟨hT, hF, hhid⟩ | ⟨hP, rfl, rfl, rfl, hhid⟩ | ⟨l₀, hl, hE, hkeep⟩
  · obtain ⟨h1, h2⟩ := back_rest_thr H hT hF hhid hg hzD
    exact ⟨BackRestAt.ok h1, h2⟩
  · rcases hg with ⟨rfl, rfl⟩ | hne
    · exact ⟨BackStayAt.ok (back_pub_at H hP hhid) rfl, backInv_pub H hP hhid⟩
    · rw [LzPub.given_eq hP] at hne
      exact absurd hne Finset.not_nonempty_empty
  · obtain ⟨hm', hnew, hok, hprod⟩ := bsEnv_keep hE hkeep.1
    rcases hm' with ⟨hlb, hF⟩ | ⟨hE', hfp⟩
    · exact ⟨BackRestAt.ok fun D' σ' x' hB hI => back_env_thr (hacc := hF) H hl hlb hnew hok hprod
          hkeep hzD hgE hstpR hI.libOld D' σ' x' hB hI,
        backInv_env_thr H hl hlb hnew hok hprod hkeep⟩
    · exact ⟨BackRestAt.ok (back_env_E H hl hE' hfp hnew hok hprod hkeep hzD hgE hstpR),
        backInv_env_E H hl hE' hfp hnew hok hprod hkeep⟩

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
            hK.pool hDx hfit hmv.2.1 hmv.2.2.1 hmove hd hout hout' rfl rfl
        · obtain ⟨y₀, hbd, hmv₀, -⟩ := hmv
          have hgiven : l.given ⊆ D := hmove.given_subset hK.pool
          have hI₀ := BackInv.bind H.ownEq hI hbd hgiven
          have hDy₀ : Supports (↑D : Set 𝔸) y₀ := by
            have := (LzBd.made hbd).2 D hDx
            rwa [Finset.union_eq_left.2 hgiven] at this
          exact (back_rest (bs := []) (g := (LzSt.shown x)) H hmv₀ (Or.inr (LzBd.given_nonempty hbd))
            (Known.supp_whole hK hfit)).2 hI₀
            hK.pool hDy₀ hfit hmv₀.2.1 hmv₀.2.2.1 hmove hd hout hout'
            (LzBd.shown_tok (BackInv.shWait hI) hbd).symm hsh'
    · exact backInv_inr H hI hK hm

end

end SSA.V30ccd958.SC.Pool
