module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBack.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyPre.lean
   Revision 2e3b0cdc4620ec7283cf76181cbfd911a16b7d46. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2e3b0cdc.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok)
open _root_.SSA.SC.Pool (markHeld markHeld_empty stripTok_empty)
open _root_.SSA.V292a0645.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

private theorem lazy_part_start {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸} :
    (Env.lazyOf M sem E G Rs).part (Sum.inl (LzSt.start S Y g o sn)) = g := by
  show markHeld (_ \ ∅) (stripTok ∅ g) = g
  rw [stripTok_empty, Finset.sdiff_empty]
  exact markHeld_empty _

private theorem LzBd.wait_ne {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x y : LzSt 𝔸 S W Fml Y Q}
    {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) (hx : x.wait = ∅) : False := by
  induction h with
  | one hw => rw [hx] at hw; exact Finset.notMem_empty _ hw
  | more _ _ _ _ ih => exact ih

private theorem _root_.SSA.Pool.BStep.not_empty {X : Type u} {s : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    {σ₂' : Cfg 𝔸 S W Fml X}
    (h : BStep M sem (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml X) s B N l
      σ₂') : False := by
  cases h <;> simp_all

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem _root_.SSA.Pool.Step.not_empty {X : Type u} {s : 𝔸} {B N : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {g : Part 𝔸 W Fml} {σ₂' : Cfg 𝔸 S W Fml X}
    (h : Step M sem ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
      Cfg 𝔸 S W Fml X).withTbl T) g s B N σ₂') : False := by
  cases h <;> simp_all [Cfg.withTbl]

private theorem LzThr.start_cont {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q]
    {g : Part 𝔸 W Fml} {o : E₁.Q} {sn B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {x₁ : LzSt 𝔸 S W Fml Y E₁.Q}
    (h : LzThr M sem E₁ G Rs (LzSt.start S Y g o sn) B N l x₁) :
    ∃ (s : 𝔸) (z : Z) (r : Part 𝔸 W Fml) (tk : Option Fml), l = .cont s z r tk ∧ N = B := by
  generalize hx : LzSt.start S Y g o sn = x₀ at h
  cases h with
  | out _ hb =>
    simp only [LzSt.start, _root_.SSA.V2a3fbcd1.SC.Pool.LzSt.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    exact (BStep.not_empty hb).elim
  | own _ hs =>
    simp only [LzSt.start, _root_.SSA.V2a3fbcd1.SC.Pool.LzSt.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    exact (Step.not_empty hs).elim
  | resume => exact ⟨_, _, _, _, rfl, rfl⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem LzPub.not_start {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q]
    {g : Part 𝔸 W Fml} {o : E₁.Q} {sn : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z}
    {x₁ : LzSt 𝔸 S W Fml Y E₁.Q} (h : LzPub sem E₁ (LzSt.start S Y g o sn) l x₁) : False := by
  generalize hx : LzSt.start S Y g o sn = x₀ at h
  cases h with
  | rel hℓ =>
    simp only [LzSt.start, _root_.SSA.V2a3fbcd1.SC.Pool.LzSt.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    simp [Tbl.nil] at hℓ
  | stop ha =>
    simp only [LzSt.start, _root_.SSA.V2a3fbcd1.SC.Pool.LzSt.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    simp [Tbl.nil] at ha

theorem proof_lazy_pre_step (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs)).step (D, σ, Sum.inl (LzSt.start S Y g o sn)) v) :
    v.2.2 = Sum.inl (LzSt.start S Y g o sn) ∧
      (sys M sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).resume M sem d fun _ => False)).step
        (D, σ, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o))
        (v.1, v.2.1, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o)) := by
  cases h with
  | mk hF hs hd =>
    rw [lazy_part_start] at hF hs
    exact ⟨rfl, EStep.mk hF hs hd⟩

theorem proof_lazy_pre_move (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    {acc : Bool} {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q}
    (h : (sys M sem (Env.lazyOf M sem E G Rs)).move (D, σ, Sum.inl (LzSt.start S Y g o sn)) acc v) :
    (∃ (g' : Part 𝔸 W Fml) (o' : LibSt 𝔸 S W Fml Y E.Q) (sn' : Finset 𝔸),
        v.2.2 = Sum.inl (LzSt.start S Y g' o' sn') ∧ sn ⊆ sn' ∧
        (sys M sem ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).resume M sem d fun _ => False)).move
          (D, σ, ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g, o)) acc
          (v.1, v.2.1,
            ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y), g', o'))) ∨
      ∃ (x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) (B : Finset 𝔸) (s : 𝔸) (z : Z)
        (r : Part 𝔸 W Fml) (tk : Option Fml),
        acc = false ∧ v.2.2 = Sum.inl x₁ ∧
        LzThr M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) G Rs (LzSt.start S Y g o sn) B B
          (.cont s z r tk) x₁ := by
  cases h with
  | mk hF hm hmv hfit hd =>
    rename_i q' B N l z
    rcases q' with x' | ⟨x', g'⟩
    · obtain ⟨hm, -, -, -, -⟩ := hm
      rcases hm with ⟨hthr, hacc, -⟩ | ⟨hpub, -⟩ |
        ⟨l₀, hrel, hbs, hpool, hwait, hpriv, hbd, hseen, hpark⟩
      · obtain ⟨s, z, r, tk, rfl, rfl⟩ := LzThr.start_cont hthr
        refine Or.inr ⟨x', _, s, z, r, tk, ?_, rfl, hthr⟩
        cases acc
        · rfl
        · exact (hacc rfl).elim
      · exact (LzPub.not_start hpub).elim
      · obtain ⟨xp, xg, xq, xV, xP, xbd, xsn, xk⟩ := x'
        simp only [LzSt.start] at hpool hwait hpriv hbd hseen hpark
        subst hpool hwait hpriv hbd hseen hpark
        refine Or.inl ⟨xg, xq, sn ∪ B ∪ l.names, rfl, ?_, ?_⟩
        · intro a ha
          simp [ha]
        · rw [lazy_part_start] at hF hmv
          erw [lazy_part_start] at hmv hfit
          exact EMove.mk hF (Or.inr ⟨l₀, hrel, hbs⟩) hmv hfit hd
    · obtain ⟨y₀, hb, -⟩ := hm
      exact (LzBd.wait_ne hb rfl).elim

theorem LzThr.proof_cont_start {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {g : Part 𝔸 W Fml}
    {o : E₁.Q} {sn B N : Finset 𝔸} {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml} {tk : Option Fml}
    {x₁ : LzSt 𝔸 S W Fml Y E₁.Q}
    (h : LzThr M sem E₁ G Rs (LzSt.start S Y g o sn) B N (.cont s z r tk) x₁) :
    N = B ∧ ∃ u : Tree (thrSigF 𝔸 Fml S).R Y, Rs z r u ∧
      x₁.pool = ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
        Cfg 𝔸 S W Fml Y).setThr s u r).putTok s tk ∧
      x₁.env = o ∧ x₁.wait = B ∧ x₁.priv = ∅ ∧ x₁.bound = [] ∧ x₁.park = emp ∧
      x₁.seen = sn ∪ B ∪ (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml Z).names ∧
      BigJoin (x₁.pool.part (E₁.part o)) x₁.pool.slots x₁.prod ∧
      ∀ s₁ : Finset 𝔸, G ⊆ s₁ →
        Supports (↑s₁ : Set 𝔸) (LzSt.start S Y g o sn : LzSt 𝔸 S W Fml Y E₁.Q) →
        Supports (↑(s₁ ∪ B ∪ (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml Z).given) : Set 𝔸) u := by
  generalize hx : LzSt.start S Y g o sn = x₀ at h
  generalize hl : (MvLbl.cont s z r tk : MvLbl 𝔸 W Fml Z) = l at h
  cases h with
  | out hrel =>
    subst hl
    exact (LRel.not_cont hrel).elim
  | own => cases hl
  | resume _ _ hRs hsupp hbig =>
    simp only [LzSt.start, _root_.SSA.V2a3fbcd1.SC.Pool.LzSt.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hx
    cases hl
    refine ⟨rfl, _, hRs, rfl, rfl, Finset.empty_union _, rfl, rfl, rfl, rfl, hbig, ?_⟩
    exact hsupp

end

end SSA.V2e3b0cdc.SC.Pool
