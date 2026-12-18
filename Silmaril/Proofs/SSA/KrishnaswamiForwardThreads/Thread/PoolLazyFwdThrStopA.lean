module

public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrStopA.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrStopA.lean
   Revision 13afee2b9ea47c395b04dd782f6372515c7e0a50. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V13afee2b.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo FwdMoveThrOk
open _root_.SSA.SC.Pool (LibSt markHeld stripTok)
open _root_.SSA.V96c4f21a.SC.Pool (FwdAt FwdMoveTo ftf_fwdAt_own)
open _root_.SSA.Vf0941925.SC.Pool (ftf_backTbl_update_at ftf_shown_eq)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
theorem proof_fts_tkn_erase (g : Part 𝔸 W Fml) (t : 𝔸) :
    tkn ((g.1, g.2.1, g.2.2.1, g.2.2.2.erase t) : Part 𝔸 W Fml) ⊆ tkn g := by
  intro b hb
  simp only [tkn, Finset.mem_union, FMap.dom_erase, Finset.mem_erase] at hb ⊢
  rcases hb with (h | h) | ⟨-, h⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

end

theorem proof_fts_real {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Zr : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}
    {ρ ρ' : Cfg 𝔸 S W Fml Y} {ga ga' gL : Part 𝔸 W Fml} {σr σr' : Cfg 𝔸 S W Fml Zr}
    {s : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Fml} {B N : Finset 𝔸} {s₁ : 𝔸}
    (hprodR : BigJoin (ρ.part gL) ρ.slots ga)
    (hbs : BStep M sem ρ s₁ B N (.node (.stop s p)) ρ')
    (hbj : BigJoin (ρ'.part gL) ρ'.slots ga')
    (hMv : Move sem σr ga (.node (.stop s p)) σr' ga')
    (ht : ρ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : ρ.tok.val s = some Q) :
    (σr.th.val s = some (Q, .running) ∧ σr' = σr.withTbl (σr.toTbl.thIns s (Q, .stopped p)) ∧
      ρ' = (ρ.dropThr s).dropTok s) ∨
    (σr.th.val s = none ∧ σr' = σr ∧
      ∃ r'', Join p ρ.rest r'' ∧ ρ' = ((ρ.dropThr s).setRest r'').dropTok s) := by
  have hga : ga.2.2.2.val s = some ⟨Q⟩ := Cfg.tok_whole hprodR htok
  cases hMv with
  | node hE _ =>
    cases hE with
    | node hpl _ => exact hpl.elim
    | stop _ Q' _ hj hth hT =>
      cases hT with
      | stop _ Q₂ _ hth₂ _ hjp =>
        rw [hth] at hth₂
        cases hth₂
        have hQ : Q' = Q := by
          have h1 : ga.2.2.2.val s = some ⟨Q'⟩ := runTok_sub ⟨_, hj⟩
          rw [hga] at h1
          exact (congrArg Excl.val (Option.some.inj h1)).symm
        subst hQ
        refine Or.inl ⟨hth, rfl, ?_⟩
        cases hbs with
        | node _ hn _ => cases hn
        | stop _ _ _ => rfl
        | stopRest _ _ _ hr =>
          obtain ⟨r₂, hr₂, hbj₂⟩ := Cfg.prod_stopRest hprodR ht htok
          have er := join_func hr₂ hr
          subst er
          have e1 := hbj.func hbj₂
          have e2 := join_runTok_eq (join_comm hj)
          subst e1 e2
          have hp : p = emp := join_cancel hjp (join_comm (join_emp _))
          subst hp
          obtain rfl : r₂ = ρ.rest := join_func hr₂ (join_comm (join_emp _))
          rfl
    | gone _ Q' _ hj hth _ =>
      refine Or.inr ⟨hth, rfl, ?_⟩
      cases hbs with
      | node _ hn _ => cases hn
      | stopRest _ _ _ hr => exact ⟨_, hr, rfl⟩
      | stop _ _ _ =>
        obtain ⟨E₀, hpE, hEr, hbj₂⟩ := Cfg.prod_stop_out hprodR ht htok
        have e1 := hbj.func hbj₂
        subst e1
        have hQ : Q' = Q := by
          have h1 : ga.2.2.2.val s = some ⟨Q'⟩ := runTok_sub ⟨_, hj⟩
          rw [hga] at h1
          exact (congrArg Excl.val (Option.some.inj h1)).symm
        subst hQ
        obtain rfl : E₀ = ga := join_func hEr hj
        have hp : p = emp := join_cancel hpE (join_comm (join_emp _))
        subst hp
        exact ⟨ρ.rest, join_comm (join_emp _), rfl⟩

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

theorem proof_fts_ctx {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr}
    {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    {s : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Fml}
    (ht : ρ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : ρ.tok.val s = some Q) :
    ρ.pool ≠ FMap.empty ∧ σr.out = FMap.empty ∧
    BackInv (Q := E.Q) sem own G gh Dl σl (LzSt.noFree x) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)
      (E.part x.env.env) ∧
    bdPerm pre (θ s) = θ s ∧ ((bdPerm pre)⁻¹ * θ) s = θ s ∧
    x.pool.pool = ((bdPerm pre)⁻¹ * θ) • ρ.pool ∧ x.pool.tok = ((bdPerm pre)⁻¹ * θ) • ρ.tok ∧
    x.pool.pool.val (θ s) = some (Tree.node ⟨.inr .stop, PUnit.unit⟩
      (fun r => ((bdPerm pre)⁻¹ * θ) • κ (((bdPerm pre)⁻¹ * θ)⁻¹ • r)),
      ((bdPerm pre)⁻¹ * θ) • p) ∧
    x.pool.tok.val (θ s) = some (((bdPerm pre)⁻¹ * θ) • Q) := by
  set bd := bdPerm pre with hbd
  set μ : FinPerm 𝔸 := bd⁻¹ * θ with hμ
  have hbdμ : bd * μ = θ := by rw [hμ, mul_inv_cancel_left]
  have hpool : ρ.pool ≠ FMap.empty := fun h => by
    have hm := FMap.mem_dom_of_eq_some ht
    rw [h] at hm
    simp [FMap.empty] at hm
  obtain ⟨hσo, hI⟩ := hat.ftb_inv hpool
  have hpl : bd • x.pool.pool = θ • ρ.pool := hat.rest.pool.symm
  have htl : bd • x.pool.tok = θ • ρ.tok := hat.rest.tok.symm
  have hxpool : x.pool.pool = μ • ρ.pool := by
    rw [hμ, mul_smul, ← hpl, inv_smul_smul]
  have hxtok : x.pool.tok = μ • ρ.tok := by
    rw [hμ, mul_smul, ← htl, inv_smul_smul]
  have htx : x.pool.pool.val (μ s) = some (Tree.node ⟨.inr .stop, PUnit.unit⟩
      (fun r => μ • κ (μ⁻¹ • r)), μ • p) := by
    rw [hxpool]; exact Cfg.pool_smul_node μ ht
  have hmem : μ s ∈ x.pool.pool.dom := FMap.mem_dom_of_eq_some htx
  have hseen : μ s ∈ x.seen :=
    Cfg.ids_subset hI.seenPool (Finset.mem_union_left _ hmem)
  have hwait : μ s ∉ x.wait := fun h =>
    Finset.disjoint_left.1 hI.restThr hmem (Finset.mem_union_right _ h)
  have hfix : bd (μ s) = μ s := hat.proph.fix hseen hwait
  have hμs : μ s = θ s := by
    have e : bd (μ s) = θ s := by rw [← FinPerm.mul_apply, hbdμ]
    rw [← e, hfix]
  have htk : x.pool.tok.val (μ s) = some (μ • Q) := by
    rw [hxtok]; exact FMap.smul_val_of_some μ htok
  rw [hμs] at htx htk hfix
  exact ⟨hpool, hσo, hI, hfix, hμs, hxpool, hxtok, htx, htk⟩

end

theorem proof_fts_shown_erase {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    {Q₀ : Type u} {x y : LzSt 𝔸 S W Fml Y Q₀} {t : 𝔸}
    (hlk : y.pool.lk = x.pool.lk) (hpr : y.priv = x.priv)
    (hprod : y.prod = (x.prod.1, x.prod.2.1, x.prod.2.2.1, x.prod.2.2.2.erase t))
    (ht : t ∉ x.priv) :
    (LzSt.shown y) = ((LzSt.shown x).1, (LzSt.shown x).2.1, (LzSt.shown x).2.2.1, (LzSt.shown x).2.2.2.erase t) := by
  simp only [LzSt.shown, markHeld, stripTok, hlk, hpr, hprod]
  congr 1
  congr 1
  congr 1
  refine FMap.ext_val (funext fun a => ?_)
  show (if a ∈ x.priv then none else (x.prod.2.2.2.erase t).val a) =
    (FMap.erase (x.prod.2.2.2.without x.priv) t).val a
  rw [FMap.val_erase, FMap.val_erase]
  show _ = if a = t then none else (if a ∈ x.priv then none else x.prod.2.2.2.val a)
  by_cases ha : a = t
  · subst ha; simp [ht]
  · simp [ha]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

theorem proof_fts_tbl_out {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr}
    {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hI : BackInv (Q := E.Q) sem own G gh Dl σl (LzSt.noFree x) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)
      (E.part x.env.env))
    {s : 𝔸} (hfix : bdPerm pre (θ s) = θ s) (hmem : θ s ∈ x.pool.pool.dom)
    (hpriv : θ s ∉ x.priv) :
    x.pool.th.val (θ s) = none ∧ (σr.th.val s).map (fun e => θ • e) = σl.th.val (θ s) := by
  have hxth : x.pool.th.val (θ s) = none := by
    cases hx : x.pool.th.val (θ s) with
    | none => rfl
    | some e =>
      exact absurd hmem (hI.cpTh (θ s) (FMap.mem_dom_of_eq_some hx) hpriv).2.1
  refine ⟨hxth, ?_⟩
  have hTth := hat.tbl.th (θ s)
  have hLt : ((θ • ρ).withTbl (θ • σr).toTbl).th.val (θ s) = (σr.th.val s).map fun e => θ • e :=
    FMap.smul_val_apply θ σr.th s
  rw [hLt] at hTth
  rw [hTth]
  have hn : θ s ∉ (bdPerm pre • x.pool).th.dom := fun h => by
    have h' : bdPerm pre (θ s) ∈ (bdPerm pre • x.pool.th).dom := by rw [hfix]; exact h
    rw [FMap.mem_smul_dom] at h'
    exact (FMap.not_mem_dom_iff.2 hxth) h'
  have hk : ¬ (θ s ∈ (∅ : Finset 𝔸) ∨ θ s ∈ x.park.2.1.dom) := by
    rintro (h | h)
    · exact Finset.notMem_empty _ h
    · exact (hI.deadThr (θ s) h).2 hmem
  rw [ite_eq_right hn, ite_eq_right hk]

theorem proof_fts_priv {fz : Z → Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
    (H : FwdHyp M sem E fz own G Rs F τz d Jr)
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr}
    {ρ ρ' : Cfg 𝔸 S W Fml Y} {ga ga' : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    {z : Part 𝔸 W Fml} {acc : Bool} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    {s : 𝔸} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Fml}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hfit : FitsAt sem σr ga z)
    (hb : BsThr M sem (SSA.SC.Pool.Env.liberal M sem E F) (ρ, ga, o) ∅ ∅ (.node (.stop s p)) (ρ', ga', o))
    (hacc : acc = true → F o.env)
    (hMv : Move sem σr ga (.node (.stop s p)) σr' ga') (hF : Fits sem σr' ga')
    (ho : ρ'.out = FMap.empty) (hkp : ρ'.pool ≠ FMap.empty) (ho' : σr'.out = FMap.empty)
    (ht : ρ.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (htok : ρ.tok.val s = some Q) (hpQ : p ∈ sem Q)
    (hpriv : θ s ∈ x.priv) :
    FwdMoveTo M sem E own G Rs F τz d θ D acc (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', ga', o))
      (Dl, σl, Sum.inl x) := by
  have hb0 := hb
  cases hb0 with
  | mk hbs hbj =>
  have hW := H.back.w1
  have hsem := H.back.semEq
  obtain ⟨hpool, -, hI, hfix, hμs, -, -, htx, htokx⟩ := proof_fts_ctx hat ht htok
  set bd := bdPerm pre with hbd
  set μ : FinPerm 𝔸 := bd⁻¹ * θ with hμ
  have hbdμ : bd * μ = θ := by rw [hμ, mul_inv_cancel_left]
  set t := θ s with htdef
  obtain ⟨zl, hFl⟩ := hat.fitL
  have hprodx : BigJoin (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env)) x.pool.slots x.prod :=
    hI.prodOk
  have hrm : (Env.goOn M sem E F d).move (ρ, ga, o) ∅ ∅ (.node (.stop s p)) acc (ρ', ga', o) :=
    Or.inl ⟨RsThr.thr (LRel.node _) hb, hacc⟩
  have hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ' : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p' : Part 𝔸 W Fml),
      x.pool.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ', p') := fun k v κ' p' h => by
    rw [htx] at h
    have := congrArg ActSig.Act.kind (Tree.node_act_inj (Prod.mk.inj (Option.some.inj h)).1)
    cases this
  have hsup : ∀ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x.pool →
      Supports (↑s₀ : Set 𝔸) x.pool.toTbl ∧ supp (emp : Part 𝔸 W Fml) ⊆ s₀ :=
    fun s₀ h => ⟨Cfg.supports_tbl h, by rw [supp_emp]; exact Finset.empty_subset _⟩
  have hacc' : acc = true → F x.env.env := fun h => by
    rw [hat.env]
    exact H.fEq θ hat.fixG o.env (hacc h)
  have hdl : Disjoint (∅ : Finset 𝔸) (Dl ∪ supp (𝔸 := 𝔸) zl.1) := Finset.disjoint_empty_left _
  have hμp : bd • μ • p = θ • p := by rw [smul_smul, hbdμ]
  have hμQ : bd • μ • Q = θ • Q := by rw [smul_smul, hbdμ]
  -- the names of the real state after
  obtain ⟨s₀, hs₀D, hs₀σ, hs₀q, hs₀θ⟩ := hat.names
  have hs₀ρ : Supports (↑s₀ : Set 𝔸) ρ := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.1) (hs₀q π hπ)
  have hs₀o : Supports (↑s₀ : Set 𝔸) o := fun π hπ =>
    congrArg (fun q : (Env.goOn M sem E F d).Q => q.2.2) (hs₀q π hπ)
  obtain ⟨hρ's, hl₀s⟩ := BStep.supports hW H.back.pers H.back.noInv hbs hs₀ρ
  have hgiv : (MvLbl.node (Lbl.stop s p) : MvLbl 𝔸 W Fml Y).given = ∅ := rfl
  rw [hgiv, Finset.union_empty, Finset.union_empty] at hρ's hl₀s
  have hln : (MvLbl.node (Lbl.stop s p) : MvLbl 𝔸 W Fml Y).names ⊆ s₀ := MvLbl.supports_iff.1 hl₀s
  have hσ's : Supports (↑s₀ : Set 𝔸) σr' := hMv.supports hs₀σ hln
  have hgas : Supports (↑s₀ : Set 𝔸) ga' :=
    Cfg.supports_prod hρ's (lib_part_supports hs₀o) hbj
  have hq's : Supports (↑s₀ : Set 𝔸) ((ρ', ga', o) : (Env.goOn M sem E F d).Q) := fun π hπ =>
    Prod.ext (hρ's π hπ) (Prod.ext (hgas π hπ) (hs₀o π hπ))
  have hs'D : s₀ ⊆ D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1 :=
    hs₀D.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hs'θ : ∀ b ∈ s₀, θ b ∈ Dl ∪ ∅ ∪ supp (𝔸 := 𝔸) zl.1 := fun b hb =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hs₀θ b hb))
  have hpl : θ • ρ.pool = bd • x.pool.pool := hat.rest.pool
  have htl : θ • ρ.tok = bd • x.pool.tok := hat.rest.tok
  -- the real table at the id, from the relation
  have hTth := hat.tbl.th t
  have hLt : ((θ • ρ).withTbl (θ • σr).toTbl).th.val t = (σr.th.val s).map fun e => θ • e :=
    FMap.smul_val_apply θ σr.th s
  rw [hLt] at hTth
  have hσlt : σl.th.val t = none :=
    FMap.val_eq_none fun h => Finset.disjoint_left.1 hI.privApart hpriv (Finset.mem_union_right _ h)
  rcases proof_fts_real hat.prodR hbs hbj hMv ht htok with ⟨hσth, rfl, rfl⟩ | ⟨hσth, rfl, r'', hr'', rfl⟩
  · -- the thread has an entry in the real table: it has one in the own table, running
    rw [hσth] at hTth
    have hxth : x.pool.th.val t = some (μ • Q, .running) := by
      cases hx : x.pool.th.val t with
      | none =>
        exfalso
        have hn : t ∉ (bd • x.pool).th.dom := fun h => by
          have h' : bd t ∈ (bd • x.pool.th).dom := by rw [hfix]; exact h
          rw [FMap.mem_smul_dom] at h'
          exact (FMap.not_mem_dom_iff.2 hx) h'
        rw [ite_eq_right hn] at hTth
        by_cases hh : t ∈ (∅ : Finset 𝔸) ∨ t ∈ x.park.2.1.dom
        · rw [ite_eq_left hh] at hTth
          exact absurd hTth (by simp)
        · rw [ite_eq_right hh, hσlt] at hTth
          exact absurd hTth (by simp)
      | some e =>
        have hv : (bd • x.pool).th.val t = some (bd • e) := by
          show (bd • x.pool.th).val t = _
          rw [← hfix]; exact FMap.smul_val_of_some bd hx
        have hd : t ∈ (bd • x.pool).th.dom := by rw [FMap.hdom, hv]; simp
        rw [ite_eq_left hd, ite_eq_left (Or.inl hpriv), hv] at hTth
        have e1 : bd • e = θ • (Q, ThrE.running) := (Option.some.inj hTth).symm.trans rfl
        have e2 : e = μ • (Q, ThrE.running) := by
          rw [hμ, mul_smul, ← e1, inv_smul_smul]
        rw [e2]; rfl
    -- the lazy step: the thread stops in the own table
    have hstl : Step M sem (x.pool.withTbl x.pool.toTbl) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) t ∅ ∅
        (((x.pool.withTbl (x.pool.toTbl.thIns t (μ • Q, .stopped (μ • p)))).dropThr t).dropTok t) :=
      Step.stop htx htokx hxth (hsem μ Q p hpQ)
    set σ₂' : Cfg 𝔸 S W Fml Y :=
      ((x.pool.withTbl (x.pool.toTbl.thIns t (μ • Q, .stopped (μ • p)))).dropThr t).dropTok t
      with hσ₂'
    set g₁' : Part 𝔸 W Fml := (x.prod.1, x.prod.2.1, x.prod.2.2.1, x.prod.2.2.2.erase t) with hg₁'
    have hprod : BigJoin ((σ₂'.setRest σ₂'.rest).part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env))
        (σ₂'.setRest σ₂'.rest).slots g₁' := Cfg.prod_stop_own hprodx htx hxth htokx
    set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
      ⟨σ₂'.setRest σ₂'.rest, g₁', x.env, x.wait, x.priv, x.bound, x.seen, x.park⟩ with hx'
    have hx'e : x' = ⟨σ₂'.setRest σ₂'.rest, g₁', x.env, x.wait, x.priv ∪ ∅, x.bound, x.seen ∪ ∅,
        x.park⟩ := by rw [hx', Finset.union_empty, Finset.union_empty]
    have hsh : (LzSt.shown x') = (LzSt.shown x) :=
      ftf_shown_eq (B := ∅) rfl (Finset.union_empty _).symm (Finset.disjoint_empty_left _)
        (stripTok_erase_run hpriv x.prod)
    -- the clauses after
    have hround : RoundPool τz (θ • σr.withTbl (σr.toTbl.thIns s (Q, .stopped p))) σl :=
      ⟨hat.round.pool, hat.round.out, hat.round.tok, hat.round.rest⟩
    have hproph : Proph pre x' :=
      ⟨hat.proph.wait, hat.proph.seen, hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
    have hrest : BackPool bd σl x' (θ • (ρ.dropThr s).dropTok s) := by
      refine ⟨?_, ?_, hat.rest.out, ?_⟩
      · show θ • ρ.pool.erase s = bd • x.pool.pool.erase t
        rw [FMap.smul_erase, FMap.smul_erase, hfix, hpl]
      · show θ • ρ.tok.erase s = bd • x.pool.tok.erase t
        rw [FMap.smul_erase, FMap.smul_erase, hfix, htl]
      · obtain ⟨r₀, ph, hr₀, hph, hrr⟩ := hat.rest.rest
        refine ⟨r₀, ph, hr₀, ?_, hrr⟩
        show BigJoin (fun b => (((x.pool.th.insert t (μ • Q, .stopped (μ • p))).val b).map
            fun e => e.2.part).getD emp)
          ((x.pool.th.insert t (μ • Q, .stopped (μ • p))).dom.filter
            fun b => b ∉ x.priv ∧ b ∉ σl.th.dom) ph
        have htd : t ∈ x.pool.th.dom := FMap.mem_dom_of_eq_some hxth
        rw [FMap.dom_insert, Finset.insert_eq_of_mem htd]
        refine hph.congr fun b hb => ?_
        have hbt : b ≠ t := fun e => (Finset.mem_filter.1 hb).2.1 (e ▸ hpriv)
        rw [FMap.val_insert_of_ne _ hbt]
    have htbl : BackTbl bd ∅ σl x'
        ((θ • (ρ.dropThr s).dropTok s).withTbl
          (θ • σr.withTbl (σr.toTbl.thIns s (Q, .stopped p))).toTbl) := by
      refine ftf_backTbl_update_at hat.tbl hfix (fun n _ => rfl)
        (fun n hn => FMap.val_insert_of_ne _ hn _) (fun n _ => Iff.rfl) (fun n _ => Iff.rfl)
        (fun n _ => Iff.rfl) (fun n _ => rfl)
        (fun n hn => by
          show (θ • (σr.toTbl.thIns s (Q, .stopped p))).th.val n = (θ • σr.toTbl).th.val n
          rw [Tbl.smul_thIns]
          exact FMap.val_insert_of_ne _ hn _) (hat.tbl.lk t) ?_
      have hρx : (bd • (x.pool.th.insert t (μ • Q, ThrE.stopped (μ • p)))).val t =
          some (θ • Q, .stopped (θ • p)) := by
        have := FMap.smul_val_of_some bd (FMap.val_insert_self x.pool.th t (μ • Q, ThrE.stopped (μ • p)))
        rw [hfix] at this
        rw [this]
        show some (bd • μ • Q, ThrE.stopped (bd • μ • p)) = _
        rw [hμQ, hμp]
      show (θ • (σr.toTbl.thIns s (Q, .stopped p))).th.val t = _
      rw [Tbl.smul_thIns]
      show ((θ • σr.toTbl).th.insert t (θ • (Q, ThrE.stopped p))).val t = _
      rw [FMap.val_insert_self]
      show _ = if t ∈ (bd • (x.pool.th.insert t (μ • Q, ThrE.stopped (μ • p)))).dom then _ else _
      rw [ite_eq_left (by rw [FMap.hdom, hρx]; simp), ite_eq_left (Or.inl hpriv)]
      exact hρx.symm
    have hdirtyTh : ∀ (b : 𝔸) (Q₁ : Fml) (p₁ : Part 𝔸 W Fml),
        x'.pool.th.val b = some (Q₁, .stopped p₁) → b ∉ x'.priv →
        ¬ Disjoint (MvLbl.node (.stop b p₁) : MvLbl 𝔸 W Fml Z).names (x'.wait ∪ x'.env.free) := by
      intro b Q₁ p₁ hb hnp
      have hbt : b ≠ t := fun e => hnp (e ▸ hpriv)
      have hb' : x.pool.th.val b = some (Q₁, .stopped p₁) := by
        rw [← FMap.val_insert_of_ne x.pool.th hbt (μ • Q, ThrE.stopped (μ • p))]
        exact hb
      exact hat.dirtyTh b Q₁ p₁ hb' hnp
    have htk' : Disjoint (tkn g₁') x.env.free := hat.tkFree.mono_left (proof_fts_tkn_erase x.prod t)
    obtain ⟨hmove, hat''⟩ := ftf_fwdAt_own (x' := x') (σ₂' := σ₂') (T₁ := x.pool.toTbl)
      (k₀ := emp) (k' := x.park) (r' := σ₂'.rest) (g₁' := g₁') (s₁ := t) (B' := ∅)
      (N' := ∅) H hat hfit hrm hMv hF (Finset.disjoint_empty_left _) hFl OwnKind.plain hstl hna
      (join_emp _) (join_emp _) hprod hsup hx'e hsh hacc' (Finset.empty_subset _) hdl hpool hkp
      ho' ho rfl s₀ hs'D hσ's hq's hs'θ hround hproph hrest htbl hat.restTbl hat.dirty hdirtyTh hbj
      htk'
    exact ⟨θ, pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl, fun b _ _ => rfl, hat''⟩
  · -- the thread has no entry in the real table: it has none in the own table (it was detached)
    rw [hσth] at hTth
    have hxth : x.pool.th.val t = none := by
      cases hx : x.pool.th.val t with
      | none => rfl
      | some e =>
        exfalso
        have hv : (bd • x.pool).th.val t = some (bd • e) := by
          show (bd • x.pool.th).val t = _
          rw [← hfix]; exact FMap.smul_val_of_some bd hx
        have hd : t ∈ (bd • x.pool).th.dom := by rw [FMap.hdom, hv]; simp
        rw [ite_eq_left hd, ite_eq_left (Or.inl hpriv), hv] at hTth
        exact absurd hTth (by simp)
    obtain ⟨r', hr', hprod⟩ := Cfg.prod_stopRest hprodx htx htokx
    have hstl : Step M sem (x.pool.withTbl x.pool.toTbl) ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) t ∅ ∅
        (((x.pool.dropThr t).setRest r').dropTok t) :=
      Step.stopRest htx htokx (hsem μ Q p hpQ) hxth hr'
    set σ₂' : Cfg 𝔸 S W Fml Y := ((x.pool.dropThr t).setRest r').dropTok t with hσ₂'
    set g₁' : Part 𝔸 W Fml := (x.prod.1, x.prod.2.1, x.prod.2.2.1, x.prod.2.2.2.erase t) with hg₁'
    set x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) :=
      ⟨σ₂'.setRest σ₂'.rest, g₁', x.env, x.wait, x.priv, x.bound, x.seen, x.park⟩ with hx'
    have hx'e : x' = ⟨σ₂'.setRest σ₂'.rest, g₁', x.env, x.wait, x.priv ∪ ∅, x.bound, x.seen ∪ ∅,
        x.park⟩ := by rw [hx', Finset.union_empty, Finset.union_empty]
    have hsh : (LzSt.shown x') = (LzSt.shown x) :=
      ftf_shown_eq (B := ∅) rfl (Finset.union_empty _).symm (Finset.disjoint_empty_left _)
        (stripTok_erase_run hpriv x.prod)
    have hproph : Proph pre x' :=
      ⟨hat.proph.wait, hat.proph.seen, hat.proph.nodup, hat.proph.apart, hat.proph.made⟩
    have hrest : BackPool bd σl x' (θ • ((ρ.dropThr s).setRest r'').dropTok s) := by
      refine ⟨?_, ?_, hat.rest.out, ?_⟩
      · show θ • ρ.pool.erase s = bd • x.pool.pool.erase t
        rw [FMap.smul_erase, FMap.smul_erase, hfix, hpl]
      · show θ • ρ.tok.erase s = bd • x.pool.tok.erase t
        rw [FMap.smul_erase, FMap.smul_erase, hfix, htl]
      · obtain ⟨r₀, ph, hr₀, hph, hrr⟩ := hat.rest.rest
        obtain ⟨r₀', h1, h2⟩ := join_assoc' hr' hr₀
        refine ⟨r₀', ph, h2, hph, ?_⟩
        have h3 := NomSepAlg.join_smul bd h1
        rw [hμp] at h3
        have h4 : Join (θ • p) (θ • ρ.rest) (θ • r'') := NomSepAlg.join_smul θ hr''
        obtain ⟨w, hw1, hw2⟩ := join_assoc' h4 hrr
        obtain rfl := join_func hw1 h3
        exact hw2
    have htk' : Disjoint (tkn g₁') x.env.free := hat.tkFree.mono_left (proof_fts_tkn_erase x.prod t)
    have htbl : BackTbl bd ∅ σl x'
        ((θ • ((ρ.dropThr s).setRest r'').dropTok s).withTbl (θ • σr').toTbl) :=
      ⟨hat.tbl.lk, hat.tbl.th⟩
    obtain ⟨hmove, hat''⟩ := ftf_fwdAt_own (x' := x') (σ₂' := σ₂') (T₁ := x.pool.toTbl)
      (k₀ := emp) (k' := x.park) (r' := σ₂'.rest) (g₁' := g₁') (s₁ := t) (B' := ∅)
      (N' := ∅) H hat hfit hrm hMv hF (Finset.disjoint_empty_left _) hFl OwnKind.plain hstl hna
      (join_emp _) (join_emp _) hprod hsup hx'e hsh hacc' (Finset.empty_subset _) hdl hpool hkp
      ho' ho rfl s₀ hs'D hσ's hq's hs'θ hat.round hproph hrest htbl hat.restTbl hat.dirty
      hat.dirtyTh hbj htk'
    exact ⟨θ, pre, gh, x', _, _, hmove, Relation.ReflTransGen.refl, fun b _ _ => rfl, hat''⟩

end

end SSA.V13afee2b.SC.Pool
