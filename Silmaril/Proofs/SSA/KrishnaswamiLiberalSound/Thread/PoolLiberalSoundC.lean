module

public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundB.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalSoundC.lean
   Revision e4af7af9c2c80e8a1127c424e6398732ed3f78bd. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Ve4af7af9.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V6807f849.SC.Pool
open scoped Pointwise ProdAlg

theorem proof_stripTok_run_mem {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml]
    {P : Finset 𝔸} {a : 𝔸} (ha : a ∈ P) (g : Part 𝔸 W Fml) :
    (stripTok P g).2.2.2.val a = none := by
  show (if a ∈ P then none else g.2.2.2.val a) = none
  rw [ite_eq_left ha]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem proof_stripTok_sub {P : Finset 𝔸} {a b : Part 𝔸 W Fml} (h : Sub a b) :
    Sub (stripTok P a) (stripTok P b) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨_, stripTok_join hr⟩

theorem TAct.proof_ent_or {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') : (Lbl.ent l) ∈ T.lk.dom ∪ T.th.dom ∨ (Lbl.ent l) ∈ l.made := by
  cases h with
  | fork a Q ha hj => exact Or.inr (by simp [Lbl.made, Lbl.ent])
  | newlock ℓ R pR hP hl hpR hj hj' => exact Or.inr (by simp [Lbl.made, Lbl.ent])
  | stop a Q pq ha => exact Or.inl (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some ha))
  | join a Q pq hj ha => exact Or.inl (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some ha))
  | detach a Q e hj hQ ha => exact Or.inl (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some ha))
  | acquire ℓ cl r hh hj hl => exact Or.inl (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hl))
  | release ℓ cl pR hh hj hl => exact Or.inl (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hl))
  | destroy ℓ R r hj hl => exact Or.inl (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hl))

theorem EAct.proof_dom_sub {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T p l T' p') : T'.lk.dom ∪ T'.th.dom ⊆ T.lk.dom ∪ T.th.dom ∪ l.made := by
  cases h with
  | fork _ _ h1 _ => exact TAct.dom_sub h1
  | stop _ _ _ _ _ h1 => exact TAct.dom_sub h1
  | gone _ _ _ _ _ _ => exact Finset.subset_union_left
  | node _ h1 => exact TAct.dom_sub h1

end

theorem Cfg.proof_prod_env_join {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {g g' x x' d : Part 𝔸 W Fml}
    (hx : BigJoin (σ.part g) σ.slots x) (hx' : BigJoin (σ.part g') σ.slots x') (hd : Join g' d g) :
    Join x' d x := by
  obtain ⟨R, hR, hj⟩ := Cfg.take_env hx
  obtain ⟨R', hR', hj'⟩ := Cfg.take_env hx'
  obtain rfl := (Cfg.env_others (g' := g) hR').func hR
  obtain ⟨y, hy, hy'⟩ := join_assoc hd hj
  obtain ⟨w, hw, hw'⟩ := join_assoc' hy' (join_comm hy)
  obtain rfl := join_func hw hj'
  exact hw'

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem LibJoinF.proof_ctx (hN : E.Named G) {π : FinPerm 𝔸} {D : Finset 𝔸} {ρ : Cfg 𝔸 S W Fml X}
    {o : LibSt 𝔸 S W Fml X E.Q} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinF M sem E G π (D, ρ, o) u m) {z : Part 𝔸 W Fml}
    (hF : FitsAt sem ρ (stripTok o.priv o.prod) z) :
    ∃ (s : Finset 𝔸) (zm : Part 𝔸 W Fml), s ⊆ D ∧ G ⊆ s ∧ Supports (↑s : Set 𝔸) ρ ∧
      Supports (↑s : Set 𝔸) o.pool ∧ Supports (↑s : Set 𝔸) o.env ∧ Disjoint s o.free ∧
      Supports (↑s : Set 𝔸) m ∧ Supports (↑s : Set 𝔸) zm ∧ Supports (↑s : Set 𝔸) o.prod ∧
      Supports (↑s : Set 𝔸) (E.part o.env) ∧
      FitsAt sem m (E.part o.env) zm ∧ BigJoin (ρ.part o.prod) ρ.slots zm ∧ zm.1 = z.1 ∧
      Spl m ρ o.pool ∧ o.free ⊆ D ∧ o.priv ⊆ D := by
  have hb := h.base.base
  obtain ⟨s, hsD, hGs, hsρ, hsp, hse, hsf⟩ := h.base.freeX
  have hoD := LibSt.supports_iff.1 hb.knownS.state
  have hspl := LibMg.spl hb.mg hb.old
  obtain ⟨zm, hFm⟩ := hb.fitM
  have hsm := hspl.supports hsρ hsp
  have hEs : Supports (↑s : Set 𝔸) (E.part o.env) := supports_iff_supp.2 (hN.supp_part hGs hse)
  exact ⟨s, zm, hsD, hGs, hsρ, hsp, hse, hsf, hsm, Cfg.supports_prod hsm hEs hFm.prod,
    Cfg.supports_prod hsp hEs hb.libProd, hEs, hFm, (hspl.prod_iff hb.libProd).1 hFm.prod,
    LibJoin.whole hb hFm.prod hF.prod, hspl, hoD.2.2.2.1, hoD.2.2.2.2⟩

theorem EAct.proof_liftEnv {P : Finset 𝔸} {σ₂ ρ m : Cfg 𝔸 S W Fml X} {gE gE' g₁ g₁' zm : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {T' T₀ T₀' : Tbl 𝔸 W Fml}
    (hρ : EAct sem ρ.toTbl (stripTok P g₁) l T' (stripTok P g₁'))
    (hE : EAct sem T₀ gE l T₀' gE')
    (hR : MgRel P σ₂ ρ m) (hold : Disjoint P (ρ.lk.dom ∪ ρ.th.dom))
    (hmade : ∀ n ∈ l.made, n ∉ P)
    (hp : BigJoin (σ₂.part gE) σ₂.slots g₁) (hp' : BigJoin (σ₂.part gE') σ₂.slots g₁')
    (hFm : FitsAt sem m gE zm)
    (hloose : ∀ (a : 𝔸) (Q : Fml), zm.2.2.2.val a = some ⟨Q⟩ → a ∉ P → ρ.th.val a = none →
      ∀ p ∈ sem Q, stripTok P p = p) :
    ∃ Tm', EAct sem m.toTbl gE l Tm' gE' ∧ TblMg P σ₂.toTbl T' Tm' := by
  have hsubE : Sub gE g₁ := by
    obtain ⟨R, -, hj⟩ := Cfg.take_env hp
    exact Sub.of_join_left hj
  have hthP : ∀ {a x}, ρ.th.val a = some x → a ∉ P := fun hx hP' =>
    Finset.disjoint_left.1 hold hP' (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some hx))
  have hmth : ∀ a, a ∉ P → m.th.val a = ρ.th.val a := fun a ha => hR.tbl.th_of ha
  cases hρ with
  | node hl hT =>
    have h₀ := hE.tact_of_plain hl
    have hent : (Lbl.ent l) ∉ P := by
      rcases TAct.proof_ent_or hT with h1 | h1
      · exact fun hP' => Finset.disjoint_left.1 hold hP' h1
      · exact hmade _ h1
    have hT' := TAct.restrictS h₀ hT (proof_stripTok_sub hsubE) hent
    obtain ⟨Tm', hTm, hmg⟩ := TAct.mg hT' hR.tbl hmade hold
    exact ⟨Tm', .node hl hTm, hmg⟩
  | fork a Q hT hj =>
    cases hE with
    | node hl _ => exact hl.elim
    | fork _ _ hT₀ hj₀ =>
      obtain ⟨-, hjE, -⟩ := hT₀.fork_inv
      obtain ⟨ha, -, rfl⟩ := hT.fork_inv
      have haP : a ∉ P := hmade a (by simp [Lbl.made])
      exact ⟨_, .fork a Q (.fork a Q (by rw [hmth a haP]; exact ha) hjE) hj₀,
        hR.tbl.thIns haP _⟩
  | stop a Q pq hj hth hT =>
    have haP : a ∉ P := hthP hth
    obtain ⟨Q', hth', hpq, hjq, rfl⟩ := hT.stop_inv
    obtain rfl : Q = Q' := (Prod.mk.inj (Option.some.inj (hth.symm.trans hth'))).1
    have hmt : m.th.val a = some (Q, .running) := by rw [hmth a haP]; exact hth
    have hrQ : (stripTok P g₁).2.2.2.val a = some ⟨Q⟩ := runTok_sub ⟨_, hj⟩
    have hQ₀ : ∀ {Q₀ : Fml}, gE.2.2.2.val a = some ⟨Q₀⟩ → Q₀ = Q := fun {Q₀} hr0 => by
      have : (stripTok P g₁).2.2.2.val a = some ⟨Q₀⟩ := by
        rw [stripTok_run_of haP]; exact run_mono hsubE hr0
      exact Excl.mk.inj (Option.some.inj (this.symm.trans hrQ))
    cases hE with
    | node hl _ => exact hl.elim
    | stop _ Q₀ _ hj₀ hth₀ hT₀ =>
      obtain ⟨Q₁, hth₁, hpq₀, hjq₀, -⟩ := hT₀.stop_inv
      obtain rfl := hQ₀ (runTok_sub ⟨_, hj₀⟩)
      exact ⟨_, .stop a Q₀ pq hj₀ hmt (.stop a Q₀ pq hmt hpq hjq₀), hR.tbl.thIns haP _⟩
    | gone _ Q₀ _ hj₀ hth₀ hq₀ =>
      obtain rfl := hQ₀ (runTok_sub ⟨_, hj₀⟩)
      have h1 : Join g₁' (runTok W a Q₀) g₁ := Cfg.proof_prod_env_join hp hp' hj₀
      have h2 : Join (stripTok P g₁') (runTok W a Q₀) (stripTok P g₁) := by
        have := stripTok_join (P := P) h1
        rwa [stripTok_runTok haP] at this
      obtain rfl := join_cancel hj h2
      obtain rfl : pq = emp := join_cancel hjq (join_comm (join_emp _))
      exact ⟨_, .stop a Q₀ emp hj₀ hmt (.stop a Q₀ emp hmt hpq (join_comm (join_emp _))),
        hR.tbl.thIns haP _⟩
  | gone a Q pq hj hth hq =>
    have hrQ : (stripTok P g₁).2.2.2.val a = some ⟨Q⟩ := runTok_sub ⟨_, hj⟩
    have haP : a ∉ P := fun hP' => by
      rw [proof_stripTok_run_mem hP'] at hrQ
      cases hrQ
    have hmt : m.th.val a = none := by rw [hmth a haP]; exact hth
    cases hE with
    | node hl _ => exact hl.elim
    | gone _ Q₀ _ hj₀ hth₀ hq₀ => exact ⟨_, .gone a Q₀ pq hj₀ hmt hq₀, hR.tbl⟩
    | stop _ Q₀ _ hj₀ hth₀ hT₀ =>
      obtain ⟨Q₁, hth₁, hpq₀, hjq₀, -⟩ := hT₀.stop_inv
      obtain rfl : Q₀ = Q₁ := (Prod.mk.inj (Option.some.inj (hth₀.symm.trans hth₁))).1
      have hr0 : gE.2.2.2.val a = some ⟨Q₀⟩ := runTok_sub ⟨_, hj₀⟩
      have hzm : zm.2.2.2.val a = some ⟨Q₀⟩ := Cfg.env_whole hFm.prod hr0
      -- `E` takes `pq` and the run token; beside `ρ` only the run token is seen
      obtain ⟨d, hd, hgd⟩ := join_assoc (join_comm hjq₀) hj₀
      have h1 : Join g₁' d g₁ := Cfg.proof_prod_env_join hp hp' hgd
      have hQQ : (stripTok P g₁).2.2.2.val a = some ⟨Q₀⟩ := by
        rw [stripTok_run_of haP]; exact run_mono hsubE hr0
      obtain rfl : Q₀ = Q := Excl.mk.inj (Option.some.inj (hQQ.symm.trans hrQ))
      have h2 := stripTok_join (P := P) h1
      have e : stripTok P d = runTok W a Q₀ := join_cancel (join_comm h2) (join_comm hj)
      have h3 := stripTok_join (P := P) hd
      rw [stripTok_runTok haP, e] at h3
      have hs0 : stripTok P pq = emp := join_cancel h3 (join_comm (join_emp _))
      have hpq : pq = emp := by
        rw [← hs0]
        exact (hloose a Q₀ hzm haP hth pq hpq₀).symm
      subst hpq
      obtain rfl : _ = gE' := join_func hjq₀ (join_comm (join_emp gE'))
      exact ⟨_, .gone a Q₀ emp hj₀ hmt hpq₀, hR.tbl⟩

theorem proof_libJoinF_case_env
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} {D : Finset 𝔸} {ρ ρ' : Cfg 𝔸 S W Fml X}
    {o : LibSt 𝔸 S W Fml X E.Q} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    {z : Part 𝔸 W Fml} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} {q' : E.Q}
    {g₁' : Part 𝔸 W Fml}
    (h : LibJoinF M sem E G π (D, ρ, o) u m)
    (hF : FitsAt sem ρ (stripTok o.priv o.prod) z)
    (hEm : E.move o.env B N l acc q')
    (hnew : ∀ l₀, l = .node l₀ → Disjoint l₀.new (o.pool.pool.dom ∪ o.pool.out.dom))
    (hok : MvOk sem (E.part o.env) l (E.part q'))
    (hprod' : BigJoin (o.pool.part (E.part q')) o.pool.slots g₁')
    (hmv : Move sem ρ (stripTok o.priv o.prod) l ρ' (stripTok o.priv g₁'))
    (hfit : Fits sem ρ' (stripTok o.priv g₁'))
    (hd : Disjoint B (D ∪ supp z.1))
    (hKS' : Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) (D ∪ N ∪ supp z.1) ρ'
      ⟨o.pool, g₁', q', o.free, o.priv⟩) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (sys M sem E).move u acc u' ∧
      LibJoinF M sem E G π' (D ∪ N ∪ supp z.1, ρ', ⟨o.pool, g₁', q', o.free, o.priv⟩) u' m' := by
  obtain ⟨s, zm, hsD, hGs, hsρ, hsp, hse, hsf, hsm, hzms, -, -, hFm, hρg, hz1, hspl, hVD, hPD⟩ :=
    LibJoinF.proof_ctx hN h hF
  have hb := h.base.base
  have hBs : Disjoint B (s ∪ supp zm.1) := by
    rw [hz1]; exact hd.mono_right (Finset.union_subset_union_left hsD)
  have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
  have hBP : Disjoint B o.priv := hBD.mono_right hPD
  have hBV : Disjoint B o.free := hBD.mono_right hVD
  have hBsz : ∀ a ∈ B, a ∉ zm.2.2.2.dom := fun a ha hm =>
    Finset.disjoint_left.1 hBD ha (hsD (part_tok_dom hzms hm))
  obtain ⟨hq', hl⟩ := hN.made s o.env B N l acc q' hGs hse hEm
  have hgiven : l.given ⊆ s := hmv.given_subset hsρ
  have hBN : B ⊆ N := hN.known _ _ _ _ _ _ hEm
  suffices key : ∃ m', Move sem m (E.part o.env) l m' (E.part q') ∧ Fits sem m' (E.part q') ∧
      LibMg ρ' ⟨o.pool, g₁', q', o.free, o.priv⟩ m' ∧ Disjoint o.priv (ρ'.lk.dom ∪ ρ'.th.dom) ∧
      ρ'.pool.dom ∪ ρ'.out.dom ⊆ ρ.pool.dom ∪ ρ.out.dom ∧ ρ'.tok.dom ⊆ ρ.tok.dom ∧
      (∀ z' : Part 𝔸 W Fml, FitsAt sem m' (E.part q') z' → ∀ (a : 𝔸) (Q : Fml),
        z'.2.2.2.val a = some ⟨Q⟩ → a ∉ o.priv → ρ'.th.val a = none →
        ∀ p ∈ sem Q, stripTok o.priv p = p) by
    obtain ⟨m', hmvm, hfm', hmg', hold', hids', htok', hloose'⟩ := key
    have hT : (sys M sem E).move (s, m, o.env) acc (s ∪ N ∪ supp zm.1, m', q') :=
      EMove.mk hFm hEm hmvm hfm' hBs
    have hnames : l.names ⊆ s ∪ B := (MvLbl.supports_iff.1 hl).trans
      (Finset.union_subset subset_rfl (hgiven.trans Finset.subset_union_left))
    obtain ⟨π', u', hT', hJ⟩ := LibJoinF.of_move hsem hN
      (v' := (D ∪ N ∪ supp z.1, ρ', ⟨o.pool, g₁', q', o.free, o.priv⟩)) h hGs hsm hse hT rfl
      ⟨hmg', hfit, hprod', hKS', ⟨hb.old.1, hold'⟩,
        ⟨s ∪ B, Finset.union_subset (hsD.trans (Finset.subset_union_left.trans
          Finset.subset_union_left)) (hBN.trans (Finset.subset_union_right.trans
          Finset.subset_union_left)), hGs.trans Finset.subset_union_left,
          hmv.supports (hsρ.mono (Finset.coe_subset.2 Finset.subset_union_left)) hnames,
          hsp.mono (Finset.coe_subset.2 Finset.subset_union_left),
          hq'.mono (Finset.coe_subset.2 (Finset.union_subset subset_rfl
            (hgiven.trans Finset.subset_union_left))),
          Finset.disjoint_union_left.2 ⟨hsf, hBV⟩⟩,
        h.base.privIds.mono_right hids', hloose',
        ⟨h.tokApart.1.mono_left htok', h.tokApart.2.mono_right hids'⟩⟩
    exact ⟨π', u', m', hT', hJ⟩
  cases hmv with
  | quiet hq =>
    have hqE : (E.part q').2 = (E.part o.env).2 := hok
    obtain ⟨y', hy'⟩ := hfit
    have hsnd : o.prod.2 = g₁'.2 := Cfg.whole_snd hqE.symm hb.libProd hprod'
    have hρ' : BigJoin (ρ.part g₁') ρ.slots ((y'.1, zm.2) : Part 𝔸 W Fml) :=
      Cfg.prod_reenv hρg hy'.prod rfl hsnd.symm
    have hm' := (hspl.prod_iff hprod').2 hρ'
    have hFm' : FitsAt sem m (E.part q') ((y'.1, zm.2) : Part 𝔸 W Fml) := FitsAt.reenv hFm hm' rfl
    refine ⟨m, .quiet hqE, ⟨_, hFm'⟩, MgRel.libMg (o := ⟨o.pool, g₁', q', o.free, o.priv⟩) (LibMg.mgRel (o := o) hb.mg),
      hb.old.2, subset_rfl, subset_rfl, ?_⟩
    intro z' hz' a Q hza haP hth p hp
    obtain rfl := hz'.prod.func hm'
    exact h.loose zm hFm a Q hza haP hth p hp
  | @node g'' l₀ T' hact hnewρ =>
    obtain ⟨T₀, T₀', hE⟩ := hok
    have hmadeB : l₀.made ⊆ B := hN.fresh _ _ _ _ _ _ hEm
    obtain ⟨Tm', hEm', hmg⟩ := EAct.proof_liftEnv hact hE (LibMg.mgRel (o := o) hb.mg) hb.old.2
      (fun n hn hP => Finset.disjoint_left.1 hBP (hmadeB hn) hP) hb.libProd hprod' hFm
      (h.loose zm hFm)
    have hfk : ∀ a Q, l₀ = .fork a Q → a ∉ zm.2.2.2.dom := by
      rintro a Q rfl
      exact hBsz a (hmadeB (by simp [Lbl.made]))
    obtain ⟨z₁, hz₁, hrel⟩ := EAct.fitsAt_runs hEm' hFm hfk
    refine ⟨m.withTbl Tm', .node hEm' ?_, ⟨z₁, hz₁⟩, MgRel.libMg (o := ⟨o.pool, g₁', q', o.free, o.priv⟩) (MgRel.withTblL (LibMg.mgRel (o := o) hb.mg) hmg), ?_,
      subset_rfl, subset_rfl, ?_⟩
    · refine Finset.disjoint_left.2 fun a ha hm => ?_
      have h1 := Finset.disjoint_left.1 hnewρ ha
      have h2 := Finset.disjoint_left.1 (hnew l₀ rfl) ha
      simp only [Finset.mem_union, not_or] at h1 h2 hm
      rcases hm with hm | hm
      · rcases hb.mg.pool.mem_dom.1 hm with h3 | h3
        · exact h1.1 h3
        · exact h2.1 h3
      · rcases hb.mg.out.mem_dom.1 hm with h3 | h3
        · exact h1.2 h3
        · exact h2.2 h3
    · refine Finset.disjoint_of_subset_right (EAct.proof_dom_sub hact)
        (Finset.disjoint_union_right.2 ⟨hb.old.2, ?_⟩)
      exact (hBP.symm).mono_right hmadeB
    · intro z' hz' a Q hza haP hth p hp
      obtain rfl := hz'.prod.func hz₁.prod
      have hmth' : (m.withTbl Tm').th.val a = none := by
        show Tm'.th.val a = none
        rw [hmg.th_of haP]; exact hth
      rcases hrel a ⟨Q⟩ hza hmth' with ⟨h0, h0th⟩ | hemp
      · exact h.loose zm hFm a Q h0 haP (by rw [← (LibMg.mgRel (o := o) hb.mg).tbl.th_of haP]; exact h0th) p hp
      · rw [hemp p hp]; exact stripTok_emp' _
  | @cont g'' t x r r' hout hpr hj =>
    obtain ⟨p', hp1, hp2⟩ := hok
    have htout : t ∈ ρ.pool.dom ∪ ρ.out.dom := Finset.mem_union_right _ (FMap.mem_dom_of_eq_some hout)
    have hσk : o.pool.tok.val t = none := FMap.not_mem_dom_iff.1 fun hm =>
      Finset.disjoint_left.1 h.tokApart.2 hm htout
    have hσo : o.pool.out.val t = none := hb.mg.out.right_none hout
    have htokm : m.tok.val t = ρ.tok.val t := by
      rcases hb.mg.tok t with ⟨e1, -⟩ | ⟨e1, e2⟩
      · exact e1
      · rw [e1, hσk, e2]
    have hmout : m.out.val t = some (x, r) := hb.mg.out.left hout
    have hp1' : Join r (m.tokPart t) p' := by
      show Join r (optTok W t (m.tok.val t)) p'
      rw [htokm]; exact hp1
    have hmv' : Move sem m (E.part o.env) (.cont t x r (ρ.tok.val t)) ((m.dropOut t).dropTok t)
        (E.part q') := by
      have := Move.cont (sem := sem) (σ := m) (g := E.part o.env) hmout hp1' hp2
      rwa [htokm] at this
    have hFm' : FitsAt sem ((m.dropOut t).dropTok t) (E.part q') zm :=
      ⟨Cfg.bigJoin_cont hFm.prod hmout hp1' hp2, hFm.agree, hFm.good,
        hFm.out.mono_right (Finset.erase_subset _ _)⟩
    refine ⟨_, hmv', ⟨zm, hFm'⟩, MgRel.libMg (o := ⟨o.pool, g₁', q', o.free, o.priv⟩)
        (((LibMg.mgRel (o := o) hb.mg).dropOut hσo).dropTok hσk), hb.old.2,
      ?_, ?_, ?_⟩
    · intro a ha
      simp only [Cfg.dropTok, Cfg.dropOut, FMap.dom_erase, Finset.mem_union, Finset.mem_erase]
        at ha ⊢
      tauto
    · intro a ha
      simp only [Cfg.dropTok, Cfg.dropOut, FMap.dom_erase, Finset.mem_erase] at ha ⊢
      exact ha.2
    · intro z' hz' a Q hza haP hth p hp
      obtain rfl := hFm'.prod.func hz'.prod
      exact h.loose zm hFm a Q hza haP hth p hp

theorem proof_libJoinF_case_take
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} {D : Finset 𝔸} {ρ : Cfg 𝔸 S W Fml X}
    {o : LibSt 𝔸 S W Fml X E.Q} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    {z : Part 𝔸 W Fml} {B N : Finset 𝔸} {acc : Bool} {q' : E.Q} {t : 𝔸} {x : X}
    {r r' : Part 𝔸 W Fml}
    (h : LibJoinF M sem E G π (D, ρ, o) u m)
    (hF : FitsAt sem ρ (stripTok o.priv o.prod) z)
    (hEm : E.move o.env B N (.cont t x r (o.pool.tok.val t)) acc q')
    (hout : o.pool.out.val t = some (x, r)) (hr : Join r (o.pool.tokPart t) r')
    (hj : Join (E.part o.env) r' (E.part q'))
    (hprod' : BigJoin (((o.pool.dropOut t).dropTok t).part (E.part q'))
      ((o.pool.dropOut t).dropTok t).slots o.prod)
    (hd : Disjoint B (D ∪ supp z.1))
    (hKS' : Known (SSA.SC.Pool.Env.liberal M sem E fun _ => False) (D ∪ N ∪ supp z.1) ρ
      ⟨(o.pool.dropOut t).dropTok t, o.prod, q', o.free, o.priv⟩) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (sys M sem E).move u acc u' ∧
      LibJoinF M sem E G π' (D ∪ N ∪ supp z.1, ρ,
        ⟨(o.pool.dropOut t).dropTok t, o.prod, q', o.free, o.priv⟩) u' m' := by
  obtain ⟨s, zm, hsD, hGs, hsρ, hsp, hse, hsf, hsm, hzms, -, -, hFm, hρg, hz1, hspl, hVD, hPD⟩ :=
    LibJoinF.proof_ctx hN h hF
  have hb := h.base.base
  have hBs : Disjoint B (s ∪ supp zm.1) := by
    rw [hz1]; exact hd.mono_right (Finset.union_subset_union_left hsD)
  have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
  have hBV : Disjoint B o.free := hBD.mono_right hVD
  have htout : t ∈ o.pool.pool.dom ∪ o.pool.out.dom :=
    Finset.mem_union_right _ (FMap.mem_dom_of_eq_some hout)
  have hρk : ρ.tok.val t = none := FMap.not_mem_dom_iff.1 fun hm =>
    Finset.disjoint_left.1 h.tokApart.1 hm htout
  have hρo : ρ.out.val t = none := hb.mg.out.left_none hout
  have htokm : m.tok.val t = o.pool.tok.val t := by
    rcases hb.mg.tok t with ⟨e1, e2⟩ | ⟨e1, -⟩
    · rw [e1, hρk, e2]
    · exact e1
  have hmout : m.out.val t = some (x, r) := hb.mg.out.right hout
  have hp1' : Join r (m.tokPart t) r' := by
    show Join r (optTok W t (m.tok.val t)) r'
    rw [htokm]; exact hr
  have hmvm : Move sem m (E.part o.env) (.cont t x r (o.pool.tok.val t)) ((m.dropOut t).dropTok t)
      (E.part q') := by
    have := Move.cont (sem := sem) (σ := m) (g := E.part o.env) hmout hp1' hj
    rwa [htokm] at this
  have hFm' : FitsAt sem ((m.dropOut t).dropTok t) (E.part q') zm :=
    ⟨Cfg.bigJoin_cont hFm.prod hmout hp1' hj, hFm.agree, hFm.good,
      hFm.out.mono_right (Finset.erase_subset _ _)⟩
  have hT : (sys M sem E).move (s, m, o.env) acc (s ∪ N ∪ supp zm.1, (m.dropOut t).dropTok t, q') :=
    EMove.mk hFm hEm hmvm ⟨zm, hFm'⟩ hBs
  obtain ⟨hq', -⟩ := hN.made s o.env B N _ acc q' hGs hse hEm
  have hgiven := hmvm.given_subset hsm
  have hBN : B ⊆ N := hN.known _ _ _ _ _ _ hEm
  have hts : t ∈ s := (Cfg.supports_out hsp hout).1
  have hloose' : ∀ z' : Part 𝔸 W Fml, FitsAt sem ((m.dropOut t).dropTok t) (E.part q') z' →
      ∀ (a : 𝔸) (Q : Fml), z'.2.2.2.val a = some ⟨Q⟩ → a ∉ o.priv → ρ.th.val a = none →
      ∀ p ∈ sem Q, stripTok o.priv p = p := by
    intro z' hz' a Q hza haP hth p hp
    obtain rfl := hFm'.prod.func hz'.prod
    exact h.loose zm hFm a Q hza haP hth p hp
  have htok' : Disjoint ρ.tok.dom (((o.pool.dropOut t).dropTok t).pool.dom ∪
      ((o.pool.dropOut t).dropTok t).out.dom) ∧
      Disjoint ((o.pool.dropOut t).dropTok t).tok.dom (ρ.pool.dom ∪ ρ.out.dom) := by
    refine ⟨h.tokApart.1.mono_right ?_, h.tokApart.2.mono_left ?_⟩
    · intro a ha
      simp only [Cfg.dropTok, Cfg.dropOut, FMap.dom_erase, Finset.mem_union, Finset.mem_erase]
        at ha ⊢
      tauto
    · intro a ha
      simp only [Cfg.dropTok, Cfg.dropOut, FMap.dom_erase, Finset.mem_erase] at ha ⊢
      exact ha.2
  obtain ⟨π', u', hT', hJ⟩ := LibJoinF.of_move hsem hN
    (v' := (D ∪ N ∪ supp z.1, ρ, ⟨(o.pool.dropOut t).dropTok t, o.prod, q', o.free, o.priv⟩))
    h hGs hsm hse hT rfl
    ⟨MgRel.libMg (o := ⟨(o.pool.dropOut t).dropTok t, o.prod, q', o.free, o.priv⟩)
      (MgRel.dropTokR (MgRel.dropOutR (LibMg.mgRel (o := o) hb.mg) hρo) hρk), hb.fitS, hprod', hKS', ⟨hb.old.1, hb.old.2⟩,
      ⟨s ∪ B, Finset.union_subset (hsD.trans (Finset.subset_union_left.trans
          Finset.subset_union_left)) (hBN.trans (Finset.subset_union_right.trans
          Finset.subset_union_left)), hGs.trans Finset.subset_union_left,
        hsρ.mono (Finset.coe_subset.2 Finset.subset_union_left),
        (Cfg.supports_dropTok (Cfg.supports_dropOut hsp hts) hts).mono
          (Finset.coe_subset.2 Finset.subset_union_left),
        hq'.mono (Finset.coe_subset.2 (Finset.union_subset subset_rfl
          (hgiven.trans Finset.subset_union_left))),
        Finset.disjoint_union_left.2 ⟨hsf, hBV⟩⟩,
      h.base.privIds, hloose', htok'⟩
  exact ⟨π', u', _, hT', hJ⟩

end

end SSA.Ve4af7af9.SC.Pool
