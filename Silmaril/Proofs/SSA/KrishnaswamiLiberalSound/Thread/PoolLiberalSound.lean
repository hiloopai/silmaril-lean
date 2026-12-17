module

public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundD.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalSound.lean
   Revision e4af7af9c2c80e8a1127c424e6398732ed3f78bd. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Ve4af7af9.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V6807f849.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem proof_libJoinF_start (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {ρ : Cfg 𝔸 S W Fml X} {q : E.Q} (hG : G ⊆ D)
    (hK : Known E D ρ q) (hfit : Fits sem ρ (E.part q)) :
    LibJoinF M sem E G 1 (D, ρ, LibSt.start S X (E.part q) q) (D, ρ, q) ρ := by
  let σ₀ : Cfg 𝔸 S W Fml X := ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩
  have hσ₀ : (LibSt.start S X (E.part q) q : LibSt 𝔸 S W Fml X E.Q).pool = σ₀ := rfl
  have hsl : ((σ₀.slots.erase .env).erase .rest) = ∅ := by
    ext i
    cases i <;> simp [σ₀, Cfg.slots, Tbl.nil, FMap.dom_empty]
  have hsup0 : Supports (↑D : Set 𝔸) σ₀ :=
    Cfg.supports_iff.2 ⟨Tbl.supports_nil, FMap.supports_empty, FMap.supports_empty,
      fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩
  have hEN : (SSA.SC.Pool.Env.liberal M sem E fun _ => False).Named D :=
    SSA.SC.Pool.Env.Named.liberal hW hM hE hI hsem hK.env (fun _ _ _ h => h)
  have hst : Supports (↑D : Set 𝔸) (LibSt.start S X (E.part q) q : LibSt 𝔸 S W Fml X E.Q) :=
    LibSt.supports_iff.2 ⟨hsup0, supports_iff_supp.2 (hK.env.supp_part subset_rfl hK.state),
      hK.state, Finset.empty_subset _, Finset.empty_subset _⟩
  refine ⟨⟨⟨fun _ _ => rfl, ⟨Mix.empty_right _, Mix.empty_right _, Mix.empty_right _,
    join_emp _, fun _ => by simp [LibSt.start], fun _ => by simp [LibSt.start]⟩,
    (one_smul _ _).symm, (one_smul _ _).symm, ?_, hfit, ?_, ⟨hEN, hK.pool, hst⟩, hK,
    ⟨D, hK.pool, hsup0, hK.state, Finset.disjoint_empty_right _⟩,
    ⟨by simp [LibSt.start, Tbl.nil, FMap.dom_empty], Finset.disjoint_empty_left _⟩⟩,
    ⟨D, subset_rfl, hG, hK.pool, hsup0, hK.state, Finset.disjoint_empty_right _⟩,
    Finset.disjoint_empty_left _⟩, ?_, ?_⟩
  · show Fits sem ρ ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part (LibSt.start S X (E.part q) q))
    rw [SSA.SC.Pool.liberal_part_start]
    exact hfit
  · show BigJoin (σ₀.part (E.part q)) σ₀.slots (E.part q)
    refine Cfg.bj_comp (R₁ := emp) (t := emp) ?_ (join_emp _) (join_emp _)
    rw [hsl]
    exact BigJoin.empty
  · intro z _ a Q _ _ _ p _
    exact stripTok_empty p
  · constructor <;> simp [LibSt.start, FMap.dom_empty]

theorem proof_libJoinF_atBot {π : FinPerm 𝔸} {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinF M sem E G π v u m) (hb : v.2.1.AtBot ∨ v.2.2.pool.AtBot) : u.2.1.AtBot := by
  have hm : ∃ t p, m.pool.val t = some (⊥, p) := by
    rcases hb with ⟨t, p, ht⟩ | ⟨t, p, ht⟩
    · exact ⟨t, p, h.base.base.mg.pool.left ht⟩
    · exact ⟨t, p, h.base.base.mg.pool.right ht⟩
  obtain ⟨t, p, hm⟩ := hm
  rw [h.base.base.pool]
  exact ⟨π t, π • p, (FMap.smul_val_of_some π hm).trans
    (congrArg (fun c => some (c, π • p)) (Tree.smul_bot π))⟩

theorem proof_libJoinF_step (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (_hM : ∀ a, M.PersAct a) (_hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (_hTok : TokNamed sem) (hN : E.Named G) (F : E.Q → Prop) {π : FinPerm 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinF M sem E G π v u m) (hs : (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).step v v') :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (sys M sem E).step u u' ∧ LibJoinF M sem E G π' v' u' m' := by
  have hs0 : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).step v v' := hs
  obtain ⟨D, ρ, o⟩ := v
  obtain ⟨U, um, uq⟩ := u
  have hb := h.base.base
  have hKS' := hb.knownS.step hW hs0
  obtain ⟨s, hsD, hGs, hsρ, hsp, hse, hsf⟩ := h.base.freeX
  have hoD := LibSt.supports_iff.1 hb.knownS.state
  have hGD : G ⊆ D := hGs.trans hsD
  have hum : um = π • m := hb.pool
  have huq : uq = π • o.env := hb.env
  subst hum huq
  cases hs0 with
  | @mk _ _ ρ' _ t B N z hF hst hd =>
    have hspl := LibMg.spl hb.mg hb.old
    have hmD : Supports (↑D : Set 𝔸) m := hspl.supports hb.knownS.pool hoD.1
    obtain ⟨zm, hFm⟩ := hb.fitM
    have hz1 : zm.1 = z.1 := LibJoin.whole hb hFm.prod hF.prod
    have hEpD : Supports (↑D : Set 𝔸) (E.part o.env) :=
      supports_iff_supp.2 (hN.supp_part hGD hoD.2.2.1)
    have hzmD : Supports (↑D : Set 𝔸) zm := Cfg.supports_prod hmD hEpD hFm.prod
    have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
    have hzB : ∀ b ∈ B, b ∉ zm.2.2.2.dom := fun b hbB hm =>
      Finset.disjoint_left.1 hBD hbB (part_tok_dom hzmD hm)
    obtain ⟨-, hop, hoo, -, hok⟩ := Cfg.supports_iff.1 hoD.1
    have hB' : Disjoint B (o.priv ∪ o.pool.pool.dom ∪ o.pool.out.dom ∪ o.pool.tok.dom) :=
      hBD.mono_right (Finset.union_subset (Finset.union_subset (Finset.union_subset hoD.2.2.2.2
        (FMap.dom_subset_of_supports hop)) (FMap.dom_subset_of_supports hoo))
        (FMap.dom_subset_of_supports hok))
    have hP : Disjoint o.priv (ρ.lk.dom ∪ ρ.th.dom ∪ ρ.pool.dom) :=
      Finset.disjoint_union_right.2 ⟨hb.old.2,
        h.base.privIds.mono_right Finset.subset_union_left⟩
    obtain ⟨m', hsm, hR'⟩ := Step.carryMg hst (LibMg.mgRel (o := o) hb.mg) hP hB' hF.prod hFm.prod hz1 hzB hFm.out
    have hstepI : (sys M sem E).step (D, m, o.env) (D ∪ N ∪ supp zm.1, m', o.env) :=
      EStep.mk hFm hsm (by rw [hz1]; exact hd)
    obtain ⟨π', u', hπ', hT, hu1, hu2⟩ :=
      transfer_step hE hsem hN (U := U) (π := π) hGD hmD hoD.2.2.1 hb.fixG hstepI
    have hzms : Supports (↑s : Set 𝔸) zm := Cfg.supports_prod (hspl.supports hsρ hsp)
      (supports_iff_supp.2 (hN.supp_part hGs hse)) hFm.prod
    have hNs : N ⊆ s ∪ B := by
      intro a ha
      have h1 := Step.learnt hI hst hsρ hF.prod ha
      rw [← hz1] at h1
      simp only [Finset.mem_union] at h1 ⊢
      rcases h1 with (h1 | h1) | h1
      · exact Or.inl h1
      · exact Or.inl (part_fst_supp hzms h1)
      · exact Or.inr h1
    have hBf : Disjoint B o.free := hBD.mono_right hoD.2.2.2.1
    have hBp : Disjoint B o.priv := hBD.mono_right hoD.2.2.2.2
    obtain ⟨hids, htbl⟩ := Step.doms hst
    have hfreeX : ∃ s' : Finset 𝔸, s' ⊆ D ∪ N ∪ supp z.1 ∧ G ⊆ s' ∧ Supports (↑s' : Set 𝔸) ρ' ∧
        Supports (↑s' : Set 𝔸) o.pool ∧ Supports (↑s' : Set 𝔸) o.env ∧ Disjoint s' o.free := by
      refine ⟨s ∪ N, Finset.union_subset (hsD.trans (Finset.subset_union_left.trans
        Finset.subset_union_left)) (Finset.subset_union_right.trans Finset.subset_union_left),
        hGs.trans Finset.subset_union_left, hst.supports hW hsρ,
        hsp.mono (Finset.coe_subset.2 Finset.subset_union_left),
        hse.mono (Finset.coe_subset.2 Finset.subset_union_left), ?_⟩
      refine Finset.disjoint_union_left.2 ⟨hsf, ?_⟩
      exact (Finset.disjoint_of_subset_left hNs (Finset.disjoint_union_left.2 ⟨hsf, hBf⟩))
    refine ⟨π', u', m', hT, ⟨⟨⟨hπ', hR'.libMg, hu1, hu2, hst.fits ⟨z, hF⟩, hsm.fits ⟨zm, hFm⟩,
      hb.libProd, hKS', hb.knownT.step hW hT, ?_, ⟨hb.old.1, ?_⟩⟩, hfreeX, ?_⟩, ?_, ?_⟩⟩
    · obtain ⟨s', -, -, h1, h2, h3, h4⟩ := hfreeX
      exact ⟨s', h1, h2, h3, h4⟩
    · exact Finset.disjoint_of_subset_right htbl (Finset.disjoint_union_right.2 ⟨hb.old.2, hBp.symm⟩)
    · exact Finset.disjoint_of_subset_right hids
        (Finset.disjoint_union_right.2 ⟨h.base.privIds, hBp.symm⟩)
    · -- the clause `loose`
      intro z' hz' a Q hza haP hth p hp
      have hmth : m'.th.val a = none := by rw [hR'.tbl.th_of haP]; exact hth
      rcases Step.runs hsm hFm hz'.prod a ⟨Q⟩ hza hmth with ⟨h0, h0th⟩ | hemp
      · refine h.loose zm hFm a Q h0 haP ?_ p hp
        rw [← (LibMg.mgRel (o := o) hb.mg).tbl.th_of haP]; exact h0th
      · obtain rfl := hemp p hp
        exact stripTok_emp' _
    · -- the clause `tokApart`
      have hBo : Disjoint B (o.pool.pool.dom ∪ o.pool.out.dom) :=
        hB'.mono_right (fun a ha => by simp only [Finset.mem_union] at ha ⊢; tauto)
      have hBk : Disjoint B o.pool.tok.dom :=
        hB'.mono_right (fun a ha => by simp only [Finset.mem_union] at ha ⊢; tauto)
      refine ⟨Finset.disjoint_of_subset_left (Step.tok_dom hst)
        (Finset.disjoint_union_left.2 ⟨h.tokApart.1, hBo⟩), ?_⟩
      exact Finset.disjoint_of_subset_right hids
        (Finset.disjoint_union_right.2 ⟨h.tokApart.2, hBk.symm⟩)

theorem proof_libJoinF_move (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (_hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G) (F : E.Q → Prop) {π : FinPerm 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X} {acc : Bool}
    (h : LibJoinF M sem E G π v u m) (hm : (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move v acc v') :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (((acc = true → F v.2.2.env) ∧ (sys M sem E).step u u') ∨ (sys M sem E).move u acc u') ∧
      LibJoinF M sem E G π' v' u' m' := by
  obtain ⟨D, ρ, σ₂, g₁, q, V, P⟩ := v
  have hb := h.base.base
  cases hm with
  | @mk _ _ ρ' _ o' B N l z hF hmv' hmvρ hfit hd =>
    obtain ⟨σ₂', g₁', q', V', P'⟩ := o'
    rcases hmv' with ⟨hlb, hacc⟩ | ⟨hbs, hV, hP⟩
    · have hmF : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move (D, ρ, ⟨σ₂, g₁, q, V, P⟩) false
          (D ∪ N ∪ supp z.1, ρ', ⟨σ₂', g₁', q', V', P'⟩) :=
        EMove.mk hF (Or.inl ⟨hlb, fun h' => absurd h' Bool.false_ne_true⟩) hmvρ hfit hd
      have hKS' := hb.knownS.move hmF
      cases hlb with
      | out hst hl0 _ hprod' =>
        obtain ⟨π', u', m', hstep, hJ⟩ :=
          libJoinF_case_out hW hE hI hM hsem hN h hF hst hl0 hprod' hmvρ hfit hd hKS'
        exact ⟨π', u', m', Or.inl ⟨hacc, hstep⟩, hJ⟩
      | own hst hnb _ hprod' =>
        obtain ⟨e0, hq⟩ := hmvρ.quiet_inv
        subst ρ'
        obtain ⟨π', u', m', hstep, hJ⟩ :=
          libJoinF_case_own hW hE hI hsem hTok hN h hF hst hnb hprod' hq hfit hd hKS'
        exact ⟨π', u', m', Or.inl ⟨hacc, hstep⟩, hJ⟩
    · simp only at hV hP
      subst V' P'
      have hmF : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).move (D, ρ, ⟨σ₂, g₁, q, V, P⟩) acc
          (D ∪ N ∪ supp z.1, ρ', ⟨σ₂', g₁', q', V, P⟩) :=
        EMove.mk hF (Or.inr ⟨hbs, rfl, rfl⟩) hmvρ hfit hd
      have hKS' := hb.knownS.move hmF
      cases hbs with
      | env hEm hnew hok hprod' =>
        obtain ⟨π', u', m', hmove, hJ⟩ :=
          libJoinF_case_env hsem hN h hF hEm hnew hok hprod' hmvρ hfit hd hKS'
        exact ⟨π', u', m', Or.inr hmove, hJ⟩
      | take hEm hout hr hj hprod' =>
        obtain ⟨e0, -⟩ := hmvρ.quiet_inv
        subst ρ'
        obtain ⟨π', u', m', hmove, hJ⟩ :=
          libJoinF_case_take hsem hN h hF hEm hout hr hj hprod' hd hKS'
        exact ⟨π', u', m', Or.inr hmove, hJ⟩

theorem proof_libJoinF_reach (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G) (F : E.Q → Prop) {π : FinPerm 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinF M sem E G π v u m) (hr : (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Reach v v') :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (sys M sem E).Reach u u' ∧ LibJoinF M sem E G π' v' u' m' := by
  have htr : ∀ v₀ u₀ v₁, (∃ π m, LibJoinF M sem E G π v₀ u₀ m) →
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).tr v₀ v₁ →
      ∃ u₁, (sys M sem E).Reach u₀ u₁ ∧ ∃ π m, LibJoinF M sem E G π v₁ u₁ m := by
    rintro v₀ u₀ v₁ ⟨π₀, m₀, hJ⟩ (hs | ⟨b, hmv⟩)
    · obtain ⟨π', u', m', hs', hJ'⟩ := proof_libJoinF_step hW hE hI hM hL hsem hTok hN F hJ hs
      exact ⟨u', Sys.Reach.step hs', π', m', hJ'⟩
    · obtain ⟨π', u', m', hs' | hs', hJ'⟩ := proof_libJoinF_move hW hE hI hM hL hsem hTok hN F hJ hmv
      · exact ⟨u', Sys.Reach.step hs'.2, π', m', hJ'⟩
      · exact ⟨u', Sys.Reach.move hs', π', m', hJ'⟩
  obtain ⟨u', hu, π', m', hJ⟩ := Sys.reach_of (R := fun v u => ∃ π m, LibJoinF M sem E G π v u m)
    htr ⟨π, m, h⟩ hr
  exact ⟨π', u', m', hu, hJ⟩

theorem proof_libJoinF_div (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G) (F : E.Q → Prop) {π : FinPerm 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinF M sem E G π v u m) (hd : (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Div v) :
    (sys M sem E).Div u := by
  refine Sys.div_of (R := fun v u => ∃ π m, LibJoinF M sem E G π v u m) ?_ ?_ ⟨π, m, h⟩ hd
  · rintro v₀ u₀ v₁ ⟨π₀, m₀, hJ⟩ hs
    obtain ⟨π', u', m', hs', hJ'⟩ := proof_libJoinF_step hW hE hI hM hL hsem hTok hN F hJ hs
    exact ⟨u', hs', π', m', hJ'⟩
  · rintro v₀ u₀ ⟨π₀, m₀, hJ⟩ hb
    exact proof_libJoinF_atBot hJ (Or.inl hb)

theorem proof_libJoinF_live_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G) (F : E.Q → Prop) {π : FinPerm 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinF M sem E G π v u m) (hi : (V6807f849.Sys.live (sys M sem (SSA.SC.Pool.Env.liberal M sem E F))).Inf v) :
    (V6807f849.Sys.live (sys M sem E)).Inf u := by
  have hreach : ∀ v₀ u₀ v₁, (∃ π m, LibJoinF M sem E G π v₀ u₀ m) →
      (V6807f849.Sys.live (sys M sem (SSA.SC.Pool.Env.liberal M sem E F))).Reach v₀ v₁ →
      ∃ u₁, (V6807f849.Sys.live (sys M sem E)).Reach u₀ u₁ ∧ ∃ π m, LibJoinF M sem E G π v₁ u₁ m := by
    rintro v₀ u₀ v₁ ⟨π₀, m₀, hJ⟩ hr
    obtain ⟨π', u', m', hu, hJ'⟩ :=
      proof_libJoinF_reach hW hE hI hM hL hsem hTok hN F hJ (V6807f849.Sys.Reach.of_live hr)
    exact ⟨u', V6807f849.Sys.Reach.live hu, π', m', hJ'⟩
  refine Sys.inf_of (R := fun v u => ∃ π m, LibJoinF M sem E G π v u m) hreach ?_ ⟨π, m, h⟩ hi
  rintro v₀ u₀ v₁ ⟨π₀, m₀, hJ⟩ (hmv | ⟨-, hs⟩)
  · obtain ⟨π', u', m', hs' | hs', hJ'⟩ := proof_libJoinF_move hW hE hI hM hL hsem hTok hN F hJ hmv
    · exact ⟨u₀, u', Sys.Reach.refl _, Or.inr ⟨rfl, hs'.2⟩, π', m', hJ'⟩
    · exact ⟨u₀, u', Sys.Reach.refl _, Or.inl hs', π', m', hJ'⟩
  · obtain ⟨π', u', m', hs', hJ'⟩ := proof_libJoinF_step hW hE hI hM hL hsem hTok hN F hJ hs
    exact ⟨u₀, u', Sys.Reach.refl _, Or.inr ⟨rfl, hs'⟩, π', m', hJ'⟩

theorem proof_libJoinF_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hL : ∀ a, M.LocalAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hTok : TokNamed sem) (hN : E.Named G) {π : FinPerm 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinF M sem E G π v u m)
    (hi : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf v) :
    (sys M sem E).Inf u := by
  have hreach : ∀ v₀ u₀ v₁, (∃ π m, LibJoinF M sem E G π v₀ u₀ m) →
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach v₀ v₁ →
      ∃ u₁, (sys M sem E).Reach u₀ u₁ ∧ ∃ π m, LibJoinF M sem E G π v₁ u₁ m := by
    rintro v₀ u₀ v₁ ⟨π₀, m₀, hJ⟩ hr
    obtain ⟨π', u', m', hu, hJ'⟩ :=
      proof_libJoinF_reach hW hE hI hM hL hsem hTok hN (fun _ => False) hJ hr
    exact ⟨u', hu, π', m', hJ'⟩
  refine Sys.inf_of (R := fun v u => ∃ π m, LibJoinF M sem E G π v u m) hreach ?_ ⟨π, m, h⟩ hi
  rintro v₀ u₀ v₁ ⟨π₀, m₀, hJ⟩ hmv
  obtain ⟨π', u', m', hs' | hs', hJ'⟩ :=
    proof_libJoinF_move hW hE hI hM hL hsem hTok hN (fun _ => False) hJ hmv
  · exact (hs'.1 rfl).elim
  · exact ⟨u₀, u', Sys.Reach.refl _, hs', π', m', hJ'⟩

end

end SSA.Ve4af7af9.SC.Pool
