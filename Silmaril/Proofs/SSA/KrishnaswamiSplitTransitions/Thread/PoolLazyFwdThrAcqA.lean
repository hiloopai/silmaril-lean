module

public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyFwdThrAcqA.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdThrAcqA.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V0ec8184a.SC.Pool (lib_part_smul)
open _root_.SSA.V13afee2b.SC.Pool (fta_cellFree_smul fta_emp_sub fta_sub_refl fta_sub_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fta_slots {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hρ : ρ.pool ≠ FMap.empty) :
    ∀ i ∈ x.pool.slots, ∃ (q₁ q₂ : Part 𝔸 W Fml) (j : Slot 𝔸),
      Join q₁ q₂ (x.pool.part ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) i) ∧ (q₂ = emp ∨ q₂ = x.park) ∧
      j ∈ (θ • σr).slots ∧ Sub (bdPerm pre • q₁) ((θ • σr).part (θ • ga) j) ∧
      (∀ k, j = .lock k → i = .lock k ∧ ∃ R r', x.pool.lk.val k = some (R, .free r')) := by
  obtain ⟨-, hI⟩ := hat.ftb_inv hρ
  set π := bdPerm pre with hπ
  set gL := (SSA.SC.Pool.Env.liberal M sem E F).part x.env with hgL
  -- the permutation fixes the part of the liberal environment and the names of the own table
  have hP := hat.proph
  obtain ⟨s0, -, hs0, hs0seen, hs0w⟩ := hI.libFix
  have hs0' : Supports (↑s0 : Set 𝔸) gL := lib_part_supports (o := (LibSt.noFree x.env)) hs0
  have hπgL : π • gL = gL := hP.fix_smul hs0' hs0seen hs0w
  have ownWait : Disjoint (x.pool.lk.dom ∪ x.pool.th.dom) x.wait := hI.ownWait
  have hTsupp := Tbl.supports_iff.1 (Cfg.supports_iff.1 hI.seenPool).1
  have hfixL : ∀ ℓ ∈ x.pool.lk.dom, π ℓ = ℓ := fun ℓ hℓ =>
    hP.fix (FMap.dom_subset_of_supports hTsupp.1 hℓ)
      (Finset.disjoint_left.1 ownWait (Finset.mem_union_left _ hℓ))
  have hfixT : ∀ a ∈ x.pool.th.dom, π a = a := fun a ha =>
    hP.fix (FMap.dom_subset_of_supports hTsupp.2 ha)
      (Finset.disjoint_left.1 ownWait (Finset.mem_union_right _ ha))
  -- the real product renamed
  have hgaθ : BigJoin ((θ • ρ).part gL) (θ • ρ).slots (θ • ga) := by
    have h := Cfg.prod_smul θ hat.prodR
    have he : x.env = θ • o := hat.env
    rw [← Cfg.slots_smul, ← lib_part_smul, ← he] at h
    exact h
  have hsubga : ∀ j ∈ (θ • ρ).slots, Sub ((θ • ρ).part gL j) ((θ • σr).part (θ • ga) .env) :=
    fun j hj => sub_of_slot hgaθ hj
  have henv : Slot.env ∈ (θ • σr).slots := Cfg.env_mem_slots
  have hR := hat.rest
  have htbl := hat.tbl
  -- the slots of the rest that the real rest has, renamed
  have hsame : ∀ i, (∀ ℓ, i ≠ .lock ℓ) → (∀ a, i ≠ .ent a) → i ≠ .rest → i ≠ .env →
      i ∈ x.pool.slots → π • i ∈ (θ • ρ).slots ∧
        (θ • ρ).part gL (π • i) = π • x.pool.part gL i := by
    intro i h1 h2 h3 h4 hi
    have e := Cfg.part_smul π x.pool gL i
    rw [hπgL] at e
    have hm := (Cfg.mem_slots_smul (π := π) (σ := x.pool)).2 hi
    cases i with
    | lock ℓ => exact absurd rfl (h1 ℓ)
    | ent a => exact absurd rfl (h2 a)
    | rest => exact absurd rfl h3
    | env => exact absurd rfl h4
    | thr t =>
      refine ⟨?_, ?_⟩
      · rw [Slot.smul_thr, Cfg.thr_mem_slots, hR.pool]
        rw [Slot.smul_thr, Cfg.thr_mem_slots] at hm
        exact hm
      · rw [← e, Slot.smul_thr]
        show (((θ • ρ).pool.val (π t)).map Prod.snd).getD emp =
          ((((π • x.pool).pool).val (π t)).map Prod.snd).getD emp
        rw [hR.pool]
    | tok t =>
      refine ⟨?_, ?_⟩
      · rw [Slot.smul_tok, Cfg.tok_mem_slots, hR.tok]
        rw [Slot.smul_tok, Cfg.tok_mem_slots] at hm
        exact hm
      · rw [← e, Slot.smul_tok]
        show (θ • ρ).tokPart (π t) = (π • x.pool).tokPart (π t)
        simp only [Cfg.tokPart, hR.tok]
        rfl
    | out t =>
      refine ⟨?_, ?_⟩
      · rw [Slot.smul_out, Cfg.out_mem_slots, hR.out]
        rw [Slot.smul_out, Cfg.out_mem_slots] at hm
        exact hm
      · rw [← e, Slot.smul_out]
        show (((θ • ρ).out.val (π t)).map Prod.snd).getD emp =
          ((((π • x.pool).out).val (π t)).map Prod.snd).getD emp
        rw [hR.out]
  obtain ⟨r₀, ph, hr₀, hph, hrest'⟩ := hR.rest
  have hrestSub : Sub (θ • ρ).rest ((θ • σr).part (θ • ga) .env) :=
    hsubga .rest Cfg.rest_mem_slots
  intro i hi
  cases i with
  | thr t =>
    obtain ⟨h1, h2⟩ := hsame (.thr t) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun h => by cases h) (fun h => by cases h) hi
    refine ⟨_, emp, .env, join_emp _, Or.inl rfl, henv, ?_, fun k h => by cases h⟩
    rw [← h2]; exact hsubga _ h1
  | tok t =>
    obtain ⟨h1, h2⟩ := hsame (.tok t) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun h => by cases h) (fun h => by cases h) hi
    refine ⟨_, emp, .env, join_emp _, Or.inl rfl, henv, ?_, fun k h => by cases h⟩
    rw [← h2]; exact hsubga _ h1
  | out t =>
    obtain ⟨h1, h2⟩ := hsame (.out t) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun h => by cases h) (fun h => by cases h) hi
    refine ⟨_, emp, .env, join_emp _, Or.inl rfl, henv, ?_, fun k h => by cases h⟩
    rw [← h2]; exact hsubga _ h1
  | rest =>
    refine ⟨r₀, x.park, .env, hr₀, Or.inr rfl, henv, ?_, fun k h => by cases h⟩
    exact (Sub.of_join_left hrest').trans hrestSub
  | env =>
    refine ⟨gL, emp, .env, join_emp _, Or.inl rfl, henv, ?_, fun k h => by cases h⟩
    rw [hπgL]
    exact hsubga .env Cfg.env_mem_slots
  | lock m =>
    have hm : m ∈ x.pool.lk.dom := Cfg.lock_mem_slots.1 hi
    obtain ⟨⟨R, e⟩, he⟩ := Option.ne_none_iff_exists'.1 ((x.pool.lk.hdom m).1 hm)
    cases e with
    | held =>
      refine ⟨emp, emp, .env, ?_, Or.inl rfl, henv, ?_, fun k h => by cases h⟩
      · rw [Cfg.part_lock_of he]; exact join_emp _
      · rw [NomSepAlg.smul_emp]; exact fta_emp_sub _
    | free r' =>
      have hx : (π • x.pool).lk.val m = some (π • (R, LockE.free r')) := by
        show (π • x.pool.lk).val m = _
        rw [FMap.smul_val_fixed (hfixL m hm), he]; rfl
      have hθ : (θ • σr).lk.val m = some (π • (R, LockE.free r')) := by
        have h := htbl.lk m
        rw [hx] at h
        refine h.trans ?_
        simp [Prod.smul_mk, LockE.smul_free, LockE.isHeld]
      refine ⟨r', emp, .lock m, ?_, Or.inl rfl, Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hθ),
        ?_, fun k h => ⟨by cases h; rfl, by cases h; exact ⟨R, r', he⟩⟩⟩
      · rw [Cfg.part_lock_of he]; exact join_emp _
      · rw [Cfg.part_lock_of hθ]; exact fta_sub_refl _
  | ent a =>
    have ha : a ∈ x.pool.th.dom := Cfg.ent_mem_slots.1 hi
    obtain ⟨⟨Q, e⟩, he⟩ := Option.ne_none_iff_exists'.1 ((x.pool.th.hdom a).1 ha)
    cases e with
    | running =>
      refine ⟨emp, emp, .env, ?_, Or.inl rfl, henv, ?_, fun k h => by cases h⟩
      · rw [Cfg.part_ent_of he]; exact join_emp _
      · rw [NomSepAlg.smul_emp]; exact fta_emp_sub _
    | stopped p =>
      have hx : (π • x.pool).th.val a = some (π • (Q, ThrE.stopped p)) := by
        show (π • x.pool.th).val a = _
        rw [FMap.smul_val_fixed (hfixT a ha), he]; rfl
      have hxd : a ∈ (π • x.pool).th.dom := FMap.mem_dom_of_eq_some hx
      by_cases hc : a ∈ x.priv ∨ a ∈ σl.th.dom
      · have hθ : (θ • σr).th.val a = some (π • (Q, ThrE.stopped p)) := by
          have h := htbl.th a
          rw [ite_eq_left hxd, ite_eq_left hc, hx] at h
          exact h
        refine ⟨p, emp, .ent a, ?_, Or.inl rfl, Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some hθ),
          ?_, fun k h => by cases h⟩
        · rw [Cfg.part_ent_of he]; exact join_emp _
        · rw [Cfg.part_ent_of hθ]; exact fta_sub_refl _
      · have hfa : a ∈ x.pool.th.dom.filter fun a => a ∉ x.priv ∧ a ∉ σl.th.dom :=
          Finset.mem_filter.2 ⟨ha, fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
        have hpa := sub_of_slot hph hfa
        simp only [he, Option.map_some, Option.getD_some] at hpa
        refine ⟨p, emp, .env, ?_, Or.inl rfl, henv, ?_, fun k h => by cases h⟩
        · rw [Cfg.part_ent_of he]; exact join_emp _
        · exact ((fta_sub_smul π hpa).trans (Sub.of_join_right hrest')).trans hrestSub

theorem proof_fta_fix_own {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hρ : ρ.pool ≠ FMap.empty) {n : 𝔸} (hn : n ∈ x.pool.lk.dom ∪ x.pool.th.dom) :
    bdPerm pre n = n := by
  obtain ⟨-, hI⟩ := hat.ftb_inv hρ
  have hTsupp := Tbl.supports_iff.1 (Cfg.supports_iff.1 hI.seenPool).1
  refine hat.proph.fix ?_ (Finset.disjoint_left.1 hI.ownWait hn)
  rcases Finset.mem_union.1 hn with h | h
  · exact FMap.dom_subset_of_supports hTsupp.1 h
  · exact FMap.dom_subset_of_supports hTsupp.2 h

theorem proof_fta_cellFree_prod {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {ρ : Cfg 𝔸 S W Fml Y} {ga zr : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hρ : ρ.pool ≠ FMap.empty) (hz : FitsAt sem σr ga zr) {ℓ : 𝔸} {R : Fml} {r : Part 𝔸 W Fml}
    (hl : σr.lk.val ℓ = some (R, .free r)) (hn : bdPerm pre (θ ℓ) = θ ℓ)
    (hpk : θ ℓ ∉ x.park.2.2.1.dom) :
    CellFree (θ ℓ) x.prod := by
  obtain ⟨-, hI⟩ := hat.ftb_inv hρ
  have hzθ := FitsAt.smul hsem θ hz
  have hcz : CellFree (θ ℓ) (θ • zr) := by
    intro c hc
    have ha := hzθ.agree.cells (θ ℓ)
    have hlθ : (θ • σr).lk.val (θ ℓ) = some (θ • (R, LockE.free r)) := FMap.smul_val_of_some θ hl
    show c.held = false
    rw [hc] at ha
    change some c = ((θ • σr).lk.val (θ ℓ)).map _ at ha
    rw [hlθ] at ha
    obtain rfl := Option.some.inj ha
    rfl
  have hpark : CellFree (θ ℓ) x.park := by
    intro c hc
    exact absurd (FMap.mem_dom_of_eq_some hc) hpk
  refine CellFree.bigJoin hI.prodOk fun i hi => ?_
  obtain ⟨q₁, q₂, j, hj, hq₂, hjs, hsub, -⟩ := proof_fta_slots hat hρ i hi
  have h1 : CellFree (θ ℓ) q₁ :=
    fta_cellFree_smul hn (CellFree.of_sub (hsub.trans (sub_of_slot hzθ.prod hjs)) hcz)
  have h2 : CellFree (θ ℓ) q₂ := by
    rcases hq₂ with rfl | rfl
    · exact CellFree.emp _
    · exact hpark
  exact CellFree.join hj h1 h2

end

end SSA.Vf590ad4c.SC.Pool
