module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvLem.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

theorem proof_cfg_ext {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {σ τ : Cfg 𝔸 S W Fml X} (h1 : σ.toTbl = τ.toTbl) (h2 : σ.pool = τ.pool)
    (h3 : σ.tok = τ.tok) (h4 : σ.out = τ.out) (h5 : σ.rest = τ.rest) : σ = τ := by
  obtain ⟨T, pl, tk, o, r⟩ := σ
  obtain ⟨T', pl', tk', o', r'⟩ := τ
  cases h1; cases h2; cases h3; cases h4; cases h5; rfl

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem proof_cfg0_smul (π : FinPerm 𝔸) : π • (cfg0 S X : Cfg 𝔸 S W Fml X) = cfg0 S X := by
  refine proof_cfg_ext ?_ ?_ ?_ ?_ ?_
  · rw [Cfg.smul_toTbl]; exact Tbl.smul_nil π
  · rw [Cfg.smul_pool, FMap.smul_empty]
  · rw [Cfg.smul_tok, FMap.smul_empty]
  · rw [Cfg.smul_out, FMap.smul_empty]
  · show π • (emp : Part 𝔸 W Fml) = emp
    exact NomSepAlg.smul_emp π

end

theorem proof_cfg0_slots {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    : ((cfg0 S X) : Cfg 𝔸 S W Fml X).slots = insert .rest (insert .env ∅) := by
  simp [Cfg.slots, Tbl.nil]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem proof_bigJoin_cfg0 (g : Part 𝔸 W Fml) :
    BigJoin ((cfg0 S X : Cfg 𝔸 S W Fml X).part g) (cfg0 S X : Cfg 𝔸 S W Fml X).slots g := by
  rw [proof_cfg0_slots]
  have h1 : BigJoin ((cfg0 S X : Cfg 𝔸 S W Fml X).part g) (insert Slot.env ∅) g :=
    BigJoin.insert (r := emp) (Finset.notMem_empty _) BigJoin.empty (join_emp g)
  exact BigJoin.insert (r := g) (by simp) h1 (join_comm (join_emp g))

theorem proof_bigJoin_cfg0_eq {g p : Part 𝔸 W Fml}
    (h : BigJoin ((cfg0 S X : Cfg 𝔸 S W Fml X).part g) (cfg0 S X : Cfg 𝔸 S W Fml X).slots p) :
    p = g :=
  BigJoin.func h (proof_bigJoin_cfg0 g)

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

theorem FwdAt.proof_rest_cfg0 {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) {g : Part 𝔸 W Fml} {sn : Finset 𝔸}
    (hx : x = LzSt.start S Y g x.env sn) : r.2.2.1 = cfg0 S Y := by
  have hθ : ∀ ρ : Cfg 𝔸 S W Fml Y, θ • ρ = cfg0 S Y → ρ = cfg0 S Y := by
    intro ρ h
    have := congrArg (fun c => θ⁻¹ • c) h
    simp only [inv_smul_smul] at this
    rw [this, proof_cfg0_smul]
  apply hθ
  have hP := hat.rest
  rw [hx] at hP
  obtain ⟨hpool, htok, hout, r₀, ph, hj1, hj2, hj3⟩ := hP
  have hj1' : Join r₀ (emp : Part 𝔸 W Fml) emp := hj1
  have hr₀ : r₀ = emp := join_func (join_emp r₀) hj1'
  have hph : ph = emp := by
    have hemp : ∀ (P : 𝔸 → Prop) [DecidablePred P],
        ((LzSt.start S Y g x.env sn : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)).pool.th.dom.filter
          P) = ∅ := by
      intro P _; simp [LzSt.start, Tbl.nil]
    rw [hemp] at hj2
    exact BigJoin.func hj2 BigJoin.empty
  rw [hr₀, hph, NomSepAlg.smul_emp] at hj3
  refine proof_cfg_ext ?_ ?_ ?_ ?_ ?_
  · rw [Cfg.smul_toTbl, hat.restTbl, Tbl.smul_nil]
  · rw [hpool]; simp [LzSt.start]
  · rw [htok]; simp [LzSt.start]
  · rw [hout]; simp [LzSt.start]
  · exact join_func hj3 (join_emp _)

theorem proof_fwdAt_start_at {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    (gh : BkGh 𝔸) {D Dl sn : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {σ : Cfg 𝔸 S W Fml Z}
    {g gl : Part 𝔸 W Fml} {o ol : LibSt 𝔸 S W Fml Y E.Q}
    (hG : ∀ a ∈ G, θ a = a)
    (hnames : ∃ s : Finset 𝔸, s ⊆ D ∧ Supports (↑s : Set 𝔸) σr ∧
      Supports (↑s : Set 𝔸) ((cfg0 S Y, g, o) : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s, θ a ∈ Dl)
    (hGD : G ⊆ D) (henv : ol = θ • o) (hR : RoundPool τz (θ • σr) σ)
    (htbl : (θ • σr).toTbl = σ.toTbl) (hgl : gl = (SSA.SC.Pool.Env.liberal M sem E F).part ol)
    (hP : PreStart M sem E G Rs F Dl σ gl (LibSt.noFree ol) sn) (hθg : θ • g = gl)
    (hlib : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) ol.pool ∧ Supports (↑s : Set 𝔸) ol.env ∧
      Disjoint s ol.free)
    (htk : Disjoint (tkn gl) ol.free) (hgf : Disjoint G ol.free)
    (hKl : Known (Env.lazyOf M sem E G Rs F) Dl σ (Sum.inl (LzSt.start S Y gl ol sn)))
    (hK : Known (Env.goOn M sem E F d) D σr (cfg0 S Y, g, o))
    (hfit : Fits sem σ gl) (hfitR : Fits sem σr g) :
    FwdAt M sem E own G Rs F τz d θ [] gh (LzSt.start S Y gl ol sn)
      (D, σr, (cfg0 S Y, g, o)) (Dl, σ, Sum.inl (LzSt.start S Y gl ol sn)) := by
  have hb : bdPerm ([] : List (𝔸 × 𝔸)) = 1 := rfl
  have hsh : (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y gl ol sn : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))) = gl := by
    exact SSA.Ve2a996fe.SC.Pool.LzSt.shown_start gl ol sn
  have h0 : θ • (cfg0 S Y : Cfg 𝔸 S W Fml Y) = cfg0 S Y := proof_cfg0_smul θ
  have hlk : (θ • σr).lk = σ.lk := congrArg Tbl.lk htbl
  have hth : (θ • σr).th = σ.th := congrArg Tbl.th htbl
  have hpd : (θ • σr).pool.dom = σ.pool.dom := by
    ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.pool t]; cases (θ • σr).pool.val t <;> simp
  have hod : (θ • σr).out.dom = σ.out.dom := by
    ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.out t]; cases (θ • σr).out.val t <;> simp
  have hsl : (θ • σr).slots = σ.slots := by
    unfold Cfg.slots; rw [hpd, hod, hlk, hth, hR.tok]
  refine
    { fixG := hG
      names := hnames
      restOut := rfl
      gKnown := hGD
      st := rfl
      env := henv
      round := hR
      proph := ?_
      every := ?_
      rest := ?_
      tbl := ?_
      restTbl := rfl
      dirty := ?_
      dirtyTh := ?_
      heap := ?_
      phase := Or.inl ⟨rfl, gl, sn, rfl, hgl, hP⟩
      libFree := hlib
      tkFree := htk
      gFree := hgf
      knownL := hKl
      knownR := hK
      fitL := by rw [hsh]; exact hfit
      fitR := hfitR }
  · exact ⟨fun b hb => by simp at hb, fun b hb => by simp at hb, List.nodup_nil,
      fun b hb => by simp at hb, fun c hc => by simp [LzSt.start] at hc⟩
  · intro w hw; simp [LzSt.start] at hw
  · show BackPool (bdPerm []) σ _ (θ • cfg0 S Y)
    rw [hb, h0]
    refine ⟨?_, ?_, ?_, ⟨emp, emp, ?_, ?_, ?_⟩⟩
    · simp only [one_smul]; rfl
    · simp only [one_smul]; rfl
    · simp only [one_smul]; rfl
    · exact SepAlg.join_emp _
    · exact BigJoin.empty
    · simp only [one_smul]; exact SepAlg.join_emp _
  · show BackTbl (bdPerm []) ∅ σ _ ((θ • cfg0 S Y).withTbl (θ • σr).toTbl)
    rw [hb]
    have he1 : ((emp : Part 𝔸 W Fml).2.2.1.dom) = ∅ := rfl
    have he2 : ((emp : Part 𝔸 W Fml).2.1.dom) = ∅ := rfl
    refine ⟨fun ℓ => ?_, fun a => ?_⟩
    · simp only [one_smul, Cfg.withTbl, LzSt.start, Tbl.nil, FMap.val_empty, he1,
        Finset.notMem_empty, or_false, ite_false]
      rw [hlk]
    · simp only [one_smul, Cfg.withTbl, LzSt.start, Tbl.nil, FMap.dom_empty, he2,
        Finset.notMem_empty, or_false, ite_false]
      rw [hth]
  · intro ℓ R p h; simp [LzSt.start, Tbl.nil] at h
  · intro a Q p h; simp [LzSt.start, Tbl.nil] at h
  · intro A _ er el her hel h z hj
    simp only at her hel
    rw [hsl] at her
    rw [hsh] at hel
    have hee : er = el := BigJoin.func (her.congr fun i hi => by
      have hi' : slotTblEnv i = true := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hi).1).2
      cases i with
      | thr t => simp [slotTblEnv] at hi'
      | tok t => simp [slotTblEnv] at hi'
      | lock ℓ => simp only [Cfg.part, hlk]
      | ent a => simp only [Cfg.part, hth]
      | out t => simp [slotTblEnv] at hi'
      | rest => simp [slotTblEnv] at hi'
      | env => exact hθg) hel
    exact ⟨z, hee ▸ hj⟩

end

theorem proof_fitsAt_round {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Z : Type u} {Zr : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Z] [Nominal 𝔸 Zr]
    {τz : Zr → Z} {σr : Cfg 𝔸 S W Fml Zr} {σ : Cfg 𝔸 S W Fml Z}
    (hR : RoundPool τz σr σ) (htbl : σr.toTbl = σ.toTbl) {g z : Part 𝔸 W Fml}
    (hz : FitsAt sem σr g z) : FitsAt sem σ g z := by
  have hlk : σr.lk = σ.lk := congrArg Tbl.lk htbl
  have hth : σr.th = σ.th := congrArg Tbl.th htbl
  have hpd : σr.pool.dom = σ.pool.dom := by
    ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.pool t]; cases σr.pool.val t <;> simp
  have hod : σr.out.dom = σ.out.dom := by
    ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.out t]; cases σr.out.val t <;> simp
  have hsl : σr.slots = σ.slots := by
    unfold Cfg.slots; rw [hpd, hod, hlk, hth, hR.tok]
  have hpt : ∀ i, σr.part g i = σ.part g i := by
    intro i
    cases i with
    | thr t => simp only [Cfg.part, hR.pool t]; cases σr.pool.val t <;> rfl
    | tok t => simp only [Cfg.part, Cfg.tokPart, hR.tok]
    | lock ℓ => simp only [Cfg.part, hlk]
    | ent a => simp only [Cfg.part, hth]
    | out t => simp only [Cfg.part, hR.out t]; cases σr.out.val t <;> rfl
    | rest => simp only [Cfg.part, hR.rest]
    | env => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hsl]; exact hz.prod.congr fun i _ => hpt i
  · rw [← htbl]; exact hz.agree
  · rw [← htbl]; exact hz.good
  · rw [← hpd, ← hod]; exact hz.out

theorem proof_shown_start_eq {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
    {Q : Type u} (g : Part 𝔸 W Fml) (q : Q) (sn : Finset 𝔸) :
    (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y g q sn : LzSt 𝔸 S W Fml Y Q)) = g := by
  exact SSA.Ve2a996fe.SC.Pool.LzSt.shown_start g q sn

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

theorem proof_lazy_move_start_env {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Dl sn B : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {e e' : LibSt 𝔸 S W Fml Y E.Q} {acc : Bool}
    {zl : Part 𝔸 W Fml}
    (hbs : BsEnv sem E (e.pool, e.prod, e.env) B B .quiet acc (e'.pool, e'.prod, e'.env))
    (hfr : e'.free = e.free) (hpv : e'.priv = e.priv)
    (hok : ((SSA.SC.Pool.Env.liberal M sem E F).part e').2 = ((SSA.SC.Pool.Env.liberal M sem E F).part e).2)
    (hfit : FitsAt sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part e) zl)
    (hfit' : Fits sem σ ((SSA.SC.Pool.Env.liberal M sem E F).part e'))
    (hd : Disjoint B (Dl ∪ supp (𝔸 := 𝔸) zl.1)) :
    (sys M sem (Env.lazyOf M sem E G Rs F)).move
      (Dl, σ, Sum.inl (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e) e sn)) acc
      (Dl ∪ B ∪ supp (𝔸 := 𝔸) zl.1, σ,
        Sum.inl (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e') e' (sn ∪ B))) := by
  refine EMove.mk (l := (.quiet : MvLbl 𝔸 W Fml Z)) ?_ ?_ ?_ ?_ hd
  · show FitsAt sem σ (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e) e sn)) zl
    rw [proof_shown_start_eq]; exact hfit
  · show (Env.rest M sem (SSA.SC.Pool.Env.liberal M sem E F) G (fun q : LibSt 𝔸 S W Fml Y E.Q => q.free) Rs
      fun x => F x.env).move _ B B .quiet acc _
    refine ⟨Or.inr (Or.inr ⟨.quiet, LRel.quiet, ?_, rfl, rfl, rfl, rfl, ?_, rfl⟩),
      Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, Finset.subset_union_right,
      fun a p h => by cases h⟩
    · exact BsEnv.env (Or.inr ⟨hbs, hfr, hpv⟩) (fun l₀ h => by cases h) hok
        (proof_bigJoin_cfg0 (X := Y) _)
    · show sn ∪ B = sn ∪ B ∪ ∅
      rw [Finset.union_empty]
  · refine Move.quiet ?_
    show (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e') e' (sn ∪ B))).2 =
      (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e) e sn)).2
    rw [proof_shown_start_eq, proof_shown_start_eq]; exact hok
  · show Fits sem σ (SSA.Ve2a996fe.SC.Pool.LzSt.shown (LzSt.start S Y ((SSA.SC.Pool.Env.liberal M sem E F).part e') e' (sn ∪ B)))
    rw [proof_shown_start_eq]; exact hfit'

end

theorem proof_tbl_ext {𝔸 : Type u} [DecidableEq 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml]
    {T T' : Tbl 𝔸 W Fml} (h1 : T.lk = T'.lk) (h2 : T.th = T'.th) : T = T' := by
  obtain ⟨a, b⟩ := T
  obtain ⟨a', b'⟩ := T'
  cases h1; cases h2; rfl

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

theorem FwdAt.proof_tbl_start {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {gh : BkGh 𝔸} {g : Part 𝔸 W Fml} {e : LibSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ [] gh (LzSt.start S Y g e sn) r l) :
    (θ • r.2.1).toTbl = l.2.1.toTbl := by
  obtain ⟨hlk, hth⟩ := hat.tbl
  have hb : bdPerm ([] : List (𝔸 × 𝔸)) = 1 := rfl
  have he1 : ((emp : Part 𝔸 W Fml).2.2.1.dom) = ∅ := rfl
  have he2 : ((emp : Part 𝔸 W Fml).2.1.dom) = ∅ := rfl
  refine proof_tbl_ext (FMap.ext_val (funext fun ℓ => ?_)) (FMap.ext_val (funext fun a => ?_))
  · have := hlk ℓ
    simp only [hb, one_smul, Cfg.withTbl, LzSt.start, Tbl.nil, FMap.val_empty, he1,
      Finset.notMem_empty, or_false, ite_false] at this
    exact this
  · have := hth a
    simp only [hb, one_smul, Cfg.withTbl, LzSt.start, Tbl.nil, FMap.dom_empty, he2,
      Finset.notMem_empty, or_false, ite_false] at this
    exact this

end

end SSA.V15c66f83.SC.Pool
