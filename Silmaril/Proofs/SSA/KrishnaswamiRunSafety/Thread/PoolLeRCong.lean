module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolCong.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolInvBack.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRCong.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
theorem proof_stuck_of_until {E : Env 𝔸 W Fml Y}
    {R Sw : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}
    (h : (sys M sem E).Until (sys M sem E) R Sw)
    (hdead : ∀ u v, R u v → (sys M sem E).Dead u → u.2.1.pool.dom ≠ ∅ →
      v.2.2 = u.2.2 ∧ v.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v)
    (hSw : ∀ u v, Sw u v → ∀ q', StuckAt M sem E u.1 u.2.1 u.2.2 q' →
      StuckAt M sem E v.1 v.2.1 v.2.2 q')
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hR : R u v) {q' : E.Q}
    (hs : StuckAt M sem E u.1 u.2.1 u.2.2 q') : StuckAt M sem E v.1 v.2.1 v.2.2 q' := by
  obtain ⟨D', σ', hr, hne, hd⟩ := hs
  rcases h.reach hR hr with ⟨⟨D₂, σ₂, q₂⟩, hv, hR'⟩ | ⟨u₁, v₁, hv₁, hsw, hr₁⟩
  · obtain ⟨e, hne₂, hd₂⟩ := hdead _ _ hR' hd hne
    obtain rfl : q₂ = q' := e
    exact ⟨D₂, σ₂, hv, hne₂, hd₂⟩
  · obtain ⟨D₃, σ₃, hr₃, hne₃, hd₃⟩ := hSw _ _ hsw q' ⟨D', σ', hr₁, hne, hd⟩
    exact ⟨D₃, σ₃, hv₁.trans hr₃, hne₃, hd₃⟩

section SyncRev

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y}

theorem SyncM.proof_symm {g : Part 𝔸 W Fml} (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g) :
    SyncM M sem d' d t Qt D σ₀ σ' σ g :=
  ⟨hS.shadow, hS.right, hS.left⟩

variable {E : Env 𝔸 W Fml Y}

theorem SyncM.proof_dead (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) {q : E.Q}
    (hS : SyncM M sem d d' t Qt D σ₀ σ σ' (E.part q))
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p))
    (hd : (sys M sem E).Dead (D, σ, q)) : (sys M sem E).Dead (D, σ', q) := by
  refine ⟨fun hb => hd.1 (hS.proof_symm.atBot hnt hb), ?_⟩
  rintro u' (hs | ⟨acc, hm⟩)
  · cases hs with
    | @mk _ _ σ₁ _ s B N z hF hst hdj =>
      obtain ⟨σ₀₁, σ₁', hst', -⟩ :=
        hS.proof_symm.step hQt hnt hst (hdj.mono_right Finset.subset_union_left)
      exact hd.2 _ (Or.inl (EStep.mk (hS.left.fitsAt (hS.right.fitsAt_iff.1 hF)) hst' hdj))
  · cases hm with
    | @mk _ _ σ₁ _ q' B N l z hF hmE hmv hfit hdj =>
      obtain ⟨σ₀₁, σ₁', hm', hS', -⟩ := hS.proof_symm.move hQt hmv hfit
      exact hd.2 _ (Or.inr ⟨acc, EMove.mk (hS.left.fitsAt (hS.right.fitsAt_iff.1 hF)) hmE hm'
        (hS'.right.fits_iff.2 (hS'.left.fits_iff.1 hfit)) hdj⟩)

variable [MulAction (FinPerm 𝔸) E.Q]

theorem SyncM.proof_stuck_none (hW : NomSepAlg.W1 𝔸 W) {q : E.Q}
    (hS : SyncM M sem d d' t (fun _ => ∅) D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (htD : t ∈ D) {q' : E.Q} (hs : StuckAt M sem E D σ q q') : StuckAt M sem E D σ' q q' :=
  proof_stuck_of_until (u := (D, σ, q)) (v := (D, σ', q))
    (sync_untilM (M := M) (sem := sem) (E := E) (d := d) (d' := d') (t := t)
      (Qt := fun _ => ∅) (Sp := fun _ => ∅) (J := fun _ => True) hW (fun _ _ _ => subset_rfl)
      (fun _ _ _ _ => trivial))
    (by
      rintro _ _ ⟨hS, -, -, -, hb, -⟩ hd hne
      exact ⟨rfl, by rw [hS.right.pool.dom_eq, ← hS.left.pool.dom_eq]; exact hne,
        hS.proof_dead (fun _ _ _ => subset_rfl) (fun z p e => hb.2 ⟨z, p, e⟩) hd⟩)
    (by
      rintro _ _ ⟨hS, -, -, -, hb, -⟩
      obtain ⟨z, p, e⟩ := hb.1 trivial
      exact (hS.no_inr e).2.elim)
    (SyncStM.mk hS hK htD (fun _ => stopOk_empty _)
      (iff_of_false id fun ⟨z, p, e⟩ => (hS.no_inr e).2) trivial) hs

theorem SyncM.proof_stuck_switch (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hle : ∀ D z p, (z, p) ∈ Qt D → LeR M sem Sp D (d z) (d' z) p) {q : E.Q}
    (hS : SyncM M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (hK' : Known E D σ' q) (hG' : Sound M sem E (D, σ', q))
    (hSp : StopOk sem Sp (σ.tok.val t)) {z : Z} {p : Part 𝔸 W Fml}
    (ht : σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)) {q' : E.Q}
    (hs : StuckAt M sem E D σ q q') : StuckAt M sem E D σ' q q' := by
  have hz := hle D z p (hS.no_inr ht).2
  -- the thread in the two pools
  obtain ⟨c, hc, hbc⟩ := hS.left.thr ht
  obtain rfl : c = d z := by
    rw [show c = Tree.bind (Tree.ret (Sum.inr z)) (Sum.elim Tree.ret d) from hbc, Tree.ret_bind]
    rfl
  obtain ⟨c', hc', hbc'⟩ := hS.right.thr ht
  obtain rfl : c' = d' z := by
    rw [show c' = Tree.bind (Tree.ret (Sum.inr z)) (Sum.elim Tree.ret d') from hbc', Tree.ret_bind]
    rfl
  have htD : t ∈ D := (Cfg.supports_thr hK.pool hc).1
  -- the pool before the continuations, with `d z` on the left for `t`
  have hl : PRel (Bnd d) InlRel
      (σ₀.setThr t (Tree.bind (d z) fun y => Tree.ret (Sum.inl y)) p) σ := by
    have := hS.left.setThr t (c := Tree.bind (d z) fun y => Tree.ret (Sum.inl y))
      (c' := d z) (by
        show d z = Tree.bind (Tree.bind (d z) fun y => Tree.ret (Sum.inl y))
          (Sum.elim Tree.ret d)
        rw [Tree.bind_assoc]
        simp only [Tree.ret_bind, Sum.elim_inl]
        exact (Tree.bind_ret _).symm) p
    rwa [Cfg.setThr_self hc] at this
  have hr : PRel (Bnd d') InlRel
      (σ₀.setThr t (Tree.bind (d z) fun y => Tree.ret (Sum.inl y)) p) (σ'.setThr t (d z) p) := by
    refine hS.right.setThr t ?_ p
    show d z = Tree.bind (Tree.bind (d z) fun y => Tree.ret (Sum.inl y)) (Sum.elim Tree.ret d')
    rw [Tree.bind_assoc]
    simp only [Tree.ret_bind, Sum.elim_inl]
    exact (Tree.bind_ret _).symm
  have hfit₀ : Fits sem (σ₀.setThr t (Tree.bind (d z) fun y => Tree.ret (Sum.inl y)) p)
      (E.part q) := hl.fits_iff.1 (hS.left.fits_iff.2 hS.shadow.fits)
  have hS₁ : SyncM M sem d d' t (fun _ => ∅) D
      (σ₀.setThr t (Tree.bind (d z) fun y => Tree.ret (Sum.inl y)) p) σ (σ'.setThr t (d z) p)
      (E.part q) := by
    refine ⟨⟨hfit₀, fun s a p₁ hs => ?_⟩, hl, hr⟩
    by_cases hst : s = t
    · subst hst
      rw [show (σ₀.setThr s (Tree.bind (d z) fun y => Tree.ret (Sum.inl y)) p).pool.val s =
        some (Tree.bind (d z) fun y => Tree.ret (Sum.inl y), p) from
        FMap.val_insert_self _ _ _] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact Or.inl ⟨d z, rfl⟩
    · rw [show (σ₀.setThr t (Tree.bind (d z) fun y => Tree.ret (Sum.inl y)) p).pool.val s =
        σ₀.pool.val s from FMap.val_insert_of_ne _ hst _] at hs
      exact (hS.shadow.safe s a p₁ hs).imp id fun h =>
        h.conseq (fun _ _ he z hz => (hst (he z hz).1).elim) (fun _ => subset_rfl)
  -- `σ` is stuck where the pool with `d z` for `t`, which goes on with `d'`, is
  have h1 : StuckAt M sem E D (σ'.setThr t (d z) p) q q' := hS₁.proof_stuck_none hW hK htD hs
  -- that pool has the invariant, back along the order
  have ht₁ : (σ'.setThr t (d z) p).pool.val t = some (d z, p) := FMap.val_insert_self _ _ _
  have hK₁ : Known E D (σ'.setThr t (d z) p) q := hK'.setThr hc' hz.valid.sup
  have hback : (σ'.setThr t (d z) p).setThr t (d' z) p = σ' := by
    rw [Cfg.setThr_setThr, Cfg.setThr_self hc']
  have hSp₁ : StopOk sem Sp ((σ'.setThr t (d z) p).tok.val t) := by
    have e : (σ'.setThr t (d z) p).tok.val t = σ.tok.val t := by
      show σ'.tok.val t = σ.tok.val t
      rw [hS.right.tok, hS.left.tok]
    rw [e]
    exact hSp
  have hG₂ : Sound M sem E (D, (σ'.setThr t (d z) p).setThr t (d' z) p, q) := by
    rw [hback]
    exact hG'
  have hG₁ : Sound M sem E (D, σ'.setThr t (d z) p, q) :=
    hz.shows.sound_back hW hM hE hI hsem (Finset.Subset.refl _) hz.valid ht₁ hK₁
      (hr.fits_iff.2 hfit₀) hSp₁ hG₂
  -- (P3) for the fifth clause
  have h2 := hz.shows.replace_stuck hW hM hE hI hsem hz.valid'.sup hz.stuck
    (Finset.Subset.refl _) ht₁ hK₁ hG₁ hG₂ hSp₁ q' h1
  rwa [hback] at h2

theorem SyncM.proof_stuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂)
    (hle : ∀ D z p, (z, p) ∈ Qt D → LeR M sem Sp D (d z) (d' z) p) {q : E.Q}
    (hS : SyncM M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (hK' : Known E D σ' q) (htD : t ∈ D) (hG' : Sound M sem E (D, σ', q))
    (hSp : StopOk sem Sp (σ.tok.val t)) {q' : E.Q} (hs : StuckAt M sem E D σ q q') :
    StuckAt M sem E D σ' q q' := by
  by_cases hsw : ∃ z p, σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)
  · obtain ⟨z, p, e⟩ := hsw
    exact hS.proof_stuck_switch hW hM hE hI hsem hle hK hK' hG' hSp e hs
  · obtain ⟨Df, σf, hr, hne, hd⟩ := hs
    have hU := sync_untilM (M := M) (sem := sem) (E := E) (d := d) (d' := d') (t := t)
      (Qt := Qt) (Sp := Sp) (J := fun _ => True) hW hQt (fun _ _ _ _ => trivial)
    rcases hU.reach (SyncStM.mk hS hK htD (fun _ => hSp) (iff_of_false id hsw) trivial) hr with
      ⟨⟨D₂, σ₂, q₂⟩, hv, hR'⟩ | ⟨u₁, v₁, hv₁, hsw', hr₁⟩
    · cases hR' with
      | mk hS₁ _ _ _ hb _ =>
        exact ⟨_, _, hv, by rw [hS₁.right.pool.dom_eq, ← hS₁.left.pool.dom_eq]; exact hne,
          hS₁.proof_dead hQt (fun z p e => hb.2 ⟨z, p, e⟩) hd⟩
    · cases hsw' with
      | mk hS₁ hK₁ htD₁ hSp₁ hb _ =>
        obtain ⟨z, p, e⟩ := hb.1 trivial
        obtain ⟨c, hc, -⟩ := hS₁.left.thr e
        obtain ⟨D₃, σ₃, hr₃, hne₃, hd₃⟩ := hS₁.proof_stuck_switch hW hM hE hI hsem hle hK₁
          (Known.reach hW hv₁ hK') (hG'.reach hv₁) (hSp₁ (FMap.mem_dom_of_eq_some hc)) e
          ⟨Df, σf, hr₁, hne, hd⟩
        exact ⟨D₃, σ₃, hv₁.trans hr₃, hne₃, hd₃⟩

theorem SyncM.proof_poolLeR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂)
    (hle : ∀ D z p, (z, p) ∈ Qt D → LeR M sem Sp D (d z) (d' z) p) {q : E.Q}
    (hS : SyncM M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (hK' : Known E D σ' q) (htD : t ∈ D) (hG : Sound M sem E (D, σ, q))
    (hG' : Sound M sem E (D, σ', q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    PoolLeR M sem E D σ σ' q :=
  ⟨hS.poolLe hW hM hE hI hsem hQt
      (fun D z p h => ⟨(hle D z p h).shows, (hle D z p h).valid'.sup⟩) hK htD hG hSp,
    fun _ hs => hS.proof_stuck hW hM hE hI hsem hQt hle hK hK' htD hG' hSp hs⟩

end SyncRev

theorem SyncM.proof_one {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)}
    {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {p g : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hc : M.SafeDRev sem Q Sp D c p) {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    (hSp : StopOk sem Sp o)
    (hF : Fits sem (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o) g) :
    SyncM M sem d d' t
      (fun D' => {e | D ⊆ D' ∧
        Supports (↑D' : Set 𝔸) (Tree.ret e.1 : Tree (thrSigF 𝔸 Fml S).R Z) ∧
        (Sum.inr e.1, e.2) ∈ Q D'})
      D (Cfg.one T t c p o) (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o)
      (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d')) p o) g := by
  have hl : PRel (Bnd d) InlRel (Cfg.one T t c p o)
      (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o) :=
    ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩
  have hr : PRel (Bnd d') InlRel (Cfg.one T t c p o)
      (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d')) p o) :=
    ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩
  refine ⟨⟨hl.fits_iff.1 hF, fun s a p₁ hsa => Or.inr ?_⟩, hl, hr⟩
  by_cases hst : s = t
  · subst hst
    rw [show (Cfg.one T s c p o : Cfg 𝔸 S W Fml (Y ⊕ Z)).pool.val s = some (c, p) from
      FMap.val_single_self _ _] at hsa
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsa)
    have hret : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
        (fun x : Y ⊕ Z => (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z))) :=
      fun π _ x => Tree.smul_ret π x
    have key : M.SafeDRev sem (syncPost s (fun D' => {e : Z × Part 𝔸 W Fml | D ⊆ D' ∧
        Supports (↑D' : Set 𝔸) (Tree.ret e.1 : Tree (thrSigF 𝔸 Fml S).R Z) ∧
        (Sum.inr e.1, e.2) ∈ Q D'}) s) Sp D (Tree.bind c fun x => Tree.ret x) p :=
      Machine.SafeDRev.bind hret (Finset.empty_subset D) hc
        fun D' x p' hD hsup hx => Machine.safeD_retRev hsup (fun z hz => by
          obtain rfl : x = Sum.inr z := hz
          exact ⟨rfl, hD, Machine.supports_ret_inr.1 hsup, hx⟩)
    rw [Tree.bind_ret] at key
    exact key.conseq (fun _ => subset_rfl) fun D₁ p₂ hp₂ =>
      StopOk.stopPost (σ := Cfg.one T s c p o) (t := s)
        (by rw [show (Cfg.one T s c p o : Cfg 𝔸 S W Fml (Y ⊕ Z)).tok.val s = o from
          tokOne_val_self s o]; exact hSp) D₁ hp₂
  · rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml (Y ⊕ Z)).pool.val s = none from
      FMap.val_single_of_ne hst _] at hsa
    cases hsa

theorem LeR.proof_bind_elim (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : M.SafeDRev sem Q Sp D c p)
    (hle : ∀ D' z p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (Sum.inr z, p') ∈ Q D' → LeR M sem Sp D' (d z) (d' z) p') :
    LeR M sem Sp D (Tree.bind c (Sum.elim Tree.ret d)) (Tree.bind c (Sum.elim Tree.ret d')) p := by
  have hret : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (fun y : Y => (Tree.ret y : Tree (thrSigF 𝔸 Fml S).R Y)) :=
    fun π _ y => Tree.smul_ret π y
  -- the two sides, by the rule of sequencing for validity on runs
  have valid : ∀ e : Z → Tree (thrSigF 𝔸 Fml S).R Y, FunSupports (↑sd : Set 𝔸) e →
      (∀ D' z p', D ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
        (Sum.inr z, p') ∈ Q D' → ValidRuns M sem (fun _ => Set.univ) Sp D' (e z) p') →
      ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind c (Sum.elim Tree.ret e)) p := by
    intro e he hk
    have hsup : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret e) := by
      have := hret.sumElim he
      rwa [Finset.coe_empty, Set.empty_union] at this
    refine ValidRuns.bind hW hM hE hI hsem hsup hsd (hc.validRuns hQ hSpm)
      fun D' x p' hD hx hm => ?_
    cases x with
    | inl y => exact ValidRuns.ret (Machine.supports_ret_inl.1 hx) fun _ _ => trivial
    | inr z => exact hk D' z p' hD (Machine.supports_ret_inr.1 hx) hm
  have hv := valid d hd fun D' z p' hD hx hm => (hle D' z p' hD hx hm).valid
  have hv' := valid d' hd' fun D' z p' hD hx hm => (hle D' z p' hD hx hm).valid'
  -- the two pools of one thread, beside each environment
  have key : ∀ (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (D₀ : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₀ → Start E D₀ T t p o q → StopOk sem Sp o →
      Fits sem (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o) (E.part q) →
      PoolLeR M sem E D₀ (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o)
        (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d')) p o) q := by
    intro E _ D₀ q t T o hD₀ hK hSp hF
    refine SyncM.proof_poolLeR hW hM hE hI hsem ?_ ?_
      (SyncM.proof_one (hc.weaken hD₀ hQ hSpm) hSp hF)
      (hK.known (hv.sup.mono (Finset.coe_subset.2 hD₀)))
      (hK.known (hv'.sup.mono (Finset.coe_subset.2 hD₀))) hK.id
      (hv.valid hW hD₀ hK hSp hF).sound (hv'.valid hW hD₀ hK hSp (fits_one_iff.1 hF)).sound
      (by rw [show (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o :
        Cfg 𝔸 S W Fml Y).tok.val t = o from tokOne_val_self t o]; exact hSp)
    · rintro D₁ D₂ h e ⟨hD, hx, hm⟩
      exact ⟨hD.trans h, supports_mono h hx, hQ D₁ D₂ h hm⟩
    · rintro D' z p' ⟨hD, hx, hm⟩
      exact hle D' z p' (hD₀.trans hD) hx hm
  exact ⟨hv, hv', showsLeS_iff.2 fun E _ D₀ q t T o hD₀ hK hSp hF =>
      (key E D₀ q t T o hD₀ hK hSp hF).le,
    fun E _ D₀ q t T o hD₀ hK hSp hF => (key E D₀ q t T o hD₀ hK hSp hF).stuck⟩

theorem LeR.proof_bind_right (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R Z} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : M.SafeDRev sem Q Sp D c p)
    (hle : ∀ D' z p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (z, p') ∈ Q D' → LeR M sem Sp D' (d z) (d' z) p') :
    LeR M sem Sp D (Tree.bind c d) (Tree.bind c d') p := by
  have hinr : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (fun z : Z => (Tree.ret (Sum.inr z) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z))) :=
    fun π _ z => by rw [Tree.smul_ret, Sum.smul_inr]
  have hc₀ : M.SafeDRev sem (fun D' => {e : (Y ⊕ Z) × Part 𝔸 W Fml | ∃ z, e.1 = Sum.inr z ∧
      (z, e.2) ∈ Q D'}) Sp D (Tree.bind c fun z => Tree.ret (Sum.inr z)) p :=
    Machine.SafeDRev.bind hinr (Finset.empty_subset D) hc fun D' z p' _ hx hm =>
      Machine.safeD_retRev (Machine.supports_ret_inr.2 hx) ⟨z, rfl, hm⟩
  have key := LeR.proof_bind_elim hW hM hE hI hsem (Q := fun D' => {e : (Y ⊕ Z) × Part 𝔸 W Fml |
      ∃ z, e.1 = Sum.inr z ∧ (z, e.2) ∈ Q D'})
    (fun D₁ D₂ h e ⟨z, ez, hm⟩ => ⟨z, ez, hQ D₁ D₂ h hm⟩) hSpm hd hd' hsd hc₀
    (fun D' z p' hD hx ⟨z', ez, hm⟩ => by
      obtain rfl : z = z' := Sum.inr.inj ez
      exact hle D' z p' hD hx hm)
  have e : ∀ e : Z → Tree (thrSigF 𝔸 Fml S).R Y,
      Tree.bind (Tree.bind c fun z => Tree.ret (Sum.inr z)) (Sum.elim Tree.ret e) =
        Tree.bind c e := by
    intro e
    rw [Tree.bind_assoc]
    simp only [Tree.ret_bind, Sum.elim_inr]
  rwa [e d, e d'] at key

theorem LeR.proof_node (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {a : (thrSigF 𝔸 Fml S).Act}
    {κ κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set ((thrSigF 𝔸 Fml S).R a × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {sd : Finset 𝔸}
    (hκ : FunSupports (↑sd : Set 𝔸) κ) (hκ' : FunSupports (↑sd : Set 𝔸) κ') (hsd : sd ⊆ D)
    (ha : M.SafeDRev sem Q Sp D (Tree.op a) p)
    (hle : ∀ D' r p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret r : Tree (thrSigF 𝔸 Fml S).R ((thrSigF 𝔸 Fml S).R a)) →
      (r, p') ∈ Q D' → LeR M sem Sp D' (κ r) (κ' r) p') :
    LeR M sem Sp D (Tree.node a κ) (Tree.node a κ') p := by
  have e : ∀ e : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y,
      Tree.bind (Tree.op a) e = Tree.node a e := by
    intro e
    rw [Tree.op, Tree.bind_node]
    simp only [Tree.ret_bind]
  have key := LeR.proof_bind_right hW hM hE hI hsem hQ hSpm hκ hκ' hsd ha hle
  rwa [e κ, e κ'] at key

end Pool

end SSA
