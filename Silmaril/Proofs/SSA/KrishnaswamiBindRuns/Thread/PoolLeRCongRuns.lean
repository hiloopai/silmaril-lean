module

public import Silmaril.SSA.KrishnaswamiBindRuns.Thread.PoolSyncRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRCongRuns.lean
   Revision 952b94c28e596adacb74fd2256af33d816556940. See docs/ssa/ssa-v2/comparisons/run-cong-bind.md. -/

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

theorem SyncC.proof_one (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : ValidRuns M sem Mid Sp D c p)
    (hsup : Supports (↑D : Set 𝔸) (Tree.bind c d))
    (hsup' : Supports (↑D : Set 𝔸) (Tree.bind c d'))
    {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} {q : E.Q} {t : 𝔸}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₀) (hK : Start E D₀ T t p o q)
    (hSp : StopOk sem Sp o) (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q))
    (hG : Sound M sem E (D₀, Cfg.one T t (Tree.bind c d) p o, q)) :
    ∃ (σ₂ : Cfg 𝔸 S W Fml Y) (g₁ : Part 𝔸 W Fml),
      SyncC M sem E d d' Mid Sp t D D₀ D₀ (Cfg.one T t (Tree.bind c d) p o)
        (Cfg.one T t (Tree.bind c d') p o) q (Cfg.one T t c p o)
        (Cfg.one T t (Tree.bind c d) p o) (Cfg.one T t (Tree.bind c d') p o) σ₂ g₁ := by
  have ht : (Cfg.one T t (Tree.bind c d) p o : Cfg 𝔸 S W Fml Y).pool.val t =
      some (Tree.bind c d, p) := FMap.val_single_self _ _
  have hk : (Cfg.one T t (Tree.bind c d) p o : Cfg 𝔸 S W Fml Y).tok.val t = o :=
    tokOne_val_self t o
  obtain ⟨g₁, hside, hfit₁, hrest⟩ := replace_start ht hF
  simp only [hk] at hfit₁ hrest
  have e : ∀ c' : Tree (thrSigF 𝔸 Fml S).R Y,
      (Cfg.one T t (Tree.bind c d) p o).setThr t c' p = Cfg.one T t c' p o := by
    intro c'
    have e₁ : (FMap.single t (Tree.bind c d, p)).insert t (c', p) = FMap.single t (c', p) :=
      FMap.ext_val (funext fun a => by
        by_cases ha : a = t
        · subst ha
          simp
        · simp [ha])
    simp [Cfg.one, Cfg.setThr, e₁]
  have hspL := (hrest (Tree.bind c d)).1
  have hspR := (hrest (Tree.bind c d')).1
  have hFR := (hrest (Tree.bind c d')).2
  rw [e] at hspL hspR hFR
  have hPL : PRel (Cont d) NoRes (Cfg.one T t c p o) (Cfg.one T t (Tree.bind c d) p o) :=
    ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩
  have hPR : PRel (Cont d') NoRes (Cfg.one T t c p o) (Cfg.one T t (Tree.bind c d') p o) :=
    ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩
  have hK₁ : Known E D₀ (Cfg.one T t (Tree.bind c d) p o) q :=
    hK.known (hsup.mono (Finset.coe_subset.2 hD))
  have hσ₂ : Supports (↑D₀ : Set 𝔸)
      ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK₁.pool (Finset.mem_coe.2 hK.id)) (Finset.mem_coe.2 hK.id))
      Tbl.supports_nil
  have hSt : Start (E.resume M sem d fun _ => False) D₀ T t p o
      ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) :=
    hK.resume hW hM hE hI hsem hd (hsd.trans hD) (fun _ _ _ h => h) hσ₂ hside
  have hA := hc.valid hW hD hSt hSp (hPL.fits_iff.1 hfit₁)
  have he : ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil).pool.dom ∪
      ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil).out.dom = ∅ := by
    ext a
    simp [Cfg.one, Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, FMap.dom_erase]
  exact ⟨_, g₁, hD, hPL, hPR,
    JRel.mk hspL hside hF (Finset.Subset.refl _) (by rw [he]; exact Finset.empty_subset _),
    JRel.mk hspR hside hFR (Finset.Subset.refl _) (by rw [he]; exact Finset.empty_subset _),
    hA, hG, hK₁, hK.known (hsup'.mono (Finset.coe_subset.2 hD)), hK.id, fun _ => by
      rw [hk]
      exact hSp⟩

theorem LeR.proof_bind_right_runs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R Z} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : ValidRuns M sem Mid Sp D c p)
    (hle : ∀ D' z r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (z, r) ∈ Mid D' → LeR M sem Sp D' (d z) (d' z) r) :
    LeR M sem Sp D (Tree.bind c d) (Tree.bind c d') p := by
  -- the two sides, by the rule of sequencing for validity on runs
  have hv : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind c d) p :=
    ValidRuns.bind hW hM hE hI hsem hd hsd hc fun D' z r hD hx hm => (hle D' z r hD hx hm).valid
  have hv' : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind c d') p :=
    ValidRuns.bind hW hM hE hI hsem hd' hsd hc fun D' z r hD hx hm =>
      (hle D' z r hD hx hm).valid'
  -- the two pools of one thread, beside each environment
  have key : ∀ (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (D₀ : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₀ → Start E D₀ T t p o q → StopOk sem Sp o →
      Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q) →
      PoolLeR M sem E D₀ (Cfg.one T t (Tree.bind c d) p o)
        (Cfg.one T t (Tree.bind c d') p o) q := by
    intro E _ D₀ q t T o hD₀ hK hSp hF
    obtain ⟨σ₂, g₁, hC⟩ := SyncC.proof_one (d' := d') hW hM hE hI hsem hd hsd hc hv.sup hv'.sup hD₀ hK
      hSp hF (hv.valid hW hD₀ hK hSp hF).sound
    exact hC.poolLeR hW hM hE hI hsem hle
      (hv'.valid hW hD₀ hK hSp (fits_one_iff.1 hF)).sound
  exact ⟨hv, hv', showsLeS_iff.2 fun E _ D₀ q t T o hD₀ hK hSp hF =>
      (key E D₀ q t T o hD₀ hK hSp hF).le,
    fun E _ D₀ q t T o hD₀ hK hSp hF => (key E D₀ q t T o hD₀ hK hSp hF).stuck⟩

theorem LeR.proof_bind_elim_runs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Mid : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : ValidRuns M sem Mid Sp D c p)
    (hle : ∀ D' z r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (Sum.inr z, r) ∈ Mid D' → LeR M sem Sp D' (d z) (d' z) r) :
    LeR M sem Sp D (Tree.bind c (Sum.elim Tree.ret d)) (Tree.bind c (Sum.elim Tree.ret d')) p := by
  have hret : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (fun y : Y => (Tree.ret y : Tree (thrSigF 𝔸 Fml S).R Y)) :=
    fun π _ y => Tree.smul_ret π y
  have hs : ∀ e : Z → Tree (thrSigF 𝔸 Fml S).R Y, FunSupports (↑sd : Set 𝔸) e →
      FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret e) := by
    intro e he
    have := hret.sumElim he
    rwa [Finset.coe_empty, Set.empty_union] at this
  refine LeR.proof_bind_right_runs hW hM hE hI hsem (hs d hd) (hs d' hd') hsd hc fun D' x r hD hx hm => ?_
  cases x with
  | inl y =>
    exact LeR.refl (ValidRuns.ret (Machine.supports_ret_inl.1 hx) fun _ _ => trivial)
  | inr z => exact hle D' z r hD (Machine.supports_ret_inr.1 hx) hm

theorem LeR.proof_node_runs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {a : (thrSigF 𝔸 Fml S).Act}
    {κ κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Mid : Finset 𝔸 → Set ((thrSigF 𝔸 Fml S).R a × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hκ : FunSupports (↑sd : Set 𝔸) κ) (hκ' : FunSupports (↑sd : Set 𝔸) κ') (hsd : sd ⊆ D)
    (ha : ValidRuns M sem Mid Sp D (Tree.op a) p)
    (hle : ∀ D' r p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret r : Tree (thrSigF 𝔸 Fml S).R ((thrSigF 𝔸 Fml S).R a)) →
      (r, p') ∈ Mid D' → LeR M sem Sp D' (κ r) (κ' r) p') :
    LeR M sem Sp D (Tree.node a κ) (Tree.node a κ') p := by
  have e : ∀ e : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y,
      Tree.bind (Tree.op a) e = Tree.node a e := by
    intro e
    rw [Tree.op, Tree.bind_node]
    simp only [Tree.ret_bind]
  have key := LeR.proof_bind_right_runs hW hM hE hI hsem hκ hκ' hsd ha hle
  rwa [e κ, e κ'] at key

end Pool

end SSA
