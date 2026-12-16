module

public import Silmaril.SSA.Krishnaswami.Thread.PoolCong.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSync.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolCong.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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

theorem SyncRev.proof_one {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)}
    {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {p g : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hc : M.SafeDRev sem Q Sp D c p)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind c (Sum.elim Tree.ret d)) p)
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} (hSp : StopOk sem Sp o)
    (hF : Fits sem (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o) g) :
    SyncRev M sem d d' t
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
  refine ⟨⟨hl.fits_iff.1 hF, fun s a p₁ hsa => ?_⟩, hl, hr,
    good_one_of_safeDRev hs (Finset.Subset.refl _) hSp hF⟩
  · by_cases hst : s = t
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

theorem LeSRev.proof_bind_elim (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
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
      (Sum.inr z, p') ∈ Q D' → LeSRev M sem Sp D' (d z) (d' z) p') :
    LeSRev M sem Sp D (Tree.bind c (Sum.elim Tree.ret d)) (Tree.bind c (Sum.elim Tree.ret d')) p := by
  have hret : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (fun y : Y => (Tree.ret y : Tree (thrSigF 𝔸 Fml S).R Y)) :=
    fun π _ y => Tree.smul_ret π y
  have safe : ∀ e : Z → Tree (thrSigF 𝔸 Fml S).R Y, FunSupports (↑sd : Set 𝔸) e →
      (∀ D' z p', D ⊆ D' →
        Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
        (Sum.inr z, p') ∈ Q D' → M.SafeDRev sem (fun _ => Set.univ) Sp D' (e z) p') →
      M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.bind c (Sum.elim Tree.ret e)) p := by
    intro e he hk
    have hsup : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret e) := by
      have := hret.sumElim he
      rwa [Finset.coe_empty, Set.empty_union] at this
    refine Machine.SafeDRev.bind hsup hsd hc fun D' x p' hD hx hm => ?_
    cases x with
    | inl y => exact Machine.safeD_retRev (Machine.supports_ret_inl.1 hx) trivial
    | inr z => exact hk D' z p' hD (Machine.supports_ret_inr.1 hx) hm
  have hs := safe d hd fun D' z p' hD hx hm => (hle D' z p' hD hx hm).safe
  have hs' := safe d' hd' fun D' z p' hD hx hm => (hle D' z p' hD hx hm).safe'
  refine ⟨hs, hs', showsLeS_iff.2 fun E _ D₀ q t T o hD₀ hK hSp hF => ?_⟩
  refine SyncRev.poolLe hW hM hE hI hsem ?_ ?_
    (SyncRev.proof_one (hc.weaken hD₀ hQ hSpm)
      (hs.weaken hD₀ (fun _ _ _ => Set.Subset.rfl) hSpm) hSp hF)
    (hK.known (hs.supports.mono (Finset.coe_subset.2 hD₀))) hK.id
    (by rw [show (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o : Cfg 𝔸 S W Fml Y).tok.val t
      = o from tokOne_val_self t o]; exact hSp)
  · rintro D₁ D₂ h e ⟨hD, hx, hm⟩
    exact ⟨hD.trans h, supports_mono h hx, hQ D₁ D₂ h hm⟩
  · rintro D' z p' ⟨hD, hx, hm⟩
    exact hle D' z p' (hD₀.trans hD) hx hm

theorem LeSRev.proof_bind_right (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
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
      (z, p') ∈ Q D' → LeSRev M sem Sp D' (d z) (d' z) p') :
    LeSRev M sem Sp D (Tree.bind c d) (Tree.bind c d') p := by
  have hinr : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
      (fun z : Z => (Tree.ret (Sum.inr z) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z))) :=
    fun π _ z => by rw [Tree.smul_ret, Sum.smul_inr]
  have hc₀ : M.SafeDRev sem (fun D' => {e : (Y ⊕ Z) × Part 𝔸 W Fml | ∃ z, e.1 = Sum.inr z ∧
      (z, e.2) ∈ Q D'}) Sp D (Tree.bind c fun z => Tree.ret (Sum.inr z)) p :=
    Machine.SafeDRev.bind hinr (Finset.empty_subset D) hc fun D' z p' _ hx hm =>
      Machine.safeD_retRev (Machine.supports_ret_inr.2 hx) ⟨z, rfl, hm⟩
  have key := LeSRev.proof_bind_elim hW hM hE hI hsem (Q := fun D' => {e : (Y ⊕ Z) × Part 𝔸 W Fml |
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

theorem LeSRev.proof_node (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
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
      (r, p') ∈ Q D' → LeSRev M sem Sp D' (κ r) (κ' r) p') :
    LeSRev M sem Sp D (Tree.node a κ) (Tree.node a κ') p := by
  have e : ∀ e : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y,
      Tree.bind (Tree.op a) e = Tree.node a e := by
    intro e
    rw [Tree.op, Tree.bind_node]
    simp only [Tree.ret_bind]
  have key := LeSRev.proof_bind_right hW hM hE hI hsem hQ hSpm hκ hκ' hsd ha hle
  rwa [e κ, e κ'] at key

end Pool

end SSA
