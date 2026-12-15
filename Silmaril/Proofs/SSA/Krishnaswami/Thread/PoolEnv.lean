module

public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolEnv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

theorem proof_fitsAt_one_iff {sem : Fml → Set (Part 𝔸 W Fml)} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p g z : Part 𝔸 W Fml} {o : Option Fml} :
    FitsAt sem (Cfg.one T t c p o) g z ↔ FitsAt sem (Cfg.one T t c' p o) g z := by
  have key : ∀ c c' : Tree (thrSigF 𝔸 Fml S).R X,
      FitsAt sem (Cfg.one T t c p o) g z → FitsAt sem (Cfg.one T t c' p o) g z := by
    intro c c' h
    have hs : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X).slots = (Cfg.one T t c p o).slots := rfl
    have hp : (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X).part g = (Cfg.one T t c p o).part g := by
      funext i
      cases i with
      | thr a =>
        by_cases ha : a = t
        · subst ha
          simp [Cfg.part, Cfg.one]
        · simp [Cfg.part, Cfg.one, FMap.val_single_of_ne ha]
      | _ => rfl
    exact ⟨by rw [hs, hp]; exact h.prod, h.agree, h.good, h.out⟩
  exact ⟨key c c', key c' c⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

namespace Env.Named

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G G' : Finset 𝔸}

theorem proof_mono (hN : E.Named G) (hG : G ⊆ G') : E.Named G' where
  part π hπ := hN.part π fun a ha => hπ a (hG ha)
  move π hπ := hN.move π fun a ha => hπ a (hG ha)
  known := hN.known
  made s q B N l acc q' hs := hN.made s q B N l acc q' (hG.trans hs)
  fresh := hN.fresh

end Env.Named

section KnownLemmas

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D D' : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {T : Tbl 𝔸 W Fml} {t : 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {o : Option Fml}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem proof_supports_tokOne {s : Set 𝔸} {t : 𝔸} {o : Option Fml} (ht : t ∈ s)
    (ho : ∀ Q, o = some Q → Supports s Q) : Supports s (tokOne t o) := by
  cases o with
  | none => exact FMap.supports_empty
  | some Q => exact FMap.supports_single ht (ho Q rfl)

theorem Start.proof_known (h : Start E D T t p o q) (hc : Supports (↑D : Set 𝔸) c) :
    Known E D (Cfg.one T t c p o) q :=
  ⟨h.env, Cfg.supports_iff.2 ⟨h.tbl,
    FMap.supports_single (Finset.mem_coe.2 h.id) (supports_pair hc (supports_iff_supp.2 h.part)),
    FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
    proof_supports_tokOne (Finset.mem_coe.2 h.id) fun Q hQ => supports_iff_supp.2 (h.tok Q hQ)⟩,
    h.state⟩

theorem Known.proof_start (h : Known E D (Cfg.one T t c p o) q) : Start E D T t p o q := by
  obtain ⟨h1, -, h3⟩ := Cfg.supports_thr h.pool
    (show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val t = some (c, p) from
      FMap.val_single_self _ _)
  refine ⟨h.env, h1, Cfg.supports_tbl h.pool, h3, fun Q hQ => ?_, h.state⟩
  subst hQ
  exact (Cfg.supports_tok h.pool (show (Cfg.one T t c p (some Q) : Cfg 𝔸 S W Fml X).tok.val t
    = some Q from FMap.val_single_self _ _)).2

end KnownLemmas

section Order

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
variable {sem} in
theorem StopOk.proof_stopPost {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    (h : StopOk sem Sp (σ.tok.val t)) (D : Finset 𝔸) : Sp D ⊆ σ.stopPost sem t D := by
  intro x hx
  cases ho : σ.tok.val t with
  | none =>
    rw [ho] at h
    rw [h D] at hx
    exact hx.elim
  | some Q =>
    rw [ho] at h
    exact ⟨Q, ho, h D hx⟩

end Order

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_fits_one_iff {T : Tbl 𝔸 W Fml} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p g : Part 𝔸 W Fml} {o : Option Fml} :
    Fits sem (Cfg.one T t c p o) g ↔ Fits sem (Cfg.one T t c' p o) g :=
  ⟨fun ⟨z, h⟩ => ⟨z, proof_fitsAt_one_iff.1 h⟩, fun ⟨z, h⟩ => ⟨z, proof_fitsAt_one_iff.1 h⟩⟩

namespace ShowsLeS

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_trans (h : ShowsLeS M sem Sp D c c' p) (h' : ShowsLeS M sem Sp D c' c'' p) :
    ShowsLeS M sem Sp D c c'' p :=
  ⟨fun E _ D₁ q t T o hD hK hS hF σ' q' hs =>
      h'.ends E D₁ q t T o hD hK hS (proof_fits_one_iff.1 hF) σ' q' (h.ends E D₁ q t T o hD hK hS hF σ' q' hs),
    fun E _ D₁ q t T o hD hK hS hF q' hs =>
      h'.covers E D₁ q t T o hD hK hS (proof_fits_one_iff.1 hF) q' (h.covers E D₁ q t T o hD hK hS hF q' hs),
    fun E _ D₁ q t T o hD hK hS hF q' hs =>
      h'.divAt E D₁ q t T o hD hK hS (proof_fits_one_iff.1 hF) q' (h.divAt E D₁ q t T o hD hK hS hF q' hs),
    fun E _ D₁ q t T o hD hK hS hF hs =>
      h'.infs E D₁ q t T o hD hK hS (proof_fits_one_iff.1 hF) (h.infs E D₁ q t T o hD hK hS hF hs)⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem proof_mono {D' : Finset 𝔸} (h : ShowsLeS M sem Sp D c c' p) (hD : D ⊆ D') :
    ShowsLeS M sem Sp D' c c' p :=
  ⟨fun E _ D₁ q t T o hD₁ => h.ends E D₁ q t T o (hD.trans hD₁),
    fun E _ D₁ q t T o hD₁ => h.covers E D₁ q t T o (hD.trans hD₁),
    fun E _ D₁ q t T o hD₁ => h.divAt E D₁ q t T o (hD.trans hD₁),
    fun E _ D₁ q t T o hD₁ => h.infs E D₁ q t T o (hD.trans hD₁)⟩

end ShowsLeS

theorem Good.proof_mono {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}
    (h : Good M sem D σ g) (hD : D ⊆ D') : Good M sem D' σ g :=
  ⟨h.fits, fun t c p ht =>
    (h.safe t c p ht).weaken hD (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ _ hq => hq)⟩

theorem proof_good_one_of_safeD {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₀ D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml}
    (h : M.SafeD sem (fun _ => Set.univ) Sp s₀ c p) (hsD : s₀ ⊆ D) {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {o : Option Fml} (hSp : StopOk sem Sp o) (hF : Fits sem (Cfg.one T t c p o) g) :
    Good M sem D (Cfg.one T t c p o) g := by
  refine ⟨hF, fun s c₁ p₁ hs => ?_⟩
  by_cases hst : s = t
  · subst hst
    rw [show (Cfg.one T s c p o : Cfg 𝔸 S W Fml X).pool.val s = some (c, p) from
      FMap.val_single_self _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    refine h.weaken hsD (fun _ _ _ => Set.Subset.rfl) (fun D₁ _ _ x hq => ?_)
    cases o with
    | none => rw [hSp D₁] at hq; exact hq.elim
    | some Q => exact ⟨Q, FMap.val_single_self _ _, hSp D₁ hq⟩
  · rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val s = none from
      FMap.val_single_of_ne hst _] at hs
    cases hs

theorem SafeRet.proof_good_one {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml}
    (h : SafeRet M sem D c p) {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    (hF : Fits sem (Cfg.one T t c p o) g) : Good M sem D (Cfg.one T t c p o) g := by
  refine ⟨hF, fun s c₁ p₁ hs => ?_⟩
  by_cases hst : s = t
  · subst hst
    rw [show (Cfg.one T s c p o : Cfg 𝔸 S W Fml X).pool.val s = some (c, p) from
      FMap.val_single_self _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact h.weaken (Finset.Subset.refl _) (fun _ _ _ => Set.Subset.rfl)
      (fun _ _ _ _ hq => hq.elim)
  · rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val s = none from
      FMap.val_single_of_ne hst _] at hs
    cases hs

section Along

variable {E : Env 𝔸 W Fml X}

theorem EStep.proof_good {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EStep M sem part s s')
    (hG : Good M sem s.1 s.2.1 (part s.2.2)) : Good M sem s'.1 s'.2.1 (part s'.2.2) := by
  cases h with
  | mk hF hs hd =>
    exact (hG.step hs (hd.mono_right Finset.subset_union_left)).proof_mono Finset.subset_union_left

theorem EMove.proof_good {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EMove sem part mv s s')
    (hG : Good M sem s.1 s.2.1 (part s.2.2)) : Good M sem s'.1 s'.2.1 (part s'.2.2) := by
  cases h with
  | mk hF hm hmv hfit hd =>
    exact (hG.move hmv hfit).proof_mono
      (Finset.subset_union_left.trans Finset.subset_union_left)

theorem Good.proof_reach {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).Reach s s')
    (hG : Good M sem s.1 s.2.1 (E.part s.2.2)) : Good M sem s'.1 s'.2.1 (E.part s'.2.2) := by
  induction h with
  | refl => exact hG
  | tail _ ht ih =>
    rcases ht with hs | ⟨acc, hm⟩
    · exact EStep.proof_good hs ih
    · exact EMove.proof_good hm ih

variable [MulAction (FinPerm 𝔸) E.Q]

theorem Known.proof_step (hW : NomSepAlg.W1 𝔸 W) {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hK : Known E s.1 s.2.1 s.2.2) (h : (sys M sem E).step s s') :
    Known E s'.1 s'.2.1 s'.2.2 := by
  cases h with
  | @mk D σ σ' q t B N z hF hs hd =>
    have hD : D ∪ N ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left
    exact ⟨hK.env.proof_mono (Finset.subset_union_left.trans hD),
      (hs.supports hW hK.pool).mono (Finset.coe_subset.2 hD),
      hK.state.mono (Finset.coe_subset.2 (Finset.subset_union_left.trans hD))⟩

theorem Known.proof_move {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {acc : Bool}
    (hK : Known E s.1 s.2.1 s.2.2) (h : (sys M sem E).move s acc s') :
    Known E s'.1 s'.2.1 s'.2.2 := by
  cases h with
  | @mk D σ σ' q q' B N l z hF hm hmv hfit hd =>
    have hD : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
    obtain ⟨hq', hl⟩ := hK.env.made D q B N l acc q' (Finset.Subset.refl _) hK.state hm
    have hsub : D ∪ B ∪ l.given ⊆ D ∪ N ∪ supp z.1 :=
      Finset.union_subset (Finset.union_subset hD
        ((hK.env.known q B N l acc q' hm).trans
          (Finset.subset_union_right.trans Finset.subset_union_left)))
        ((hmv.given_subset hK.pool).trans hD)
    exact ⟨hK.env.proof_mono hD,
      hmv.supports (hK.pool.mono (Finset.coe_subset.2 hD))
        ((MvLbl.supports_iff.1 hl).trans hsub),
      hq'.mono (Finset.coe_subset.2 hsub)⟩

theorem Known.proof_reach (hW : NomSepAlg.W1 𝔸 W) {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach s s') (hK : Known E s.1 s.2.1 s.2.2) :
    Known E s'.1 s'.2.1 s'.2.2 := by
  induction h with
  | refl => exact hK
  | tail _ ht ih =>
    rcases ht with hs | ⟨acc, hm⟩
    · exact ih.proof_step hW hs
    · exact ih.proof_move hm

end Along

end Pool

end SSA
