module

public import Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Defs

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Thread/PoolLeRFrameRuns.lean`
at `8126df13fd7b8f69cf597de1799b8d776816a75c` (17 December 2026).
Silmaril module and namespace adaptation. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/frame-8126df13.md`.
-/

public section

universe u

namespace SSA.Pool.Frame8126df13.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem Start.framed_of_fits (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hpf : Join p f pf) (hK : Start E D₁ T t pf o q)
    (hF : Fits sem (Cfg.one T t c pf o) (E.part q)) :
    ∃ gf, Join (E.part q) f gf ∧ Start (E.framed sem t f) D₁ T t p o (q, some gf) ∧
      Fits sem (Cfg.one T t c p o) ((E.framed sem t f).part (q, some gf)) := by
  have hW' := part_W1 (Fml := Fml) hW
  obtain ⟨z, hF⟩ := hF
  obtain ⟨gf, hgf⟩ := hF.join_of_thr (FMap.val_single_self _ _) hpf
  have hp : supp p ⊆ D₁ := fun a ha => hK.part (by
    rw [hW' _ _ _ hpf]
    exact Finset.mem_union_left _ ha)
  have hf : supp f ⊆ D₁ := fun a ha => hK.part (by
    rw [hW' _ _ _ hpf]
    exact Finset.mem_union_right _ ha)
  have hgf' : supp gf ⊆ D₁ := by
    rw [hW' _ _ _ hgf]
    exact Finset.union_subset (hK.env.supp_part (Finset.Subset.refl _) hK.state) hf
  refine ⟨gf, hgf, ⟨hK.env.framed hW hsem hK.id hf, hK.id, hK.tbl, hp, hK.tok,
    supports_pair hK.state fun π hπ => congrArg some (supports_iff_supp.2 hgf' π hπ)⟩, z, ?_⟩
  rw [← Cfg.one_setThr T t c p pf o] at hF
  exact (fitsAt_thr_iff (FMap.val_single_self _ _) hpf hgf).1 hF

theorem ValidRuns.frSound (hW : NomSepAlg.W1 𝔸 W) {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f gf : Part 𝔸 W Fml}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p) (hD : D ⊆ D₁)
    (hK : Start (E.framed sem t f) D₁ T t p o (q, some gf)) (hSp : StopOk sem (fun _ => ∅) o)
    (hF : Fits sem (Cfg.one T t c p o) ((E.framed sem t f).part (q, some gf))) :
    FrSound M sem E t f D₁ (Cfg.one T t c p o) (q, some gf) := by
  have hval := hv.valid hW hD hK hSp hF
  exact fun v' hr' => ⟨(hval v' hr').1, fun κ r ht => (hval v' hr').2.stop κ r ht⟩

section Reach

variable {E : Env 𝔸 W Fml X} {t : 𝔸} {f : Part 𝔸 W Fml}

theorem frame_reach_runs {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hs : FrSound M sem E t f D (Cfg.one T t c p o) (q, some gf)) (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach (D, Cfg.one T t c pf o, q) u') :
    ∃ v', (sys M sem (E.framed sem t f)).Reach (D, Cfg.one T t c p o, (q, some gf)) v' ∧
      FrRelR M sem E t f u' v' :=
  (frame_sim_of frInv_sound).reach
    (FrRelOf.one (I := fun D σ x _ _ => FrSound M sem E t f D σ x) hs hpf hgf) h

theorem unframe_reach_runs {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hs : FrSound M sem E t f D (Cfg.one T t c p o) (q, some gf)) (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf)
    {v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : (sys M sem (E.framed sem t f)).Reach (D, Cfg.one T t c p o, (q, some gf)) v') :
    ∃ u', (sys M sem E).Reach (D, Cfg.one T t c pf o, q) u' ∧ FrRelR M sem E t f u' v' :=
  (unframe_sim_of frInv_sound).reach (R := fun v u => FrRelR M sem E t f u v)
    (FrRelOf.one (I := fun D σ x _ _ => FrSound M sem E t f D σ x) hs hpf hgf) h

end Reach

theorem ShowsLeS.frame_runs (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post Post' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p)
    (hv' : ValidRuns M sem Post' (fun _ => ∅) D c' p)
    (h : ShowsLeS M sem (fun _ => ∅) D c c' p) (hpf : Join p f pf) :
    ShowsLeS M sem (fun _ => ∅) D c c' pf := by
  have start : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), D ⊆ D₁ → Start E D₁ T t pf o q →
      StopOk sem (fun _ => ∅) o → Fits sem (Cfg.one T t c pf o) (E.part q) →
      ∃ gf, Join (E.part q) f gf ∧ Start (E.framed sem t f) D₁ T t p o (q, some gf) ∧
        Fits sem (Cfg.one T t c p o) ((E.framed sem t f).part (q, some gf)) ∧
        FrSound M sem E t f D₁ (Cfg.one T t c p o) (q, some gf) ∧
        FrSound M sem E t f D₁ (Cfg.one T t c' p o) (q, some gf) := by
    intro E _ D₁ q t T o hD hK hSp hF
    obtain ⟨gf, hgf, hK', hF'⟩ := Start.framed_of_fits hW hsem hpf hK hF
    exact ⟨gf, hgf, hK', hF', ValidRuns.frSound hW hv hD hK' hSp hF',
      ValidRuns.frSound hW hv' hD hK' hSp (fits_one_iff.1 hF')⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ D₁ q t T o hD hK hSp hF σ' q' ⟨hemp, D', hr⟩
    obtain ⟨gf, hgf, hK', hF', hs, hs'⟩ := start E D₁ q t T o hD hK hSp hF
    obtain ⟨⟨D₁', σ₁, q₁⟩, hr₁, hR₁⟩ := frame_reach_runs hs hpf hgf hr
    have hemp₁ : σ₁.pool.dom = ∅ := by
      cases hR₁ with
      | thr ht _ _ _ =>
        exact absurd (show _ ∈ (FMap.insert _ _ _).dom from Finset.mem_insert_self _ _)
          (by rw [show (FMap.insert _ _ _).dom = (∅ : Finset 𝔸) from hemp]; simp)
      | out _ _ _ => exact hemp
      | done => exact hemp
    obtain ⟨D₂, hr₂⟩ := (h.ends (E.framed sem t f) D₁ (q, some gf) t T o hD hK' hSp hF' σ₁ q₁
      ⟨hemp₁, D₁', hr₁⟩).2
    obtain ⟨u₂, hr₃, hR₂⟩ := unframe_reach_runs hs' hpf hgf hr₂
    refine ⟨hemp, ?_⟩
    cases hR₁ with
    | thr ht _ _ _ =>
      exact absurd (FMap.mem_dom_of_eq_some ht) (by rw [hemp₁]; simp)
    | out ht₁ hpf₁ _ =>
      cases hR₂ with
      | thr ht _ _ _ => exact absurd (FMap.mem_dom_of_eq_some ht) (by rw [hemp₁]; simp)
      | out ht₂ hpf₂ _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht₁.symm.trans ht₂))
        obtain rfl := join_func hpf₁ hpf₂
        exact ⟨_, hr₃⟩
    | done =>
      cases hR₂ with
      | done => exact ⟨_, hr₃⟩
  · intro E _ D₁ q t T o hD hK hSp hF q' ⟨D', σ', hr⟩
    obtain ⟨gf, hgf, hK', hF', hs, hs'⟩ := start E D₁ q t T o hD hK hSp hF
    obtain ⟨⟨D₁', σ₁, q₁⟩, hr₁, hR₁⟩ := frame_reach_runs hs hpf hgf hr
    obtain ⟨D₂, σ₂, hr₂⟩ := h.covers (E.framed sem t f) D₁ (q, some gf) t T o hD hK' hSp hF' q₁
      ⟨D₁', σ₁, hr₁⟩
    obtain ⟨⟨D₃, σ₃, q₃⟩, hr₃, hR₂⟩ := unframe_reach_runs hs' hpf hgf hr₂
    have e₁ : q₁.1 = q' := by cases hR₁ <;> rfl
    have e₂ : q₁.1 = q₃ := by cases hR₂ <;> rfl
    exact ⟨D₃, σ₃, by rw [← e₁, e₂]; exact hr₃⟩
  · intro E _ D₁ q t T o hD hK hSp hF q' ⟨D', σ', hr, hdiv⟩
    obtain ⟨gf, hgf, hK', hF', hs, hs'⟩ := start E D₁ q t T o hD hK hSp hF
    obtain ⟨⟨D₁', σ₁, q₁⟩, hr₁, hR₁⟩ := frame_reach_runs hs hpf hgf hr
    obtain ⟨D₂, σ₂, hr₂, hdiv₂⟩ := h.divAt (E.framed sem t f) D₁ (q, some gf) t T o hD hK' hSp
      hF' q₁ ⟨D₁', σ₁, hr₁, (frame_sim_of frInv_sound).div hR₁ hdiv⟩
    obtain ⟨⟨D₃, σ₃, q₃⟩, hr₃, hR₂⟩ := unframe_reach_runs hs' hpf hgf hr₂
    have e₁ : q₁.1 = q' := by cases hR₁ <;> rfl
    have e₂ : q₁.1 = q₃ := by cases hR₂ <;> rfl
    have hdiv₃ := (unframe_sim_of (M := M) frInv_sound).div
      (R := fun v u => FrRelR M sem E t f u v) hR₂ hdiv₂
    exact ⟨D₃, σ₃, by rw [← e₁, e₂]; exact hr₃, by rw [← e₁, e₂]; exact hdiv₃⟩
  · intro E _ D₁ q t T o hD hK hSp hF hinf
    obtain ⟨gf, hgf, hK', hF', hs, hs'⟩ := start E D₁ q t T o hD hK hSp hF
    have hinf₁ := (frame_sim_of frInv_sound).inf
      (FrRelOf.one (I := fun D σ x _ _ => FrSound M sem E t f D σ x) (T := T) hs hpf hgf) hinf
    have hinf₂ := h.infs (E.framed sem t f) D₁ (q, some gf) t T o hD hK' hSp hF' hinf₁
    exact (unframe_sim_of (M := M) frInv_sound).inf (R := fun v u => FrRelR M sem E t f u v)
      (FrRelOf.one (I := fun D σ x _ _ => FrSound M sem E t f D σ x) (T := T) hs' hpf hgf) hinf₂

theorem ShowsStuckS.frame_runs (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Post Post' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (hv : ValidRuns M sem Post (fun _ => ∅) D c p)
    (hv' : ValidRuns M sem Post' (fun _ => ∅) D c' p)
    (h : ShowsStuckS M sem (fun _ => ∅) D c c' p) (hpf : Join p f pf) :
    ShowsStuckS M sem (fun _ => ∅) D c c' pf := by
  intro E _ D₁ q t T o hD hK hSp hF q' hst
  obtain ⟨D', σ', hr, hne, hd⟩ := hst
  obtain ⟨gf, hgf, hK', hF'⟩ := Start.framed_of_fits hW hsem hpf hK hF
  have hs := ValidRuns.frSound hW hv hD hK' hSp hF'
  have hs' := ValidRuns.frSound hW hv' hD hK' hSp (fits_one_iff.1 hF')

  obtain ⟨⟨D₁', σ₁, q₁⟩, hr₁, hR₁⟩ := frame_reach_runs hs hpf hgf hr
  have hd₁ : (sys M sem (E.framed sem t f)).Dead (D₁', σ₁, q₁) :=
    (unframe_sim_of (M := M) (sem := sem) (E := E) (t := t) (f := f) frInv_sound).dead
      (R := fun v u => FrRelR M sem E t f u v) hR₁ hd
  have e₁ : q₁.1 = q' := by cases hR₁ <;> rfl
  have hne₁ : σ₁.pool.dom ≠ ∅ := by
    cases hR₁ with
    | thr ht _ _ _ =>
      exact fun e => absurd (FMap.mem_dom_of_eq_some ht) (by rw [e]; simp)
    | out _ _ _ => exact hne
    | done => exact hne
  obtain ⟨D₂, σ₂, hr₂, hne₂, hd₂⟩ :=
    h (E.framed sem t f) D₁ (q, some gf) t T o hD hK' hSp hF' q₁ ⟨D₁', σ₁, hr₁, hne₁, hd₁⟩

  obtain ⟨⟨D₃, σ₃, q₃⟩, hr₃, hR₂⟩ := unframe_reach_runs hs' hpf hgf hr₂
  have hd₃ : (sys M sem E).Dead (D₃, σ₃, q₃) :=
    (frame_sim_of (M := M) (sem := sem) (E := E) (t := t) (f := f) frInv_sound).dead hR₂ hd₂
  have e₂ : q₁.1 = q₃ := by cases hR₂ <;> rfl
  have hne₃ : σ₃.pool.dom ≠ ∅ := by
    cases hR₂ with
    | thr ht _ _ _ =>
      exact fun e => absurd (show _ ∈ (FMap.insert _ _ _).dom from Finset.mem_insert_self _ _)
        (by rw [show (FMap.insert _ _ _).dom = (∅ : Finset 𝔸) from e]; simp)
    | out _ _ _ => exact hne₂
    | done => exact hne₂
  exact ⟨D₃, σ₃, by rw [← e₁, e₂]; exact hr₃, hne₃, by rw [← e₁, e₂]; exact hd₃⟩

theorem LeRet.frame_runs (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (h : LeRet M sem D c c' p) (hpf : Join p f pf) : LeRet M sem D c c' pf :=
  ⟨(h.valid.frame hW hsem hpf).conseq (fun _ _ _ => trivial) fun _ => subset_rfl,
    (h.valid'.frame hW hsem hpf).conseq (fun _ _ _ => trivial) fun _ => subset_rfl,
    ShowsLeS.frame_runs hW hsem h.valid h.valid' h.shows hpf,
    ShowsStuckS.frame_runs hW hsem h.valid h.valid' h.stuck hpf⟩

end SSA.Pool.Frame8126df13.Proofs
