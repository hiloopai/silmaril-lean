module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong3.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong3.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

namespace KeptRev

variable {t : 𝔸} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}

theorem proof_step (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (h : KeptRev M sem t Q D σ g) {s : 𝔸}
    {B N : Finset 𝔸} (hs : Step M sem σ g s B N σ') (hd : Disjoint B D) :
    KeptRev M sem t Q (D ∪ N) σ' g := by
  refine ⟨h.good.step (only_mono hQ) hs hd, fun s' x p ho => ?_⟩
  have hmono : ∀ {s' x p}, σ.out.val s' = some (x, p) → s' = t ∧ (x, p) ∈ Q (D ∪ N) :=
    fun ho' => ⟨(h.out _ _ _ ho').1, hQ _ _ Finset.subset_union_left (h.out _ _ _ ho').2⟩
  by_cases hret : ∃ y q, σ.pool.val s = some (Tree.ret y, q)
  · obtain ⟨y, q, hy⟩ := hret
    obtain ⟨-, -, rfl⟩ := hs.ret_inv hy
    by_cases e : s' = s
    · subst e
      have e' : (y, q) = (x, p) := by simpa [Cfg.putOut, Cfg.dropThr] using ho
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      have hin := (h.good.safe s' _ q hy).unfold.ret y rfl
      exact ⟨hin.1, hQ _ _ Finset.subset_union_left hin.2⟩
    · exact hmono (by simpa [Cfg.putOut, Cfg.dropThr, FMap.val_insert_of_ne _ e] using ho)
  · rw [hs.out_eq fun x p e => hret ⟨x, p, e⟩] at ho
    exact hmono ho

theorem proof_move (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (h : KeptRev M sem t Q D σ g)
    {l : MvLbl 𝔸 W Fml X} (hm : Move sem σ g l σ' g') (hfit : Fits sem σ' g') :
    KeptRev M sem t Q D σ' g' :=
  ⟨h.good.move (only_mono hQ) hm hfit, fun s x p ho => h.out s x p (hm.out_sub ho)⟩

theorem proof_sys_step (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) {E : Env 𝔸 W Fml X}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : KeptRev M sem t Q u.1 u.2.1 (E.part u.2.2))
    (hs : (sys M sem E).step u u') : KeptRev M sem t Q u'.1 u'.2.1 (E.part u'.2.2) := by
  have hs' : EStep M sem E.part u u' := hs
  cases hs' with
  | mk hF hst hd =>
    exact (h.proof_step hQ hst (hd.mono_right Finset.subset_union_left)).mono hQ
      Finset.subset_union_left

theorem proof_sys_move (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) {E : Env 𝔸 W Fml X} {acc : Bool}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : KeptRev M sem t Q u.1 u.2.1 (E.part u.2.2))
    (hm : (sys M sem E).move u acc u') : KeptRev M sem t Q u'.1 u'.2.1 (E.part u'.2.2) := by
  have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l acc q') u u' := hm
  cases hm' with
  | mk hF hmE hmv hfit hd =>
    exact (h.proof_move hQ hmv hfit).mono hQ (Finset.subset_union_left.trans Finset.subset_union_left)

theorem proof_reach (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) {E : Env 𝔸 W Fml X}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (h : KeptRev M sem t Q u.1 u.2.1 (E.part u.2.2)) :
    KeptRev M sem t Q u'.1 u'.2.1 (E.part u'.2.2) := by
  induction hr with
  | refl => exact h
  | tail _ ht ih =>
    rcases ht with hs | ⟨acc, hm⟩
    · exact ih.proof_sys_step hQ hs
    · exact ih.proof_sys_move hQ hm

theorem proof_unret (h : KeptRev M sem t Q D σ g) {z : X} {r : Part 𝔸 W Fml}
    (ho : σ.out.val t = some (z, r))
    (hz : Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R X)) :
    Unret σ.out.dom σ ((σ.dropOut t).setThr t (Tree.ret z) r) ∧
      GoodQRev M sem (only t Q) D ((σ.dropOut t).setThr t (Tree.ret z) r) g := by
  obtain ⟨w, hF⟩ := h.good.fits
  have hp : σ.pool.val t = none := FMap.not_mem_dom_iff.1 fun hm =>
    Finset.disjoint_left.1 hF.out hm (FMap.mem_dom_of_eq_some ho)
  have hU : Unret σ.out.dom σ ((σ.dropOut t).setThr t (Tree.ret z) r) :=
    Unret.single ho hp fun s hs => by
      obtain ⟨⟨x, p⟩, hx⟩ := FMap.mem_dom_iff.1 hs
      exact (h.out s x p hx).1
  refine ⟨hU, ⟨w, hU.fitsAt hF⟩, fun s c p hs => ?_⟩
  by_cases hst : s = t
  · subst hst
    rw [show ((σ.dropOut s).setThr s (Tree.ret z) r).pool.val s = some (Tree.ret z, r) from
      FMap.val_insert_self _ _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact Machine.safeD_retRev hz ⟨rfl, (h.out s z r ho).2⟩
  · rw [show ((σ.dropOut t).setThr t (Tree.ret z) r).pool.val s = σ.pool.val s from
      FMap.val_insert_of_ne _ hst _] at hs
    exact h.good.safe s c p hs

end KeptRev

theorem GoodQRev.proof_only_setThr {t : 𝔸} {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hG : GoodQRev M sem (only t Q) D σ g) (ht : σ.pool.val t = some (c, p))
    (hc' : M.SafeDRev sem Q' (fun _ => ∅) D c' p) :
    GoodQRev M sem (only t Q') D (σ.setThr t c' p) g := by
  obtain ⟨g₁, -, -, hrest⟩ := replace_start ht hG.fits
  refine ⟨(hrest c').2, fun s c₁ p₁ hs => ?_⟩
  by_cases hst : s = t
  · subst hst
    rw [show (σ.setThr s c' p).pool.val s = some (c', p) from FMap.val_insert_self _ _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact hc'.conseq (fun _ _ he => ⟨rfl, he⟩) (fun _ _ he => he.elim)
  · rw [show (σ.setThr t c' p).pool.val s = σ.pool.val s from
      FMap.val_insert_of_ne _ hst _] at hs
    exact (hG.safe s c₁ p₁ hs).conseq (fun _ _ he => (hst he.1).elim) (fun _ => subset_rfl)

section Readings

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [Nominal 𝔸 Z] in
theorem FRelRev.proof_hybrid {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {t : 𝔸}
    {w₀ : Tree (thrSigF 𝔸 Fml S).R Z} {r : Part 𝔸 W Fml}
    (h : FRelRev M sem E d u (D₁, σ₁, x)) (ht : σ₁.pool.val t = some (w₀, r))
    (w : Tree (thrSigF 𝔸 Fml S).R Z) :
    BRel sem E d (D₁, σ₁.setThr t w r, x) (u.1, u.2.1.setThr t (Tree.bind w d) r, u.2.2) := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨σ₂, g₁, q'⟩ := x
  obtain ⟨ρ₁, hP, hJ, hsub, -, -, hids⟩ := h
  have hJ' : JRel sem E (D₁, σ, q) (D₁, ρ₁, (σ₂, g₁, q')) := hJ
  cases hJ' with
  | mk hsp hside hfit _ hids₂ =>
    obtain ⟨c₀, hc₀, -⟩ := hP.thr ht
    have hσt : σ.pool.val t = some (c₀, r) := hsp.pool.left hc₀
    obtain ⟨g₀, -, -, hrest⟩ := replace_start hσt hfit
    refine BRel.of_cont (ρ₁ := ρ₁.setThr t (Tree.bind w d) r)
      (hP.setThr t (show Cont d w (Tree.bind w d) from rfl) r)
      (JRel.mk (hsp.setThr_left (hsp.pool.right_none hc₀)
        (hsp.tokR t (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hc₀))) _ _) hside
        (hrest _).2 hsub hids₂) ?_
    intro a ha
    apply hids
    simpa [Cfg.setThr, FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some ht)]
      using ha

end Readings

end Pool

end SSA
