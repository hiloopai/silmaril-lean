module

public import Silmaril.SSA.LocalDivergence.Orbits.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Rename

/-! Keep a common pool before binding arbitrarily late bottom cuts. -/

public section
namespace SSA.LocalDivergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}
variable {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q q' : E.Q} {p : Part A W F}
  {Y Z : Type u} [Nominal A Y] [Nominal A Z]
  {J : Finset A → Set (Y × Part A W F)} {J' : Finset A → Set (Z × Part A W F)}
  {sd : Finset A} {c : Y → Tree (thrSigF A F S).R (X ⊕ Y)}
  {c' : Z → Tree (thrSigF A F S).R (X ⊕ Z)} {τ : Y → Z} {a : Y}

variable (H : UnifHyp M sem J J' sd c c' τ) {ρ : Cfg A S W F (X ⊕ Z)}

/-- One common shadow carries the continuations before binding. Different
threads can have different budgets, all at least the given lower bound. -/
structure Family (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Env A W F X)
    (J' : Finset A → Set (Z × Part A W F)) (c' : Z → Tree (thrSigF A F S).R (X ⊕ Z))
    (t : A) (D : Finset A) (ρ : Cfg A S W F (X ⊕ Z)) (σ : Cfg A S W F X) (q : E.Q) : Prop where
  shadow : GoodQ M sem (syncPost t J') D ρ (E.part q)
  sup : Supports (↑D : Set A) ρ
  uncut : PRel (Bnd (Tree.dagger c')) InlRel ρ σ
  cuts : ∀ n, ∃ v, PRel (CutGE c' (fun _ => ⊥) n) InlRel ρ v ∧ (sys M sem E).Div (D, v, q)

omit [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A X] [Nominal A Z]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem cut_add (d : Z → Tree (thrSigF A F S).R X) (j n : ℕ) (z : Z) :
    Tree.cutOff c' d (j + n) z = Tree.cutOff c' (Tree.cutOff c' d n) j z := by
  induction j generalizing z with
  | zero => simp only [Nat.zero_add, Tree.cutOff, Tree.rounds, Tree.ret_bind, Sum.elim_inr]
  | succ j ih =>
    rw [Nat.succ_add, Tree.cutOff_succ, Tree.cutOff_succ, funext ih]

include H in
omit [MulAction (FinPerm A) E.Q] in
theorem normalize (hsd : sd ⊆ D) (h : Family M sem E J' c' t D ρ σ q) (hb : ¬ σ.AtBot) :
    ∃ v, Family M sem E J' c' t D v σ q ∧ ∀ s z p, v.pool.val s ≠ some (Tree.ret (Sum.inr z), p) := by
  by_cases he : ∃ s z p, ρ.pool.val s = some (Tree.ret (Sum.inr z), p)
  swap
  · exact ⟨ρ, h, fun s z p eq => he ⟨s, z, p, eq⟩⟩
  obtain ⟨s, z, p, ht⟩ := he
  have hz := (h.shadow.safe _ _ _ ht).unfold
  obtain ⟨eq, hj⟩ := hz.ret _ rfl z rfl
  subst s
  obtain ⟨_, ht', e⟩ := h.uncut.thr ht
  rw [show _ = Tree.bind _ _ from e, Tree.ret_bind, Sum.elim_inr] at ht'
  obtain ⟨j, hn⟩ := Tree.rounds_ne_ret_inr (show Tree.dagger c' z ≠ ⊥ from
    fun eq => hb ⟨t, p, eq ▸ ht'⟩)
  let u := Tree.rounds c' j z
  have hL := h.uncut.setThr t (show Bnd (Tree.dagger c') u (Tree.dagger c' z)
    from Tree.dagger_rounds c' j z) p
  rw [Cfg.setThr_self ht'] at hL
  have hsafe : M.SafeD sem (syncPost t J' t) (ρ.stopPost sem t) D u p :=
    (safeD_rounds H.hcs' H.hc' j hsd (Machine.supports_ret_inr.mp hz.sup) hj).conseq
      (by rintro _ ⟨x, r⟩ hx z rfl; exact ⟨rfl, hx⟩) (fun _ => Set.empty_subset _)
  have hsh := h.shadow.of_setThr (syncPost_mono H.hJ') rfl subset_rfl subset_rfl
    (hL.fits_iff.mp (h.uncut.fits_iff.mpr h.shadow.fits)) (fun _ _ eq => eq) hsafe
  obtain ⟨hid, _, hp⟩ := Cfg.supports_thr h.sup ht
  refine ⟨_, ⟨hsh, Cfg.supports_setThr h.sup hid hsafe.supports (supports_iff_supp.mpr hp),
    hL, fun n => ?_⟩, ?_⟩
  · obtain ⟨v, hc, hd⟩ := h.cuts (j + n)
    obtain ⟨w, hw, m, hm, eq⟩ := hc.thr ht
    have hcut : CutGE c' (fun _ => ⊥) n u w := by
      refine ⟨m - j, by omega, ?_⟩
      rw [eq, Tree.ret_bind, Sum.elim_inr, show m = j + (m - j) by omega, cut_add]
      simp only [Nat.add_sub_cancel_left]
      rfl
    have hlow : PRel (CutGE c' (fun _ => ⊥) n) InlRel ρ v :=
      hc.mono (fun _ _ ⟨m, hm, he⟩ => ⟨m, by omega, he⟩) (fun _ _ h => h)
    have hv := hlow.setThr t hcut p
    rw [Cfg.setThr_self hw] at hv
    exact ⟨v, hv, hd⟩
  intro s z' p' he
  have eq := ((hsh.safe _ _ _ he).unfold.ret _ rfl z' rfl).1
  subst s
  change (ρ.pool.insert t _).val t = _ at he
  rw [FMap.val_insert_self] at he
  exact hn j le_rfl z' (Prod.mk.inj (Option.some.inj he)).1

include H in
theorem initial_family {z : Z} (ht : σ.pool.val t = some (Tree.dagger c' z, p))
    (ha : Supports (↑D : Set A) (Tree.ret z : Tree (thrSigF A F S).R Z)) (hj : (z, p) ∈ J' D)
    (hk : Known E D σ q) (hg : Good M sem D σ (E.part q))
    (hd : ∀ n, (sys M sem E).Div (D, σ.setThr t (Tree.cutOff c' (fun _ => ⊥) n z) p, q)) :
    ∃ ρ, Family M sem E J' c' t D ρ σ q := by
  let v := Cfg.inl (A := Z) σ
  let w : Tree (thrSigF A F S).R (X ⊕ Z) := Tree.ret (Sum.inr z)
  have hv : GoodQ M sem (syncPost t J') D v (E.part q) := by
    refine ⟨(prel_inl (Tree.dagger c') σ).fits_iff.mp hg.fits, fun s u r hs => ?_⟩
    unfold v Cfg.inl at hs
    rw [FMap.val_mapVal] at hs
    cases eq : σ.pool.val s with
    | none => simp only [eq, Option.map_none, reduceCtorEq] at hs
    | some e =>
      rw [eq] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact (safeD_inl (hg.safe s _ _ eq) t s).conseq
        (fun _ _ h x he => (h x he).2.elim) (fun _ => subset_rfl)
  have hret : M.SafeD sem (syncPost t J' t) (v.stopPost sem t) D w p :=
    Machine.safeD_ret (Machine.supports_ret_inr.mpr ha)
      (fun _ he => ⟨rfl, Sum.inr.inj he ▸ hj⟩)
  have hL := (prel_inl (Tree.dagger c') σ).setThr t
    (show Bnd (Tree.dagger c') w (Tree.dagger c' z) by unfold Bnd w; rw [Tree.ret_bind]; rfl) p
  rw [Cfg.setThr_self ht] at hL
  have hgood := hv.of_setThr (syncPost_mono H.hJ') rfl subset_rfl subset_rfl
    (hL.fits_iff.mp hg.fits) (fun _ _ eq => eq) hret
  obtain ⟨hid, _, hp⟩ := Cfg.supports_thr hk.pool ht
  refine ⟨_, hgood, Cfg.supports_setThr (inl_support hk.pool) hid hret.supports
    (supports_iff_supp.mpr hp), hL, fun n => ?_⟩
  let d := Tree.cutOff c' (fun _ => ⊥) n
  have hcut : PRel (CutGE c' (fun _ => ⊥) n) InlRel v σ :=
    (prel_inl d σ).mono (fun _ _ he => ⟨n, le_rfl, he⟩) (fun _ _ he => he)
  exact ⟨_, hcut.setThr t ⟨n, le_rfl, by unfold w; rw [Tree.ret_bind]; rfl⟩ p, hd n⟩

end SSA.LocalDivergence.Proofs
