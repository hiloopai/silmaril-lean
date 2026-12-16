module

public import Silmaril.SSA.LocalDivergence.Orbits.Defs
public import Silmaril.Proofs.SSA.LocalDivergence.Family
import Silmaril.Proofs.SSA.LocalDivergence.Rename

/-! Choose an actual successor supporting arbitrarily late divergent cuts. -/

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

omit [MulAction (FinPerm A) E.Q] in
private theorem raw_next (h : Family M sem E J' c' t D ρ σ q) (hb : ¬ σ.AtBot)
    (hn : ∀ s z p, ρ.pool.val s ≠ some (Tree.ret (Sum.inr z), p))
    (hg : supp (E.part q) ⊆ D) (n : ℕ) :
    ∃ s B N ρ' v, Step M sem ρ (E.part q) s B N ρ' ∧ Disjoint B D ∧
      PRel (CutGE c' (fun _ => ⊥) n) InlRel ρ' v ∧ (sys M sem E).Div (D ∪ N, v, q) := by
  obtain ⟨w, hcut, hd⟩ := h.cuts n
  have hhead {s u v p} (hu : ρ.pool.val s = some (u, p)) (hv : w.pool.val s = some (v, p)) :
      Head (CutGE c' (fun _ => ⊥) n) InlRel u v := by
    have hnb : u ≠ ⊥ := by
      rintro rfl
      obtain ⟨_, ht, he⟩ := h.uncut.thr hu
      rw [show _ = Tree.bind _ _ from he, Tree.bot_bind] at ht
      exact hb ⟨_, _, ht⟩
    obtain ⟨v', hv', m, hm, eq⟩ := hcut.thr hu
    have ev := (Prod.mk.inj (Option.some.inj (hv.symm.trans hv'))).1
    rw [ev, eq]
    exact head_cutGE hnb (fun z he => hn s z p (he ▸ hu)) hm
  rcases hd.unfold with ⟨s, p, ht⟩ | ⟨_, he, hv⟩
  · obtain ⟨_, hu, _⟩ := hcut.thr' ht
    have hh := hhead hu ht
    generalize eq : (⊥ : Tree (thrSigF A F S).R X) = b at hh
    cases hh with
    | ret => exact (Tree.bot_ne_ret _ eq).elim
    | node => exact (Tree.bot_ne_node _ _ eq).elim
  cases he with
  | mk hf hs hd =>
    obtain ⟨_, ht, hr⟩ := hs.rel hcut.flip fun _ _ _ hv hu _ => (hhead hu hv).flip
    have hh := supp_subset (Cfg.supports_prod h.sup (supports_iff_supp.mpr hg)
      (hcut.fitsAt_iff.mp hf).prod)
    rw [supp_prod] at hh
    rw [Finset.union_eq_left.mpr ((Finset.union_subset_iff.mp hh).1.trans Finset.subset_union_left)] at hv
    exact ⟨_, _, _, _, _, ht, Disjoint.mono_right Finset.subset_union_left hd, hr.flip, hv⟩

private theorem all_at_one {U : Type u} {s : Finset U} {P : U → ℕ → Prop}
    (hm : ∀ x m n, m ≤ n → P x n → P x m) (h : ∀ n, ∃ x ∈ s, P x n) :
    ∃ x ∈ s, ∀ n, P x n := by
  classical
  by_contra! hn
  choose f hf using (show ∀ x : s, ∃ n, ¬ P x n from fun x => hn x x.prop)
  obtain ⟨x, hx, hbig⟩ := h (s.attach.sup f)
  exact hf ⟨x, hx⟩ (hm _ _ _ (Finset.le_sup (f := f) (Finset.mem_attach _ ⟨x, hx⟩)) hbig)

include H in
theorem choose_next (hf : FiniteBranching M sem (X ⊕ Z)) (hsd : sd ⊆ D)
    (h : Family M sem E J' c' t D ρ σ q) (hb : ¬ σ.AtBot)
    (hn : ∀ s z p, ρ.pool.val s ≠ some (Tree.ret (Sum.inr z), p))
    (hk : Known E D σ q) :
    ∃ s B N ρ', Step M sem ρ (E.part q) s B N ρ' ∧ Disjoint B D ∧
      ∀ n, ∃ v, PRel (CutGE c' (fun _ => ⊥) n) InlRel ρ' v ∧
        (sys M sem E).Div (D ∪ N, v, q) := by
  have hg := hk.env.supp_part subset_rfl hk.state
  obtain ⟨s, hs⟩ := hf D ρ (E.part q) h.shadow.good h.sup hg
  let P (k : Finset A × Cfg A S W F (X ⊕ Z)) (n : ℕ) :=
    (∃ i B N, Step M sem ρ (E.part q) i B N k.2 ∧ Disjoint B D ∧ k.1 = D ∪ N) ∧
      ∃ v, PRel (CutGE c' (fun _ => ⊥) n) InlRel k.2 v ∧ (sys M sem E).Div (k.1, v, q)
  have hm : ∀ k m n, m ≤ n → P k n → P k m := by
    rintro _ _ _ hmn ⟨hh, v, hr, hd⟩
    exact ⟨hh, v, hr.mono (fun _ _ ⟨a, ha, he⟩ => ⟨a, hmn.trans ha, he⟩) (fun _ _ h => h), hd⟩
  have haveCut : ∀ n, ∃ k ∈ s, P k n := by
    intro n
    obtain ⟨i, B, N, ρ', v, ht, hd, hr, hv⟩ := raw_next h hb hn hg n
    obtain ⟨π, fix, hmem⟩ := hs i B N ρ' ht hd
    have hD := FinPerm.map_eq_of_fixes fix
    have ht' := ht.smul H.hE H.hsem π
    rw [h.sup π fix, (supports_iff_supp.mpr hg) π fix] at ht'
    have hd' := (Finset.disjoint_map π.toEmbedding).mpr hd
    rw [hD] at hd'
    have hv' := (sys_smul H.hE H.hsem hk.env fix).div rfl hv
    unfold stSmul at hv'
    rw [hk.state π fix] at hv'
    refine ⟨_, hmem, ⟨_, _, _, ht', hd', ?_⟩, _,
      perm_cuts H.hcs' π (fun i hi => fix i (hsd hi)) hr, hv'⟩
    rw [Finset.map_union, hD]
  obtain ⟨k, _, h⟩ := all_at_one hm haveCut
  obtain ⟨i, B, N, ht, hd, he⟩ := (h 0).1
  exact ⟨i, B, N, k.2, ht, hd, fun n => he ▸ (h n).2⟩

end SSA.LocalDivergence.Proofs
