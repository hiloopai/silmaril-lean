module

public import Silmaril.Proofs.SSA.ThreadLaws.LocalStep
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms

/-! Replay steps of other threads after changing one thread's local state. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t a : 𝔸} {q : E.Q}

local notation "Thread" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Resource" => Part 𝔸 W Fml
local notation "State" => Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

variable {s : 𝔸} {C B N : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
  {p z : Part 𝔸 W Fml}

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem By.other {u v : State} (hs : By M sem E s u v) (hne : s ≠ t) (ht : t ∈ u.1) :
    v.2.1.pool.val t = u.2.1.pool.val t := by
  cases hs with
  | mk _ hs hd =>
    exact hs.pool_val_other hne.symm (fun hm => Finset.disjoint_left.mp hd hm (Finset.mem_union_left _ ht))

private theorem transport_node (hs : Step M sem σ (E.part q) s B N τ) (hne : s ≠ t)
    (ht : t ∈ σ.pool.dom) (hk : Known E D (σ.setThr t c p) q)
    (hf : FitsAt sem (σ.setThr t c p) (E.part q) z) (hd : Disjoint B D)
    (hb : ∀ k v κ x, σ.pool.val s ≠ some (base k v κ, x)) :
    Step M sem (σ.setThr t c p) (E.part q) s B N (τ.setThr t c p) := by
  have hv : σ.pool.val s = (σ.setThr t c p).pool.val s := (FMap.val_insert_of_ne _ hne _).symm
  cases hs with
  | base hx _ _ _ _ => exact (hb _ _ _ _ hx).elim
  | @fork P Q κ x pc pp pp' _ a T hx hP hc hj ha ho he _ _ =>
    have hat : a ≠ t := fun e => ha (e ▸ ht)
    have ha' : a ∉ (σ.setThr t c p).pool.dom := by simpa [Cfg.setThr, hat] using ha
    have hD : a ∉ D := Finset.disjoint_singleton_left.mp hd
    have hs' := Step.fork (M := M) (hv ▸ hx) hP hc hj ha' ho he hf.prod (fresh_run hk hf hD)
    simpa only [Cfg.setThr, Cfg.setTok, Cfg.withTbl,
      fmap_insert_comm _ hne, fmap_insert_comm _ hat] using hs'
  | ret hx =>
    have hs' := Step.ret (M := M) (sem := sem) (g := E.part q) (hv ▸ hx)
    rw [Cfg.dropThr_setThr _ hne.symm] at hs'
    exact hs'
  | stop hx htok hth hq =>
    have hs' := Step.stop (M := M) (σ := σ.setThr t c p) (g := E.part q) (hv ▸ hx) htok hth hq
    simpa only [Cfg.setThr, Cfg.dropThr, Cfg.dropTok, Cfg.withTbl,
      fmap_erase_insert_comm _ hne.symm] using hs'
  | stopRest hx htok hq hth hj =>
    have hs' := Step.stopRest (M := M) (σ := σ.setThr t c p) (g := E.part q) (hv ▸ hx) htok hq hth hj
    rw [Cfg.dropThr_setThr _ hne.symm] at hs'
    exact hs'
  | join hx he | detach hx he | newlock hx he | acquire hx he | release hx he | destroy hx he =>
    rw [Cfg.setThr_comm _ hne]
    first
    | exact .join (hv ▸ hx) he
    | exact .detach (hv ▸ hx) he
    | exact .newlock (hv ▸ hx) he
    | exact .acquire (hv ▸ hx) he
    | exact .release (hv ▸ hx) he
    | exact .destroy (hv ▸ hx) he

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem frame_set {g e : Resource} (ht : t ∈ σ.pool.dom)
    (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e) :
    BigJoin ((σ.setThr t c p).part g) ((σ.setThr t c p).slots.erase (.thr t)) e := by
  rw [Cfg.slots_setThr, Finset.insert_eq_of_mem (Cfg.thr_mem_slots.mpr ht), Cfg.part_setThr]
  exact BigJoin.congr (fun i hi => (Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _).symm) he

theorem By.replay (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    {u' : State} (hs : By M sem E s (D, σ, q) u') (hne : s ≠ t) (ht : t ∈ σ.pool.dom)
    (hk : Known E D σ q) (hg : Good M sem D σ (E.part q))
    (hk' : Known E (D ∪ C) (σ.setThr t c p) q) (hf' : Fits sem (σ.setThr t c p) (E.part q))
    (hf'' : Fits sem (u'.2.1.setThr t c p) (E.part u'.2.2)) (hd : Disjoint C u'.1) :
    By M sem E s (D ∪ C, σ.setThr t c p, q) (u'.1 ∪ C, u'.2.1.setThr t c p, u'.2.2) := by
  obtain ⟨z', hf'⟩ := hf'
  have hw' := hk'.supp_whole hf'
  by_cases hb : ∃ k v κ x, σ.pool.val s = some (base k v κ, x)
  · obtain ⟨k, v, κ, x, hx⟩ := hb
    have h0 := ((hg.safe _ _ _ hx).unfold.base k v κ rfl _ _ (join_emp _)).1
    obtain ⟨B, b, h', he, hd₁, rfl⟩ := base_inv hW hI hk hx (hP _) h0 hs
    have hd₂ : Disjoint B (D ∪ C) :=
      Finset.disjoint_union_right.mpr ⟨hd₁, hd.symm.mono_left Finset.subset_union_right⟩
    have hx' : (σ.setThr t c p).pool.val s = some (base k v κ, x) :=
      (FMap.val_insert_of_ne _ hne _).trans hx
    simp only at hf'' ⊢
    rw [Cfg.setThr_comm _ hne] at hf'' ⊢
    obtain ⟨z'', hf''⟩ := hf''
    obtain ⟨e, he', hj⟩ := hf'.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hx'))
    rw [Cfg.part_thr_of hx'] at hj
    have hj' := hf''.thr_join (FMap.val_insert_self _ _ _) (frame_set (FMap.mem_dom_of_eq_some hx') he')
    have ha := arg_known hk' hx'
    have hs' := pers_move hW (hP _) h0 (join_emp _) he (join_emp _) hj.1 hj'.1
      (hd₂.mono_right ha) (hd₂.mono_right hw')
    rw [Finset.union_right_comm D B C, ← base_names hI ha hw' hs']
    exact .mk hf' (.base hx' he' hj hs' hj'.1) (hd₂.mono_right (Finset.union_subset subset_rfl hw'))
  · cases hs with
    | @mk _ _ τ _ B N z hf hs hd₁ =>
      have hd₂ : Disjoint B (D ∪ C) := Finset.disjoint_union_right.mpr
        ⟨hd₁.mono_right Finset.subset_union_left, hd.symm.mono_left
          ((hs.made_subset.trans Finset.subset_union_right).trans Finset.subset_union_left)⟩
      have hs' := transport_node hs hne ht hk' hf' hd₂ (fun k v κ x he => hb ⟨k, v, κ, x, he⟩)
      have he : D ∪ N ∪ supp z.1 ∪ C = D ∪ C ∪ N ∪ supp z'.1 := by
        rw [Finset.union_eq_left.mpr ((hk.supp_whole hf).trans Finset.subset_union_left),
          Finset.union_eq_left.mpr (hw'.trans Finset.subset_union_left), Finset.union_right_comm]
      simp only
      rw [he]
      exact .mk hf' hs' (hd₂.mono_right (Finset.union_subset subset_rfl hw'))

end SSA.Pool.ThreadLaws
