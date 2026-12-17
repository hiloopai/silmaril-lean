module

public import Silmaril.SSA.CASWorldBridge.Defs
import Silmaril.Proofs.SSA.CASWorldBridge.Runs

public section
namespace SSA.CASWorldBridge.Proofs

open Nom SepAlg RAV Pool
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W B F X : Type} [NomSepAlg A W] [NomSepAlg A B] [Nominal A F] [Nominal A X]
  {M : Machine A S W} {R : Over M B}
  {sem : F → Set (Part A W F)} {t : A} {g : Part A W F} {D E : Finset A}
  {s : St A S X} {V : Views A} {m : B} {σ : Cfg A S W F X} {τ : Tok A F}

omit [Infinite A] in
private theorem erase_fresh {Y : Type} (u : FMap A Y) {a : A} (ha : a ∉ u.dom) (y : Y) :
    (u.insert a y).erase a = u := by
  apply FMap.ext_val
  funext b
  by_cases h : b = a
  · subst b
    rw [FMap.val_erase_self, FMap.val_eq_none ha]
  · rw [FMap.val_erase_of_ne _ h, FMap.val_insert_of_ne _ h]

/-- `Corr` allows a detached stopped child with no corresponding part. -/
private theorem add_stop (f : F) (h : Corr t D s σ) {a : A}
    (ha : a ∉ s.thr.dom) (hn : a ≠ t) (hd : a ∈ D) (hp : a ∉ σ.pool.dom)
    (he : a ∉ σ.th.dom) (ho : a ∉ σ.out.dom) :
    Corr t D ((s.addThr a (Tree.forget (Machine.stopTree A F S X))).detach a) σ := by
  let r := Machine.stopTree A F S X
  have h₁ := h.addThr ha hn hd r emp f (Machine.stopTree_supports _)
  have h₂ := h₁.detach (a := a) (FMap.mem_dom_of_eq_some (FMap.val_insert_self ..))
  have hth := erase_fresh σ.th he (f, ThrE.running)
  refine h₂.leave (a := a) (p := emp) (κ := fun _ => ⊥) (FMap.val_insert_self ..) ho
    (erase_fresh σ.pool hp (r, emp)).symm rfl rfl (congrArg FMap.dom hth.symm) ?_
  intro b q st hb
  have ne : b ≠ a := fun eq => he (eq ▸ FMap.mem_dom_of_eq_some hb)
  exact Or.inl ⟨ne, (congrArg (fun u => u.val b) hth).trans hb⟩

theorem detached_counterexample (R : Over M B) (f : F) (x : X) :
    let sem : F → Set (Part A W F) := fun _ => ∅
    ∃ (t a : A) (D : Finset A) (s : St A S X) (V : Views A) (σ : Cfg A S W F X),
      RInv R sem t emp D (s, V) emp σ ∧ FitsAt sem σ emp (R.erase emp, emp) ∧
      supp V ⊆ D ∧ supp (emp : Part A B F) ⊆ D ∧ s.mode a = some .detached ∧
      ∀ E Q Sp G d z, ¬ RAV.Good (Beside.refl R.MR) (R.semUp sem)
        (WExt.none (Beside.refl R.MR)) Q Sp G E s V emp d z := by
  let sem : F → Set (Part A W F) := fun _ => ∅
  obtain ⟨t⟩ := (inferInstance : Nonempty A)
  obtain ⟨a, ha⟩ := ({t} : Finset A).exists_notMem
  have ne : a ≠ t := by simpa using ha
  let r : Tree (thrSigF A F S).R X := Tree.ret x
  let child := Machine.stopTree A F S X
  let σ := Cfg.closed t r (emp : Part A W F)
  let s := St.init (Tree.forget r)
  let s' := (s.addThr a (Tree.forget child)).detach a
  let V := (Views.init (RA.View.zero : RA.View A)).setView (.inl a) RA.View.zero
  let D : Finset A := insert a (insert t (supp x ∪ supp V))
  have sx : supp x ⊆ D := fun _ hx => by simp [D, hx]
  have safe : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D r (R.erase emp, emp) :=
    Machine.safeD_retRev (Tree.supports_ret_iff.mpr (supports_mono sx (supp_supports x))) (Set.mem_univ _)
  have h := init (R := R) (t := t) (by simp [D]) safe (join_emp emp) (R.cur_emp RA.View.zero)
  have hi := h.inv
  have hf := h.fits
  rw [R.erase_emp] at hi
  change RInv R sem t emp D (s, _) emp σ at hi
  have hc : Corr t D s' σ := add_stop f hi.rel.corr (by simp [s, St.thr_init]) ne
    (by simp [D]) (by simp [σ, Cfg.closed, ne]) (by simp [σ, Cfg.closed]) (by simp [σ, Cfg.closed])
  have cur : CurAll R t V σ emp := by
    constructor
    · intro b c p e
      exact Over.curAt_of_whole (R.cur_emp _) (hi.cur.thr b c p e).sub_erase
    · intro l q p e
      exact Over.curAt_of_whole (R.cur_emp _) (hi.cur.lock l q p e).sub_erase
    · intro b q p e
      exact Over.curAt_of_whole (R.cur_emp _) (hi.cur.ent b q p e).sub_erase
  have fits : FitsAt sem σ emp (R.erase emp, emp) := by
    rw [R.erase_emp] at hf ⊢
    exact hf
  refine ⟨t, a, D, s', V, σ, ⟨⟨hc, hi.rel.whole, hi.rel.safe, hi.rel.runs⟩, cur⟩, fits,
    fun _ hv => by simp [D, hv], by rw [supp_emp]; exact Finset.empty_subset _,
    St.mode_detach_self (by simp [St.thr_dom_addThr]), ?_⟩
  intro E Q Sp G d z hw
  have tr : s'.tree (.inl a) = some (Tree.forget child) :=
    (St.tree_detach ..).trans
      (St.tree_addThr_self _ _ ⟨D, Tree.forget_supports (Machine.stopTree_supports _)⟩)
  have eq := (hw.tree _ _ tr).symm.trans
    (Tree.forget_node (𝔸 := A) (S := S) (Fml := F) (X := X) (.inr .stop) PUnit.unit (fun _ => ⊥))
  obtain ⟨u, κ, hct, _⟩ := Tree.forget_eq_node eq
  have hs := rSafeX_none_iff.mp (hw.safe _ (St.mem_threads.mpr ⟨_, tr⟩))
  exact (hs.unfold.stop κ hct).1

end SSA.CASWorldBridge.Proofs
