module

public import Silmaril.SSA.CASWorldBridge.Defs
import Silmaril.Proofs.SSA.CASWorldBridge.Step
import Silmaril.Proofs.SSA.CASWorldBridge.World
import Silmaril.Proofs.SSA.CASWorldBridge.Product
import Silmaril.Proofs.SSA.CASWorldBridge.Rename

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
variable {p : WSlot A → Part A B F} {f : F}
  {Q : Set (X × Part A W F)} {Sp : Set (Part A W F)}
variable {G : B} {c c' : St A S X × Views A} {n : B} {U : Finset A}

theorem enlarge (h : RInv R sem t g D c m σ) (he : D ⊆ E) : RInv R sem t g E c m σ := by
  refine ⟨⟨h.rel.corr.mono he, h.rel.whole, ?_, fun τ hf => (h.rel.runs τ hf).trans he⟩, h.cur⟩
  exact fun a r q hr => (h.rel.safe a r q hr).weaken he
    (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)

private theorem mainPost_of_framed (h : Framed R sem Q G t D c m σ τ) :
    MainPost M sem Q ∅ t D σ := by
  refine ⟨fun r q e => ?_, fun _ _ hn => (hn h.main).elim, fun hn => (hn h.main).elim⟩
  refine (h.post.safe _ _ _ e).conseq (fun _ => Set.Subset.rfl) ?_
  rintro _ _ ⟨φ, he, _⟩
  rw [Cfg.tok_none_of_whole h.fits.prod h.noRun] at he
  cases he

theorem paired (h : Framed R sem Q G t D c m σ τ) (hd : Detached sem f c.1 σ) :
    Paired R sem Q f G c m := by
  let E := D ∪ supp c.2 ∪ supp (m, τ)
  have he : D ⊆ E := Finset.subset_union_left.trans Finset.subset_union_left
  have post : GoodQRev M sem (fun _ _ => Q) E σ (R.erase G, emp) :=
    ⟨h.post.fits, fun a r q hr => (h.post.safe a r q hr).weaken he
      (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)⟩
  obtain ⟨p, hp⟩ := decompose h.inv.rel.corr h.fits
  have env : p .env = (G, emp) := frame_eq hp h.frame rfl
  refine ⟨t, E, σ, τ, p, ⟨enlarge h.inv he, h.fits, post, h.main, h.noRun, h.frame⟩, hp, env, ?_⟩
  rw [← env]
  exact (world_iff h.inv h.fits hp (mainPost_of_framed h) he).mpr
    ⟨Finset.subset_union_right.trans Finset.subset_union_left, Finset.subset_union_right, hd⟩

theorem reaches (hs : ∀ (π : FinPerm A) q p, p ∈ sem q → π • p ∈ sem (π • q))
    (hq : ∀ (π : FinPerm A) y, y ∈ Q → π • y ∈ Q) (he : emp ∈ sem f)
    (h : Framed R sem Q G t D c m σ τ) (hr : RPoolReaches R.MR c m c' n) :
    Paired R sem Q f G c' n := by
  induction hr generalizing t D σ τ with
  | refl => exact paired h (fun _ _ _ _ => he)
  | step st _ ih =>
    have disj := Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨st.disjoint_st, st.disjoint_views⟩, st.disjoint_mem⟩
    obtain ⟨_, _, _, _, h', hd⟩ := freshen hs hq h disj
    obtain ⟨_, _, _, h''⟩ := step f h' st hd
    exact ih h''

theorem init {r : Tree (thrSigF A F S).R X} {k : B} {v : RA.View A}
    (ht : t ∈ D) (hs : M.SafeDRev sem (fun _ => Q) (fun _ => ∅) D r (R.erase k, emp))
    (hj : Join k G m) (hv : R.Cur v k) :
    Framed R sem Q G t D (St.init (Tree.forget r), Views.init v) m
      (Cfg.closed t r (R.erase k, emp)) emp := by
  let σ := Cfg.closed t r ((R.erase k, emp) : Part A W F)
  have hf : FitsAt sem σ (R.erase G, emp) (R.erase m, emp) :=
    fitsAt_closed ⟨R.erase_join hj, join_emp _⟩
  have dom : (emp : Tok A F).2.2.dom = ∅ := FMap.dom_empty
  have hc := Over.curAt_of_cur (R := R) (Sub.of_join_left hj) hv
  refine ⟨RInv.init hs hf (by rw [dom]; exact Finset.empty_subset _) ht hc,
    hf, ⟨⟨_, hf⟩, ?_⟩, ?_, by rw [dom]; exact Finset.notMem_empty _, Sub.of_join_right hj⟩
  · intro a u p e
    change (FMap.single t (r, (R.erase k, emp))).val a = some (u, p) at e
    rw [FMap.val_single] at e
    split at e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact hs.conseq (fun _ => Set.Subset.rfl) (fun _ => Set.empty_subset _)
    · cases e
  · simp [Cfg.closed]

theorem closed {r : Tree (thrSigF A F S).R X} {k : B} {v : RA.View A}
    (hs : ∀ (π : FinPerm A) q p, p ∈ sem q → π • p ∈ sem (π • q))
    (hq : ∀ (π : FinPerm A) y, y ∈ Q → π • y ∈ Q) (he : emp ∈ sem f)
    (safe : M.SafeDRev sem (fun _ => Q) (fun _ => ∅) D r (R.erase k, emp))
    (hj : Join k G m) (hv : R.Cur v k)
    (hr : RPoolReaches R.MR (St.init (Tree.forget r), Views.init v) m c' n) :
    Paired R sem Q f G c' n := by
  obtain ⟨t⟩ := (inferInstance : Nonempty A)
  have safe' := safe.weaken (Finset.subset_insert t D)
    (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
  exact reaches hs hq he (init (Finset.mem_insert_self ..) safe' hj hv) hr

theorem done (h : Paired R sem Q f G c m) {x : X} (hx : c.1.Done x) :
    ∃ (q : Part A B F) (r b : B), (x, R.eraseP q) ∈ Q ∧
      R.Cur (c.2.view Thr.main) q.1 ∧ Join q.1 r b ∧ Join b G m := by
  obtain ⟨_, _, _, _, p, _, hp, env, hw⟩ := h
  have out := (hw.done hx).1
  obtain ⟨r, b, _, hr, _, hb⟩ := hp.prod.take2 env_mem_wslots
    (thr_mem_wslots.mpr c.1.main_mem_threads) (by simp)
  rw [env] at hb
  exact ⟨p (.thr Thr.main), r.1, b.1, out.1, out.2, hr.1, join_comm hb.1⟩

end SSA.CASWorldBridge.Proofs
