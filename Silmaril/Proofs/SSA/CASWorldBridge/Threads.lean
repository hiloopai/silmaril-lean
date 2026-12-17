module

public import Silmaril.SSA.CASWorldBridge.Defs
import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.SafeNodes.Thms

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

theorem current (hp : Decomposition R t g s σ (m, τ) p) {j : WSlot A} (hj : j ∈ wslots s)
    {q : Part A W F} (eq : R.eraseP (p j) = q)
    {U : RA.View A} (hu : R.CurAt U q.1 m) : R.Cur U (p j).1 := by
  obtain ⟨_, _, h⟩ := hp.prod.take hj
  rw [← eq] at hu
  exact hu.cur (Sub.of_join_left h).fst

/-- The run token of a live child, if present, agrees with its table formula. -/
private theorem formula (hc : Corr t D s σ) (hf : FitsAt sem σ g (R.erase m, τ))
    {a : A} (ha : a ∈ σ.pool.dom) {q : F} (hq : σ.tok.val a = some q) :
    (data t σ f p).qf a = q := by
  cases e : σ.th.val a with
  | none => simp [data, e, ha, hq]
  | some ent =>
    obtain ⟨r, st⟩ := ent
    obtain rfl := (hc.run a r st e).2 ha
    have eq := (hf.agree.runs a r e).symm.trans (Cfg.tok_whole hf.prod hq)
    have er := Excl.mk.inj (Option.some.inj eq)
    simp [data, e, er]

private theorem live (h : RInv R sem t g D (s, V) m σ) (hf : FitsAt sem σ g (R.erase m, τ))
    (hp : Decomposition R t g s σ (m, τ) p) (hm : MainPost M sem Q Sp t D σ)
    (hD : D ⊆ E) (hV : supp V ⊆ E) {i : Thr A} (hi : i ∈ s.threads)
    {c : Tree (thrSigF A F S).R X} {q : Part A W F} (e : σ.pool.val (tid t i) = some (c, q)) :
    RSafeD R.MR (R.semUp sem) (wpostQ (R.upQ fun _ => Q) i)
      ((data t σ f p).postS (R.semUp sem) (R.upS fun _ => Sp) i) E (V.view i) c (p (.thr i)) := by
  have ha := FMap.mem_dom_of_eq_some e
  have hj := thr_mem_wslots.mpr hi
  have ep := hp.slot _ hj (by simp)
  rw [source, ite_eq_left ha, Cfg.part_thr_of e] at ep
  change R.eraseP (p (.thr i)) = q at ep
  have cur := current hp hj ep (h.cur.thr _ _ _ e)
  rw [untid_tid h.rel.corr hi] at cur
  have hv := (V.supp_view_subset i).trans hV
  cases i with
  | inr u =>
    have hs := (hm.live c q e).weaken hD (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
    exact R.rSafeD_of_safeD (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
      cur hv (ep.symm ▸ hs)
  | inl a =>
    have ne : a ≠ t := fun eq => h.rel.corr.fresh (eq ▸ St.inl_mem_threads.mp hi)
    have hs : M.SafeDRev sem (fun _ => ∅) (fun _ => sem ((data t σ f p).qf a)) E c q := by
      refine (h.rel.safe _ _ _ e).weaken hD (fun _ _ _ _ eq => (ne eq).elim) ?_
      rintro _ _ _ _ ⟨r, hr, hx⟩
      rwa [formula (a := a) h.rel.corr hf ha hr]
    have hh := R.rSafeD_of_safeD (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)
      cur hv (ep.symm ▸ hs)
    rw [R.upQ_empty] at hh
    exact hh

omit [Infinite A] [NomSepAlg A W] [Nominal A F] in
private theorem mainAbsent (hc : Corr t D s σ) : t ∉ σ.th.dom := by
  intro ht
  have h := (hc.th t).2 ht
  simp [St.mode, FMap.val_eq_none hc.fresh] at h

theorem empty_part (hp : Decomposition R t g s σ (m, τ) p) {i : Thr A}
    (hi : i ∈ s.threads) (hn : tid t i ∉ σ.pool.dom) (he : tid t i ∉ σ.th.dom) :
    p (.thr i) = emp := by
  apply R.eq_emp_of_eraseP
  rw [hp.slot _ (thr_mem_wslots.mpr hi) (by simp), source, ite_eq_right hn]
  simp [Cfg.part, FMap.val_eq_none he]

private theorem stopped (h : RInv R sem t g D (s, V) m σ) (hf : FitsAt sem σ g (R.erase m, τ))
    (hp : Decomposition R t g s σ (m, τ) p) (hm : MainPost M sem Q Sp t D σ)
    (hd : Detached sem f s σ) {i : Thr A} (hi : i ∈ s.threads) (hn : tid t i ∉ σ.pool.dom)
    (ho : tid t i ∉ σ.out.dom) :
    (V.view i, p (.thr i)) ∈ (data t σ f p).postS (R.semUp sem) (R.upS fun _ => Sp) i E := by
  cases i with
  | inr u =>
    rw [empty_part hp hi hn (mainAbsent h.rel.corr)]
    exact ⟨(R.eraseP_emp (Fml := F)).symm ▸ hm.stopped hn ho, R.cur_emp _⟩
  | inl a =>
    change a ∉ σ.pool.dom at hn
    change p (.thr (.inl a)) ∈ R.semUp sem ((data t σ f p).qf a) (V.view (.inl a))
    by_cases ht : a ∈ σ.th.dom
    · obtain ⟨⟨q, st⟩, e⟩ := FMap.mem_dom_iff.mp ht
      cases st with
      | running => exact (hn ((h.rel.corr.run _ _ _ e).1 rfl)).elim
      | stopped r =>
        have hj := thr_mem_wslots.mpr hi
        have ep : R.eraseP (p (.thr (.inl a))) = r := by
          rw [hp.slot _ hj (by simp), source, tid, ite_eq_right hn, Cfg.part_ent_of e]
          rfl
        have cur := current hp hj ep (h.cur.ent _ _ _ e)
        have eu : untid t a = Sum.inl a := untid_tid h.rel.corr hi
        simp only [data, e, Option.map_some, Option.getD_some]
        exact ⟨ep.symm ▸ hf.good.stopped _ _ _ e, eu ▸ cur⟩
    · rw [empty_part hp hi hn ht]
      simp only [data, FMap.val_eq_none ht, Option.map_none, Option.getD_none, ite_eq_right hn]
      exact ⟨(R.eraseP_emp (Fml := F)).symm ▸ hd a (St.inl_mem_threads.mp hi) hn ht, R.cur_emp _⟩

omit [Infinite A] in
private theorem forget_stop
    (κ : (thrSig A S).Ret (.inr .stop) → Tree (thrSig A S).R X) :
    Tree.node ⟨.inr .stop, PUnit.unit⟩ κ = Tree.forget (Machine.stopTree A F S X) := by
  refine Eq.trans ?_ (Tree.forget_node (𝔸 := A) (S := S) (Fml := F) (X := X)
    (.inr .stop) PUnit.unit (fun _ => ⊥)).symm
  congr 1
  funext b
  exact PEmpty.elim b

theorem thread (h : RInv R sem t g D (s, V) m σ) (hf : FitsAt sem σ g (R.erase m, τ))
    (hp : Decomposition R t g s σ (m, τ) p) (hm : MainPost M sem Q Sp t D σ)
    (hd : Detached sem f s σ) (hD : D ⊆ E) (hV : supp V ⊆ E)
    {i : Thr A} {tr : Tree (thrSig A S).R X} (e : s.tree i = some tr) :
    tr = Tree.forget ((data t σ f p).ct i) ∧
      RSafeX R.MR (R.semUp sem) (fun _ => none) (wpostQ (R.upQ fun _ => Q) i)
        ((data t σ f p).postS (R.semUp sem) (R.upS fun _ => Sp) i)
        E (V.view i) ((data t σ f p).ct i) (p (.thr i)) := by
  have hi := St.mem_threads.mpr ⟨tr, e⟩
  have hv := (V.supp_view_subset i).trans hV
  rcases h.rel.corr.tree i tr e with ⟨c, q, he, rfl⟩ | ⟨hn, ho⟩
  · have hc : (data t σ f p).ct i = c := by simp [data, he]
    rw [hc]
    exact ⟨rfl, rSafeX_none_iff.mpr (live h hf hp hm hD hV hi he)⟩
  rcases ho with ⟨ho, κ, rfl⟩ | ⟨x, q, ho, rfl⟩
  · have hc : (data t σ f p).ct i = Machine.stopTree A F S X := by
      simp [data, FMap.val_eq_none hn, FMap.val_eq_none ho]
    rw [hc]
    exact ⟨forget_stop κ, rSafeX_stop (Machine.stopTree_supports _) hv (stopped h hf hp hm hd hi hn ho)⟩
  · have ei : i = Thr.main := h.rel.corr.tid_inj hi (St.main_mem_threads s)
      (h.rel.corr.out _ (FMap.mem_dom_of_eq_some ho))
    subst i
    have hc : (data t σ f p).ct Thr.main = Tree.ret x := by
      simp [data, FMap.val_eq_none hn, ho]
    rw [hc, empty_part hp hi hn (mainAbsent h.rel.corr)]
    have hx := supports_mono hD (Tree.supports_ret_iff.mp (h.rel.corr.sup _ _ e))
    refine ⟨(Tree.forget_ret x).symm, rSafeX_none_iff.mpr (rSafeD_ret_iff.mpr
      ⟨Tree.supports_ret_iff.mpr hx, hv, ?_, R.cur_emp _⟩)⟩
    exact (R.eraseP_emp (Fml := F)).symm ▸ hm.returned x q hn ho

end SSA.CASWorldBridge.Proofs
