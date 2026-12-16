module

public import Silmaril.Proofs.SSA.RAVPool.Table
public import Silmaril.Proofs.SSA.RAVPool.Action

public section

namespace SSA.RAV.OpenPool.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W U F X : Type} [NomSepAlg A W] [NomSepAlg A U] [Nominal A F] [Nominal A X]
  {M : Machine A S W}
  {H : Over M U} {sem : F → Set (Part A W F)} {s s' : Cfg A S W F X}
  {g : Part A W F} {t : A} {r r' : Store A U} {D B N : Finset A}

omit [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
theorem threadTable {c c' : Tree (thrSigF A F S).R X} {p q : Part A W F}
    {T : Tbl A W F} {l : Pool.Lbl A W F}
    (ht : s.pool.val t = some (c, p)) (h : TAct sem s.toTbl p l T q) :
    Route (tableFlow s.toTbl (.thr t) l) (footprint s g)
      (footprint ((s.withTbl T).setThr t c' q) g) := by
  rw [setThr]
  exact table (by simp) (by simp) (congrArg Prod.fst (Cfg.part_thr_of ht)) h

omit [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
theorem returnRoute {x : X} {p : Part A W F} (hf : Fits sem s g)
    (ht : s.pool.val t = some (Tree.ret x, p)) :
    Route (.send (.thr t) (.out t)) (footprint s g) (footprint ((s.dropThr t).putOut t x p) g) := by
  obtain ⟨_, hfit⟩ := hf
  have ho := FMap.not_mem_dom_iff.mp (Finset.disjoint_left.mp hfit.out (FMap.mem_dom_of_eq_some ht))
  rw [putOut, dropThr, Function.update_comm (by simp : Slot.thr t ≠ .out t)]
  apply Route.send (by simp) (by simp [footprint, Cfg.part, ho]; rfl)
  rw [footprint, Cfg.part_thr_of ht]
  exact join_comm (join_emp p.1)

theorem liftNext (hs : Step M sem s g t B N s') (hg : GoodRev M sem D s g)
    (hr : Aligned H D (footprint s g) r) (hd : Disjoint B D) :
    ∃ r', Next H sem s g t r B N s' r' ∧ Aligned H (D ∪ N) (footprint s' g) r' := by
  have go (f : Flow A) (hn : f ≠ .quiet) (hc : Control s t B f)
      (hf : Route f (footprint s g) (footprint s' g)) :
      ∃ r', Next H sem s g t r B N s' r' ∧ Aligned H (D ∪ N) (footprint s' g) r' := by
    obtain ⟨r', hx, ha⟩ := realize hr hf (fun he => (hn he).elim)
    exact ⟨r', .control hs hc hx, mono ha Finset.subset_union_left⟩
  cases hs with
  | @base k v κ p e z B b w h ht hf hj ha hq =>
    exact base ht hf hj ha hq hg hr hd
  | @fork P Q κ p pc pp pp' z a T ht _ _ hj ha _ hact _ _ =>
    refine go (.send (.thr t) (.thr a)) (by simp) (.node ht ⟨a, rfl, rfl⟩) ?_
    cases hact with
    | fork _ _ he hj' =>
      have hn : t ≠ a := fun e => ha (e ▸ FMap.mem_dom_of_eq_some ht)
      rw [setTok, setThr]
      change Route _ _ (Function.update
        (footprint ((s.withTbl (s.toTbl.thIns a (Q, .running))).setThr a (κ (.inr .unit)) pc) g)
        (.thr t) pp'.1)
      rw [setThr, thIns]
      have he0 : (ThrE.running : ThrE (Part A W F)).part.1 = footprint s g (.ent a) := by
        simp [footprint, Cfg.part, he, ThrE.part]
      rw [he0, Function.update_eq_self]
      apply Route.send (by simpa using hn) (by simp [footprint, Cfg.part, FMap.not_mem_dom_iff.mp ha]; rfl)
      rw [tokenRight hj' rfl, footprint, Cfg.part_thr_of ht]
      exact join_comm hj.1
  | @stop κ p Q ht _ he _ =>
    refine go (.send (.thr t) (.ent t)) (by simp)
      (.node ht (by simp [nodeFlow, FMap.mem_dom_of_eq_some he])) ?_
    rw [dropTok, dropThr, thIns]
    apply Route.send (by simp) (by rw [footprint, Cfg.part_ent_of he]; rfl)
    rw [footprint, Cfg.part_thr_of ht]
    exact join_comm (join_emp p.1)
  | @stopRest κ p w Q ht _ _ he hj =>
    refine go (.take .rest (.thr t)) (by simp)
      (.node ht (by simp [nodeFlow, FMap.not_mem_dom_iff.mpr he])) ?_
    rw [dropTok, setRest, dropThr]
    apply Route.take (by simp)
    have ht' : footprint s g (.thr t) = p.1 := congrArg Prod.fst (Cfg.part_thr_of ht)
    rw [ht']
    exact join_comm hj.1
  | @ret x p ht =>
    refine go (.send (.thr t) (.out t)) (by simp) (.ret ht) ?_
    exact returnRoute hg.fits ht
  | @join a κ p pq p' T ht h =>
    exact go (.take (.thr t) (.ent a)) (by simp) (.node ht rfl) (threadTable ht h)
  | @detach a κ p p' T ht h =>
    exact go .idle (by simp) (.node ht rfl) (threadTable ht h)
  | @newlock R κ p q p' l T ht h =>
    exact go (.send (.thr t) (.lock l)) (by simp) (.node ht ⟨l, rfl, rfl⟩) (threadTable ht h)
  | @acquire l κ p q p' T ht h =>
    exact go (.take (.thr t) (.lock l)) (by simp) (.node ht rfl) (threadTable ht h)
  | @release l κ p q p' T ht h =>
    exact go (.send (.thr t) (.lock l)) (by simp) (.node ht rfl) (threadTable ht h)
  | @destroy l κ p q p' T ht h =>
    exact go (.take (.thr t) (.lock l)) (by simp) (.node ht rfl) (threadTable ht h)

end SSA.RAV.OpenPool.Proofs
