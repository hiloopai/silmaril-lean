module

public import Silmaril.Proofs.SSA.RAVPool.Footprint

public section

namespace SSA.RAV.OpenPool.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  {W U F X : Type} [NomSepAlg A W] [NomSepAlg A U] [Nominal A F]
  {s : Cfg A S W F X} {g : Part A W F} {a : A}
  {p q : Part A W F} {T : Tbl A W F} {l : Pool.Lbl A W F} {sem : F → Set (Part A W F)}

/-- A handle, cell or run token contributes no memory. -/
theorem tokenRight {p q r : Part A W F} (hj : Join p q r) (he : q.1 = emp) : r.1 = p.1 :=
  join_func hj.1 (he.symm ▸ join_emp p.1)

omit [Infinite A] [NomSepAlg A W] in
private theorem same {f : Slot A → W} {i : Slot A} {x : W} (he : f i = x) :
    Function.update f i x = f := Function.update_eq_self_iff.mpr he.symm

theorem table {i : Slot A} (he : ∀ a, i ≠ .ent a) (hl : ∀ a, i ≠ .lock a)
    (hi : footprint s g i = p.1) (h : TAct sem s.toTbl p l T q) :
    Route (tableFlow s.toTbl i l) (footprint s g)
      (Function.update (footprint (s.withTbl T) g) i q.1) := by
  cases h with
  | fork a Q ha hj =>
    rw [thIns, same (i := .ent a) (by simp [footprint, Cfg.part, ha, ThrE.part]),
      tokenRight hj rfl, same hi]
    exact .idle _
  | stop a Q pq ha _ hj =>
    rw [tableFlow, ite_eq_left (FMap.mem_dom_of_eq_some ha), thIns]
    exact .send (he _) (by rw [footprint, Cfg.part_ent_of ha]; rfl)
      (by rw [hi]; exact join_comm hj.1)
  | join a Q pq hj ha hj' =>
    rw [thDel]
    apply Route.take (he a)
    rw [hi, tokenRight hj rfl, footprint, Cfg.part_ent_of ha]
    exact hj'.1
  | detach a Q e hj _ ha hz =>
    rw [thDel, same (i := .ent a) (by rw [footprint, Cfg.part_ent_of ha, hz]; rfl),
      ← tokenRight hj rfl, same hi]
    exact .idle _
  | newlock a R r _ ha _ hj hj' =>
    rw [lkIns]
    apply Route.send (hl a) (by simp [footprint, Cfg.part, ha]; rfl)
    rw [hi, tokenRight hj' rfl]
    exact join_comm hj.1
  | acquire a cl r _ hj ha hj₁ hj' =>
    rw [lkIns]
    apply Route.take (hl a)
    rw [hi, tokenRight hj rfl, ← tokenRight hj₁ rfl, footprint, Cfg.part_lock_of ha]
    exact hj'.1
  | release a cl r _ hj ha _ hj₁ hj' =>
    rw [lkIns]
    apply Route.send (hl a) (by rw [footprint, Cfg.part_lock_of ha]; rfl)
    rw [hi, tokenRight hj rfl, tokenRight hj' rfl]
    exact join_comm hj₁.1
  | destroy a R r hj ha hj' =>
    rw [lkDel]
    apply Route.take (hl a)
    rw [hi, tokenRight hj rfl, footprint, Cfg.part_lock_of ha]
    exact hj'.1

theorem envTable (h : EAct sem s.toTbl g l T q) :
    Route (tableFlow s.toTbl .env l) (footprint s g) (footprint (s.withTbl T) q) := by
  rw [changeEnv (s.withTbl T) g q]
  cases h with
  | fork a Q ht hj =>
    rw [tokenRight hj rfl]
    exact table (by simp) (by simp) rfl ht
  | stop a Q pq hj _ ht =>
    exact table (by simp) (by simp) (tokenRight hj rfl) ht
  | gone a Q pq hj ha _ =>
    rw [tableFlow, ite_eq_right (FMap.not_mem_dom_iff.mpr ha)]
    change Route .idle _ (Function.update (footprint s g) .env q.1)
    rw [same (tokenRight hj rfl)]
    exact .idle _
  | node _ ht => exact table (by simp) (by simp) rfl ht

theorem moveRoute {s' : Cfg A S W F X} {m : MvLbl A W F X} (h : Move sem s g m s' q) :
    Route (envFlow s m) (footprint s g) (footprint s' q) := by
  cases h with
  | quiet => rw [changeEnv s g q]; exact .quiet _ _
  | node ht _ => exact envTable ht
  | @cont _ t x p p' ho hj hj' =>
    rw [changeEnv _ g q, dropTok, dropOut]
    apply Route.take (by simp)
    have hh : footprint s g (.out t) = p.1 := congrArg Prod.fst (Cfg.part_out_of ho)
    rw [hh, ← tokenRight hj (tok s t)]
    exact hj'.1

end SSA.RAV.OpenPool.Proofs
