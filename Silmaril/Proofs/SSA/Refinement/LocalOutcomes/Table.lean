module

public import Silmaril.SSA.Refinement.LocalOutcomes.Defs
import Silmaril.Proofs.SSA.Refinement.LocalOutcomes.Base
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed.Thms

/-! **Neel Krishnaswami**'s `PoolClosed.can_*` slot and table arguments
adapted to the single-node hypotheses of refinement §4.11 (T).
See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Pool.LocalOutcomes.Proofs

open Nom SepAlg Machine
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {p g z : Part 𝔸 W Fml}
  {c : Tree (thrSigF 𝔸 Fml S).R X}

variable {Q P : Fml} {i : 𝔸} {q r e : Part 𝔸 W Fml}

theorem fork_step {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p))
    (prec : Precise sem P) (hq : q ∈ sem P) (hj : Join q r p)
    (live : i ∉ σ.pool.dom) (out : i ∉ σ.out.dom) (tab : σ.th.val i = none) (tok : i ∉ z.2.2.2.dom) :
    ∃ r', Step M sem σ g t {i} {i}
      ((((σ.setThr i (κ (.inr PUnit.unit)) q).withTbl (σ.toTbl.thIns i (Q, .running))).setThr t
        (κ (.inl i)) r').setTok i Q) := by
  obtain ⟨_, _, pe⟩ := rest hf ht
  have fresh : i ∉ z.2.1.dom := FMap.not_mem_dom_iff.mpr (by rw [hf.agree.hdls, tab]; rfl)
  obtain ⟨_, _, full⟩ := join_assoc (join_comm hj) pe
  obtain ⟨r', h, _⟩ := join_xchg full (join_hdl_of_not_mem Q fresh)
  exact ⟨r', Step.fork ht prec hq hj live out (TAct.fork i Q tab h) hf.prod tok⟩

theorem newlock_step {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, P⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (Tree.node ⟨.inr .newlock, P⟩ κ, p))
    (prec : Precise sem P) (hq : q ∈ sem P) (hj : Join q r p) (tab : σ.lk.val i = none) :
    ∃ r', Step M sem σ g t {i} {i}
      ((σ.withTbl (σ.toTbl.lkIns i (P, .free q))).setThr t (κ i) r') := by
  obtain ⟨_, _, pe⟩ := rest hf ht
  have fresh : i ∉ z.2.2.1.dom := FMap.not_mem_dom_iff.mpr (by rw [hf.agree.cells, tab]; rfl)
  obtain ⟨_, _, full⟩ := join_assoc (join_comm hj) pe
  obtain ⟨r', h, _⟩ := join_xchg full (join_cell_of_not_mem (LCell.full false P) fresh)
  exact ⟨r', Step.newlock ht (TAct.newlock i P q prec tab hq hj h)⟩

omit [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem lookup_handle (hf : FitsAt sem σ g z) (pe : Join p e z)
    (hj : Join q (hdl W i Q) p) : ∃ v, σ.th.val i = some (Q, v) := by
  have h := hdl_sub ((Sub.of_join_right hj).trans (Sub.of_join_left pe))
  rw [hf.agree.hdls] at h
  cases look : σ.th.val i with
  | none => simp [look] at h
  | some v =>
    rcases v with ⟨R, v⟩
    rw [look] at h
    obtain rfl := Excl.mk.inj (Option.some.inj h)
    exact ⟨v, rfl⟩

omit [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem lookup_cell {cl : LCell Fml} (hf : FitsAt sem σ g z) (pe : Join p e z)
    (hj : Join q (cell W i cl) p) :
    ∃ v, σ.lk.val i = some (cl.fml, v) ∧ z.2.2.1.val i = some (LCell.full v.isHeld cl.fml) ∧
      (cl.held = true → v.isHeld = true) := by
  have sub := (Sub.of_join_right hj).trans (Sub.of_join_left pe)
  obtain ⟨_, mem, _⟩ := cell_sub sub
  cases look : σ.lk.val i with
  | none => rw [hf.agree.cells, look] at mem; cases mem
  | some v =>
    rcases v with ⟨R, v⟩
    have hz : z.2.2.1.val i = some (LCell.full v.isHeld R) := by rw [hf.agree.cells, look]; rfl
    obtain ⟨rfl, held⟩ := cell_sub_full sub hz
    exact ⟨v, rfl, hz, held⟩

omit [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem lock_part (he : BigJoin (σ.part g) (σ.slots.erase (.thr t)) e)
    (hl : σ.lk.val i = some (Q, .free r)) : ∃ x, Join r x e := by
  have slot := Cfg.lock_mem_slots.mpr (FMap.mem_dom_of_eq_some hl)
  obtain ⟨x, _, j⟩ := he.take (Finset.mem_erase.mpr ⟨by simp, slot⟩)
  rw [Cfg.part_lock_of hl] at j
  exact ⟨x, j⟩

theorem table_step {k : ThrKind} {v : (thrSigF 𝔸 Fml S).Arg (.inr k)}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (Tree.node ⟨.inr k, v⟩ κ, p))
    (hp : Permitted M sem D (σ.tok.val t) p ⟨.inr k, v⟩) (E : Finset 𝔸)
    (nw : ¬ NodeWaits M σ z.1 ⟨.inr k, v⟩) : CanStep M sem E σ g t := by
  have plain : ∀ {N τ}, Step M sem σ g t ∅ N τ → CanStep M sem E σ g t :=
    fun h => ⟨_, _, _, h, Finset.disjoint_empty_left _⟩
  obtain ⟨e, he, pe⟩ := rest hf ht
  cases k with
  | fork =>
    obtain ⟨P, Q⟩ := v
    obtain ⟨prec, q, r, hq, hj⟩ := hp
    obtain ⟨a, fr⟩ := Infinite.exists_notMem_finset
      (E ∪ σ.pool.dom ∪ σ.out.dom ∪ σ.th.dom ∪ z.2.2.2.dom)
    simp only [Finset.mem_union, not_or] at fr
    obtain ⟨⟨⟨⟨fresh, live⟩, out⟩, tab⟩, tok⟩ := fr
    obtain ⟨_, st⟩ := fork_step (M := M) hf ht prec hq hj live out (FMap.val_eq_none tab) tok
    exact ⟨_, _, _, st, Finset.disjoint_singleton_left.mpr fresh⟩
  | newlock =>
    obtain ⟨prec, q, r, hq, hj⟩ := hp
    obtain ⟨a, fr⟩ := Infinite.exists_notMem_finset (E ∪ σ.lk.dom)
    simp only [Finset.mem_union, not_or] at fr
    obtain ⟨_, st⟩ := newlock_step (M := M) hf ht prec hq hj (FMap.val_eq_none fr.2)
    exact ⟨_, _, _, st, Finset.disjoint_singleton_left.mpr fr.1⟩
  | stop =>
    cases v
    obtain ⟨Q, tok, hq⟩ := hp
    have run := Cfg.tok_whole hf.prod tok
    cases th : σ.th.val t with
    | none =>
      obtain ⟨_, step⟩ := can_stopRest (M := M) hf ht tok hq th
      exact plain step
    | some st =>
      obtain ⟨R, st⟩ := st
      cases st with
      | stopped q => rw [hf.agree.stopped t R q th] at run; cases run
      | running =>
        obtain rfl := Excl.mk.inj (Option.some.inj (run.symm.trans (hf.agree.runs t R th)))
        exact plain (Step.stop ht tok th hq)
  | join =>
    obtain ⟨Q, q, hj⟩ := hp
    obtain ⟨st, th⟩ := lookup_handle hf pe hj
    cases st with
    | running => exact (nw ⟨Q, th⟩).elim
    | stopped r =>
      have slot := Cfg.ent_mem_slots.mpr (FMap.mem_dom_of_eq_some th)
      obtain ⟨_, _, j⟩ := he.take (Finset.mem_erase.mpr ⟨by simp, slot⟩)
      rw [Cfg.part_ent_of th] at j
      obtain ⟨_, merge, _⟩ := join_xchg hj pe
      obtain ⟨_, transfer, _⟩ := join_assoc' merge j
      exact plain (Step.join ht (TAct.join (𝔸 := 𝔸) v Q r hj th transfer))
  | detach =>
    obtain ⟨Q, q, hj, empty⟩ := hp
    obtain ⟨st, th⟩ := lookup_handle hf pe hj
    have hempty : st.part = emp := by
      cases st with
      | running => rfl
      | stopped r => exact empty r (hf.good.stopped v Q r th)
    exact plain (Step.detach ht (TAct.detach (𝔸 := 𝔸) v Q st hj empty th hempty))
  | acquire =>
    obtain ⟨cl, q, free, hj⟩ := hp
    obtain ⟨st, lk, hz, _⟩ := lookup_cell hf pe hj
    cases st with
    | held => exact (nw ⟨_, lk⟩).elim
    | free r =>
      obtain ⟨_, j⟩ := lock_part he lk
      obtain ⟨_, merge, whole⟩ := join_xchg hj pe
      obtain ⟨_, flip, frame⟩ := join_xchg merge (cell_flip whole hz (.inr rfl) true)
      obtain ⟨_, transfer, _⟩ := join_assoc' frame j
      exact plain (Step.acquire ht (TAct.acquire (𝔸 := 𝔸) v cl r free hj lk flip transfer))
  | release =>
    obtain ⟨cl, q, r, q', held, hj, hq, split⟩ := hp
    obtain ⟨st, lk, hz, hh⟩ := lookup_cell hf pe hj
    cases st with
    | free r => cases hh held
    | held =>
      obtain ⟨_, merge, whole⟩ := join_xchg hj pe
      obtain ⟨_, _, frame⟩ := join_assoc (join_comm split) merge
      obtain ⟨_, flip, _⟩ := join_xchg frame (cell_flip whole hz (.inl held) false)
      exact plain (Step.release ht (TAct.release (𝔸 := 𝔸) v cl r held hj lk hq split flip))
  | destroy =>
    obtain ⟨R, q, hj⟩ := hp
    obtain ⟨st, lk, hz, _⟩ := lookup_cell hf pe hj
    cases st with
    | held =>
      have full := cell_full_sub ((Sub.of_join_right hj).trans (Sub.of_join_left pe))
      cases congrArg LCell.held (Option.some.inj (hz.symm.trans full))
    | free r =>
      obtain ⟨_, j⟩ := lock_part he lk
      obtain ⟨_, merge, _⟩ := join_xchg hj pe
      obtain ⟨_, transfer, _⟩ := join_assoc' merge j
      exact plain (Step.destroy ht (TAct.destroy (𝔸 := 𝔸) v R r hj lk transfer))

end SSA.Pool.LocalOutcomes.Proofs
