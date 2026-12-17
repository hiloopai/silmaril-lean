module

public import Silmaril.Proofs.SSA.TotalRuns.Hereditary.Layer
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRCut.Thms

/-! At an exposed total layer a wait must lead to a strictly smaller wait.
For **Neel Krishnaswami**’s SC semantics, *ssa-v2*, concurrent total runs §10.4. -/

@[expose] public section
universe u
namespace SSA.TotalRuns.Hereditary.Proofs

open Pool SC.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}

variable {cl : Prop} {D U : Finset A} {σ τ : Cfg A S W F X} {i : A}
  {p g : Part A W F} {o : Option F} {c : Tree (thrSigF A F S).R X} {rk : A → Ordinal.{u}}

variable {z : Part A W F} {E : Pool.Env A W F X} {q : E.Q}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem locate (own : Owners σ) (frame : NoHeld g) (fit : FitsAt sem σ g z)
    {ℓ : A} {f : F} (held : σ.lk.val ℓ = some (f, .held)) :
    ∃ i c p b, σ.pool.val i = some (c, p) ∧ p.2.2.1.val ℓ = some b ∧ b.held = true ∧ b.fml = f := by
  have cell : z.2.2.1.val ℓ = some (LCell.full true f) := by rw [fit.agree.cells, held]; rfl
  obtain ⟨s, mem, b, hit, hy, same⟩ := fit.prod.held cell rfl
  have forbidden : ¬ NoHeld (σ.part g s) := fun h => Bool.noConfusion (hy.symm.trans (h _ _ hit))
  cases s with
  | thr i =>
    obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp (Cfg.thr_mem_slots.mp mem)
    rw [Cfg.part_thr_of ht] at hit
    exact ⟨i, c, p, b, ht, hit, hy, same⟩
  | tok i =>
    apply False.elim (forbidden ?_)
    change NoHeld (optTok W i _)
    cases σ.tok.val i <;> intro _ _ h <;> cases h
  | lock i =>
    apply False.elim (forbidden ?_)
    change NoHeld (((σ.lk.val i).map fun e => e.2.part).getD emp)
    cases h : σ.lk.val i with
    | none => exact noHeld_emp
    | some entry =>
      obtain ⟨f, r | _⟩ := entry
      · exact own.table.free _ _ _ h
      · exact noHeld_emp
  | ent i =>
    apply False.elim (forbidden ?_)
    change NoHeld (((σ.th.val i).map fun e => e.2.part).getD emp)
    cases h : σ.th.val i with
    | none => exact noHeld_emp
    | some entry =>
      obtain ⟨f, _ | r⟩ := entry
      · exact noHeld_emp
      · exact own.table.stopped _ _ _ h
  | out i =>
    apply False.elim (forbidden ?_)
    change NoHeld (((σ.out.val i).map Prod.snd).getD emp)
    cases h : σ.out.val i with
    | none => exact noHeld_emp
    | some entry => exact own.sent _ _ _ h
  | rest => exact (forbidden own.rest).elim
  | env => exact (forbidden frame).elim

/-- A specific live thread must discharge a handle or a held lock at level n. -/
private def Owes (lvl : F → ℕ) (o : Option F) (p : Part A W F) (n : ℕ) : Prop :=
  (∃ f, o = some f ∧ n = lvl f) ∨
  ∃ ℓ b, p.2.2.1.val ℓ = some b ∧ b.held = true ∧ n = lvl b.fml

private theorem waitOwner (nb : ∀ a w, M.step a w ≠ some ∅)
    (own : Owners σ) (frame : NoHeld g) (fit : FitsAt sem σ g z)
    (ht : σ.pool.val i = some (c, p)) (ready : Ready M sem lvl True D (σ.tok.val i) (rk i) c p)
    (wait : Waits M D σ z c) :
    ∃ j d r n, σ.pool.val j = some (d, r) ∧ Owes lvl (σ.tok.val j) r n ∧
      ∀ k, Owes lvl (σ.tok.val i) p k → n < k := by
  obtain ⟨Q, Sp, m, O, V, β, _, _, ct, inv, head⟩ := ready
  have decrease (n) (below : SSA.Below n m O) : ∀ k, Owes lvl (σ.tok.val i) p k → n < k := by
    rintro k (⟨f, ho, rfl⟩ | ⟨ℓ, b, h, held, rfl⟩)
    · rw [ct.level trivial f ho] at below
      exact WithTop.coe_lt_coe.mp below.1
    exact below.2 _ ((inv trivial).mem h held)
  cases wait with
  | act _ safe empty =>
    obtain ⟨B, b, w, act, fresh⟩ := not_waits_act nb safe D
    exact (empty B b w act fresh).elim
  | @join a κ f eq run =>
    obtain ⟨f', p₀, part, lower, _⟩ := head.join _ _ eq
    obtain ⟨e, _, whole⟩ := fit.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
    rw [Cfg.part_thr_of ht] at whole
    have tag := hdl_sub ((Sub.of_join_right part).trans (Sub.of_join_left whole))
    rw [fit.agree.hdls, run] at tag
    have same : f = f' := Excl.mk.inj (Option.some.inj tag)
    obtain ⟨live, tok⟩ := own.table.running _ _ run
    obtain ⟨⟨d, r⟩, hd⟩ := FMap.mem_dom_iff.mp live
    exact ⟨a, d, r, _, hd, .inl ⟨f, tok, congrArg lvl same.symm⟩, decrease _ (lower trivial)⟩
  | @acquire ℓ κ f eq held =>
    obtain ⟨b, p₀, _, part, lower, _⟩ := head.acquire _ _ eq
    obtain ⟨e, hit, _⟩ := lock_of_cell fit ht part
    have same := (Prod.mk.inj (Option.some.inj (hit.symm.trans held))).1
    obtain ⟨j, d, r, b', hd, hb, hh, form⟩ := locate own frame fit held
    exact ⟨j, d, r, _, hd, .inr ⟨ℓ, b', hb, hh, congrArg lvl (same.trans form.symm)⟩, decrease _ (lower trivial)⟩

theorem dead_empty (nb : ∀ a w, M.step a w ≠ some ∅)
    (own : Owners σ) (frame : NoHeld (E.part q)) (ok : Ok M sem E (D, σ, q))
    (ready : ∀ i c p, σ.pool.val i = some (c, p) → Ready M sem lvl True D (σ.tok.val i) (rk i) c p)
    (dead : (sys M sem E).Dead (D, σ, q)) : σ.pool.dom = ∅ := by
  obtain ⟨z, fit⟩ := ok.fits
  have next (i c p) (ht : σ.pool.val i = some (c, p)) :=
    waitOwner nb own frame fit ht (ready i c p ht) (waits_of_dead dead fit ok.nofault ht)
  have impossible (n) : ∀ j d r, σ.pool.val j = some (d, r) → ¬ Owes lvl (σ.tok.val j) r n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j d r ht loan
      obtain ⟨i, c, p, k, hit, owes, drop⟩ := next j d r ht
      exact ih k (drop n loan) i c p hit owes
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨⟨c, p⟩, hit⟩ := FMap.mem_dom_iff.mp hi
  obtain ⟨j, d, r, n, live, owes, _⟩ := next i c p hit
  exact impossible n j d r live owes

end SSA.TotalRuns.Hereditary.Proofs
