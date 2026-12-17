module

public import Silmaril.SSA.DeterministicThroughBind.Defs
import Silmaril.Proofs.SSA.DeterministicThroughBind.Safety
import Silmaril.Proofs.SSA.DeterministicThroughBind.Waiting
import Silmaril.SSA.Refinement.LocalOutcomes.Thms

/-! Two runs in Neel Krishnaswami's standard heap. Return at the parent and
release at the child precede the child's nondeterministic choice in both runs.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.DeterministicThroughBind.Lock.Proofs

open Nom SepAlg Pool Refinement.OpenLock
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A]
  {ℓ t : A} {x : X} {D : Finset A} {p : Resource A}

local notation "mach" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "meaning" => Std.Fml.sem
local notation "R" => Standard.emptyInv A

variable {E : Pool.Env A (Heap A) (Std.Fml A) X}
  {T : Tbl A (Heap A) (Std.Fml A)} {o : Option (Std.Fml A)} {q : E.Q}
  {σ τ : Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) X}
  {u : Finset A × Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) X × E.Q}

private theorem advance {i : A} {N : Finset A}
    (path : (sys mach meaning E).SReach u (D, σ, q)) (fit : Fits meaning σ (E.part q))
    (st : Step mach meaning σ (E.part q) i ∅ N τ) :
    ∃ K, (sys mach meaning E).SReach u (K, τ, q) ∧ Fits meaning τ (E.part q) :=
  ⟨_, path.tail (.mk fit.choose_spec st (Finset.disjoint_empty_left _)), st.fits fit⟩

private theorem choose [Nominal A X] {a : A} {c : Code A X}
    (val : σ.pool.val a = some (finish A X, p)) (fit : Fits meaning σ (E.part q))
    (hc : c = stopN (fun _ => ⊥) ∨ c = ⊥) :
    ∃ N, Step mach meaning σ (E.part q) a ∅ N (σ.setThr a c p) := by
  let C := (Std.modelD16 A).flipS
  let k := C.pick (stopN (fun _ => ⊥) : Code A X) ⊥
  obtain ⟨z, hz⟩ := fit
  obtain ⟨_, rest, _⟩ := hz.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some val))
  have j := hz.thr_join val rest
  have ht : σ.pool.val a =
      some (Tree.node (⟨.inl C.ch.kind, C.ch.arg⟩ : (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).Act) k, p) := by
    rw [val, finish, Machine.Sched.thrF_op_bind]
  obtain ⟨b, step, pick⟩ : ∃ b, (mach).ActStep C.ch z.1 ∅ b z.1 ∧ k b = c := by
    rcases hc with rfl | rfl
    · exact ⟨C.l, ⟨_, C.step_eq _, Or.inl rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩,
        C.pick_l _ _⟩
    · exact ⟨C.r, ⟨_, C.step_eq _, Or.inr rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩,
        C.pick_r _ _⟩
  exact ⟨_, pick ▸ Step.base (sem := meaning) ht rest j step (part_join_iff.mp j).1⟩

private theorem alternatives [Nominal A X] {a : A}
    (path : (sys mach meaning E).SReach u (D, σ, q)) (fit : Fits meaning σ (E.part q))
    (val : σ.pool.val a = some (finish A X, share ℓ false)) (alone : σ.pool.dom = {a})
    (tok : σ.tok.val a = some (ticket ℓ)) (tab : σ.th.val a = some (ticket ℓ, .running)) :
    (∃ K ρ, (sys mach meaning E).SReach u (K, ρ, q) ∧ ρ.pool.dom = ∅) ∧ (sys mach meaning E).Div u := by
  constructor
  · obtain ⟨_, left⟩ := choose val fit (.inl rfl)
    obtain ⟨_, path', fit'⟩ := advance path fit left
    let σ' := σ.setThr a (stopN fun _ => ⊥) (share ℓ false)
    have stop := Step.stop (M := mach) (sem := meaning) (σ := σ') (g := E.part q)
      (FMap.val_insert_self ..) tok tab (show share ℓ false ∈ meaning (ticket ℓ) from rfl)
    obtain ⟨K, path'', _⟩ := advance path' fit' stop
    refine ⟨K, _, path'', ?_⟩
    change (insert a σ.pool.dom).erase a = ∅
    simp [alone]
  · obtain ⟨_, right⟩ := choose val fit (.inr rfl)
    obtain ⟨_, path', _⟩ := advance path fit right
    exact .of_sreach path' (.of_bot ⟨a, _, FMap.val_insert_self ..⟩)

private theorem worker_runs [Nominal A X] {a : A}
    (path : (sys mach meaning E).SReach u (D, σ, q)) (fit : Fits meaning σ (E.part q))
    (val : σ.pool.val a = some (worker ℓ, share ℓ false)) (alone : σ.pool.dom = {a})
    (tok : σ.tok.val a = some (ticket ℓ)) (tab : σ.th.val a = some (ticket ℓ, .running))
    (free : σ.lk.val ℓ = some (R, .free emp)) :
    (∃ K ρ, (sys mach meaning E).SReach u (K, ρ, q) ∧ ρ.pool.dom = ∅) ∧ (sys mach meaning E).Div u := by
  obtain ⟨_, _, p, _, _, act⟩ := fit.choose_spec.acquire (cm := half false R) val rfl
    (join_comm (join_emp _)) free
  obtain ⟨F, held, _, eq⟩ := Held.of_acquire act fit.choose_spec.good
  rw [eq] at act
  have take := Step.acquire (M := mach) (g := E.part q) val act
  obtain ⟨_, r, hf⟩ := advance path fit take
  let σ' := (σ.withTbl (σ.toTbl.lkIns ℓ (F, .held))).setThr a (releaseN ℓ (finish A X)) p
  have ht : σ'.pool.val a = some (releaseN ℓ (finish A X), p) := FMap.val_insert_self ..
  have put := Step.release (M := mach) (g := E.part q) ht (held.release (FMap.val_insert_self ..))
  obtain ⟨_, r', hf'⟩ := advance r hf put
  refine alternatives r' hf' (FMap.val_insert_self ..) ?_ tok tab
  change insert a (insert a σ.pool.dom) = {a}
  simp [alone]

theorem together_runs [Nominal A X] (fit : Fits meaning (Cfg.one T t (together ℓ x) (whole ℓ) o) (E.part q)) :
    let start := (D, Cfg.one T t (together ℓ x) (whole ℓ) o, q)
    (∃ K ρ, (sys mach meaning E).SReach start (K, ρ, q) ∧ ρ.pool.dom = ∅) ∧ (sys mach meaning E).Div start := by
  let σ := Cfg.one T t (together ℓ x) (whole ℓ) o
  have holds := must_hold fit
  obtain ⟨z, hz⟩ := fit
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (insert t (D ∪ supp z.1 ∪ T.th.dom ∪ z.2.2.2.dom))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at ha
  obtain ⟨ne, ⟨⟨hD, hw⟩, ht⟩, htoks⟩ := ha
  have main : σ.pool.val t = some (together ℓ x, whole ℓ) := FMap.val_single_self ..
  obtain ⟨p, st⟩ := LocalOutcomes.fork_step (M := mach) (i := a) hz main
    (Std.precise _) rfl (halves ℓ) (fun h => ne (Finset.mem_singleton.mp h))
    (Finset.notMem_empty _) (FMap.val_eq_none ht) htoks
  let τ := (((σ.setThr a (worker ℓ) (share ℓ false)).withTbl
    (T.thIns a (ticket ℓ, .running))).setThr t (unlock ℓ x) p).setTok a (ticket ℓ)
  have fork : (sys mach meaning E).step (D, σ, q) (D ∪ {a} ∪ supp z.1, τ, q) :=
    .mk hz st (Finset.disjoint_singleton_left.mpr fun h => (Finset.mem_union.mp h).elim hD hw)
  have par : τ.pool.val t = some (unlock ℓ x, p) := FMap.val_insert_self ..
  obtain ⟨b, hb⟩ : ∃ b, Join (hdl (Heap A) b (ticket ℓ)) (share ℓ true) p := by
    obtain ⟨pc, pp, pp', _, b, _, _, _, _, hpc, split, _, _, act, _, _, eq⟩ := st.fork_inv main
    obtain rfl : pc = share ℓ false := hpc
    obtain rfl : pp = share ℓ true := join_cancel (join_comm split) (join_comm (halves ℓ))
    have e := congrArg (fun ρ => ρ.pool.val t) eq
    simp only [Cfg.setTok, Cfg.setThr, FMap.val_insert_self, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨_, e.2.symm ▸ join_comm act.fork_inv.2.1⟩
  have hf := st.fits ⟨_, hz⟩
  have unheld := join_cell_of_not_mem (ℓ := ℓ) (half false R) (z := hdl (Heap A) b (ticket ℓ))
    (Finset.notMem_empty _)
  obtain ⟨v, hv⟩ : ∃ v, Held meaning ℓ R emp p v :=
    ⟨_, half true R, _, _, rfl, rfl, hb, rfl, join_comm (join_emp _), unheld⟩
  have release := Step.release (M := mach) (g := E.part q) par (hv.release (T := τ.toTbl) holds)
  obtain ⟨_, r, hf'⟩ := advance (Relation.ReflTransGen.single fork) hf release
  let ζ := (τ.withTbl (τ.toTbl.lkIns ℓ (R, .free emp))).setThr t (Tree.ret x) v
  have ret := Step.ret (M := mach) (sem := meaning) (g := E.part q) (σ := ζ) (FMap.val_insert_self ..)
  obtain ⟨_, r', hf''⟩ := advance r hf' ret
  refine worker_runs (a := a) (ℓ := ℓ) r' hf'' ?_ ?_ (FMap.val_insert_self ..)
    (FMap.val_insert_self ..) (FMap.val_insert_self ..)
  · exact (FMap.val_erase_of_ne _ ne).trans ((FMap.val_insert_of_ne _ ne _).trans
      ((FMap.val_insert_of_ne _ ne _).trans (FMap.val_insert_self ..)))
  · change (insert t (insert t (insert a ({t} : Finset A)))).erase t = {a}
    ext i
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind

end SSA.DeterministicThroughBind.Lock.Proofs
