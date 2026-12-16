module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs
public import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Parent

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8.Proofs

open Nom SepAlg Pool
open Outbox.N5 (part occupied Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {D : Finset A} {l : A} {P : Finset A → Set (Val A × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

variable {σ τ : Config A} {a i j t : A} {k k' : Count A} {u v : ℕ}
  {g z : Resources A} {B N : Finset A}

variable {p r : Resources A} {I : Finset A} {f₁ n : ℕ} {T : Table A} {o : Option (Std.Fml A)}

private theorem spawn_step {f : A → Code A}
    (ht : σ.pool.val t = some (spawn l a (occupied l) f, p)) (hj : Join (share a (occupied l)) r p)
    (sh : Shadow σ T t o a I) (hl : Lock σ l a k) (hc : Covers σ t I) (hs : Step M sem σ g t B N τ) :
    ∃ i p', i ≠ t ∧ σ.th.val i = none ∧ τ.pool.val t = some (f i, p') ∧
      Join r (handle l a i) p' ∧ Worker τ l a i k 0 5 ∧ Shadow τ T t o a (insert i I) ∧
      Lock τ l a k ∧ Covers τ t (insert i I) ∧ ∀ j, j ≠ t → j ≠ i → View σ τ j := by
  obtain ⟨pc, pp, pp', _, i, _, _, _, _, hm, hsplit, hi, _, act, _, _, rfl⟩ := hs.fork_inv ht
  change pc = share a (occupied l) at hm
  subst pc
  have eq := join_cancel (join_comm hsplit) (join_comm hj)
  subst pp
  have hn : i ≠ t := fun e => hi (e.symm ▸ FMap.mem_dom_of_eq_some ht)
  cases act with
  | fork _ _ hth hdl =>
    refine ⟨i, pp', hn, hth, FMap.val_insert_self .., hdl,
      .waiting ⟨FMap.val_insert_self .., FMap.val_insert_self ..⟩
        ((FMap.val_insert_of_ne _ hn _).trans (FMap.val_insert_self ..)), ?_, hl, ?_, ?_⟩
    · exact sh.spawn hth rfl rfl rfl (fun _ hn => FMap.val_insert_of_ne _ hn _)
        (fun _ hn => FMap.val_insert_of_ne _ hn _)
    · intro j hjt hji
      simp only [Finset.mem_insert, not_or] at hji
      exact (FMap.val_insert_of_ne _ hjt _).trans ((FMap.val_insert_of_ne _ hji.1 _).trans (hc j hjt hji.2))
    · intro j hjt hji
      exact ⟨(FMap.val_insert_of_ne _ hjt _).trans (FMap.val_insert_of_ne _ hji _),
        FMap.val_insert_of_ne _ hji _, FMap.val_insert_of_ne _ hji _⟩

private theorem join_step {c : Code A}
    (ht : σ.pool.val t = some (joinN i c, p)) (hj : Join r (handle l a i) p)
    (hi : i ≠ t) (sh : Shadow σ T t o a (insert i I)) (w : Worker σ l a i k u f₁)
    (hl : Lock σ l a k) (hc : Covers σ t (insert i I)) (hs : Step M sem σ g t B N τ) :
    ∃ p', u = 1 ∧ f₁ = 0 ∧ Shadow τ T t o a I ∧ τ.pool.val t = some (c, p') ∧
      Join r (share a (occupied l)) p' ∧ Lock τ l a k ∧ Covers τ t I ∧
      ∀ j, j ≠ t → j ≠ i → View σ τ j := by
  obtain ⟨q, p', _, _, _, act, rfl⟩ := hs.join_inv ht
  cases act with
  | join _ Q _ hd htable hq =>
    rcases w.table with running | ⟨hw, hem, htok, hu, hf⟩
    · cases (Prod.mk.inj (Option.some.inj (running.1.symm.trans htable))).2
    · obtain ⟨rfl, eq⟩ := Prod.mk.inj (Option.some.inj (htable.symm.trans hw))
      have he := ThrE.stopped.inj eq
      subst q
      rw [join_cancel hd hj] at hq
      refine ⟨p', hu, hf, sh.join hi htok rfl rfl rfl rfl rfl, FMap.val_insert_self .., hq, hl, ?_, ?_⟩
      · intro j hjt hj
        refine (FMap.val_insert_of_ne _ hjt _).trans ?_
        by_cases e : j = i
        · subst j; exact hem
        · exact hc j hjt (by simp [e, hj])
      · exact fun j hjt hji => ⟨FMap.val_insert_of_ne _ hjt _, rfl, FMap.val_erase_of_ne _ hji⟩

theorem Phase.parent (h : Phase σ l a t k I n) (hl : Lock σ l a k) (hc : Covers σ t I)
    (sh : Shadow σ T t o a I) (hs : Step M sem σ g t B N τ) :
    ∃ m, n = m+1 ∧ Stage T l t o τ m := by
  cases h with
  | first eq ht =>
    obtain ⟨i, _, hn, _, ht', hj, w, sh', hl', hc', _⟩ := spawn_step ht (halves a _) sh hl hc hs
    exact ⟨15, rfl, .active hl' (.second hn ht' hj (eq.symm ▸ w)) hc' sh'⟩
  | @second i p f hn ht hj w =>
    obtain ⟨j, _, hn', hth, ht', hj', w', sh', hl', hc', other⟩ := spawn_step ht hj sh hl hc hs
    have ne : i ≠ j := by
      rintro rfl
      rcases w.table with h | h <;> cases hth.symm.trans h.1
    have hw := w.transport (other i hn ne) (fun _ => rfl)
    rw [Finset.pair_comm] at hc' sh'
    exact ⟨4+f+5, by omega, .active hl' (.both hn hn' ne ht' hj' hw w' rfl) hc' sh'⟩
  | @both i j p u v f f' hn hn' ne ht hj w w' eq =>
    obtain ⟨_, rfl, rfl, sh', ht', hj', hl', hc', other⟩ := join_step ht (join_comm hj) hn sh w hl hc hs
    exact ⟨3+f', by omega, .active hl'
      (.last hn' ht' (join_comm hj') (w'.transport (other _ hn' ne.symm) (fun _ => rfl)) eq) hc' sh'⟩
  | last hn ht hj w eq =>
    obtain ⟨p, rfl, rfl, sh', ht', hj', hl', hc', _⟩ := join_step (I := ∅) ht hj hn sh w hl hc hs
    have ep := join_func hj' (halves a _)
    subst p
    exact ⟨2, rfl, .active hl' (.finish eq ht') hc' sh'⟩
  | finish eq ht =>
    obtain ⟨r, p, _, _, _, act, rfl⟩ := hs.destroy_inv ht
    cases act with
    | destroy _ R _ hj hlock hr =>
      cases ho : k.2 with
      | some _ => rw [hl, ho] at hlock; cases (Prod.mk.inj (Option.some.inj hlock)).2
      | none =>
        rw [hl, ho, eq] at hlock
        obtain ⟨eqF, er⟩ := Prod.mk.inj (Option.some.inj hlock)
        subst R
        have er' := LockE.free.inj er
        subst r
        rw [join_cancel hj (join_comm (join_emp _))] at hr
        have ep := join_func hr (join_comm (join_emp _))
        subst p
        refine ⟨1, rfl, ?_⟩
        have e : (σ.withTbl (σ.toTbl.lkDel a)).setThr t (read l Tree.ret) (part l (.num 2)) =
            Cfg.one T t (read l Tree.ret) (part l (.num 2)) o := by
          refine Cfg.ext' sh.toExterior.done ?_ (funext fun j => sh.tok j (by simp)) sh.out sh.rest
          funext j
          by_cases he : j = t
          · subst j; exact (FMap.val_insert_self ..).trans (FMap.val_single_self ..).symm
          · exact (FMap.val_insert_of_ne _ he _).trans ((hc _ he (by simp)).trans (FMap.val_single_of_ne he _).symm)
        exact e.symm ▸ Stage.read

end SSA.Refinement.NaturalOrder.N8.Proofs
