module

public import Silmaril.SSA.RunEffects.Bounds.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms

/-! Progress of a whole acquire and a stationary observer for a share.
Generalizes Neel Krishnaswami's held half in `lean/SSA/SC/Thread/PoolStuckLaw.lean`
and adapts his cell argument from `PoolSafe.lean` to decision 71 in *ssa-v2*. -/

public section

namespace SSA.RunEffects

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

open SepAlg

namespace Proofs

variable {ℓ : A} {R : F} {p₀ : Part A W F}

omit [∀ k, Nominal A (S.Arg k)] in
theorem not_nb_share {x : ℚ} (hx : 0 < x) (lt : x < 1) (hr : Precise sem R) :
    ¬ Nb M sem (fun _ => ∅) D (acquireN ℓ c) (cell W ℓ ⟨x, false, R, hx, lt.le⟩) := by
  intro nb
  let own : LCell F := ⟨x, false, R, hx, lt.le⟩
  let env : LCell F := ⟨1 - x, true, R, sub_pos.mpr lt, sub_le_self _ hx.le⟩
  have shares : Cell.cjoin env own (LCell.full true R) :=
    ⟨rfl, rfl, (sub_add_cancel 1 x).symm, fun h => Bool.noConfusion h.2, rfl⟩
  let K := D ∪ insert ℓ (supp R)
  have hl : ℓ ∈ K := Finset.mem_union_right _ (Finset.mem_insert_self ..)
  have hR : supp R ⊆ K := (Finset.subset_insert ℓ _).trans Finset.subset_union_right
  have st : Start (Pool.Env.still X (cell W ℓ env)) K (heldTbl ℓ R) ℓ
      (cell W ℓ own) none PUnit.unit :=
    ⟨Pool.Env.still_named (supp_subset (supports_cell hl hR)), hl,
      (start_held (X := X) (W := W) hl hl hR).tbl,
      supp_subset (supports_cell hl hR), fun _ h => (nomatch h), fun _ _ => rfl⟩
  let σ := Cfg.one (heldTbl ℓ R) ℓ (acquireN ℓ c) (cell W ℓ own) none
  have fit : FitsAt sem σ (cell W ℓ env) (cell W ℓ (LCell.full true R)) := by
    -- The table, its invariant and the outbox are unchanged from the half-share example.
    have half := fitsAt_held (t := ℓ) (ℓ := ℓ) hr (acquireN ℓ c)
    refine ⟨?_, half.agree, half.good, half.out⟩
    have slots : σ.slots = insert Slot.rest (insert Slot.env (insert (Slot.lock ℓ) {Slot.thr ℓ})) := by
      ext i
      simp [σ, Cfg.slots, Cfg.one, heldTbl, tokOne]
      tauto
    rw [slots]
    have h := BigJoin.singleton (σ.part (cell W ℓ env)) (Slot.thr ℓ)
    have th : σ.pool.val ℓ = some (acquireN ℓ c, cell W ℓ own) := FMap.val_single_self ..
    have lk : σ.lk.val ℓ = some (R, .held) := FMap.val_single_self ..
    rw [Cfg.part_thr_of th] at h
    have a := BigJoin.insert (i := Slot.lock ℓ) (by simp) h
      (by rw [Cfg.part_lock_of lk]; exact join_comm (join_emp _))
    have b := BigJoin.insert (i := Slot.env) (by simp) a (join_cell shares)
    exact BigJoin.insert (i := Slot.rest) (by simp) b (join_comm (join_emp _))
  exact nb (Pool.Env.still X (cell W ℓ env)) K PUnit.unit ℓ (heldTbl ℓ R) none Finset.subset_union_left st
    (stopOk_empty none) ⟨_, fit⟩ Observations.dead rfl PUnit.unit
    (stuckAt_acquire_held (R := R) (FMap.val_single_self _ _) (fun _ _ _ _ _ h => h))

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem enabled {T : Tbl A W F} {t : A} {o : Option F} {E : Pool.Env A W F X} {q : E.Q}
    (full : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (fit : Fits sem (Cfg.one T t (acquireN ℓ c) p o) (E.part q)) :
    ∃ v, (sys M sem E).step (D, Cfg.one T t (acquireN ℓ c) p o, q) v := by
  obtain ⟨_, hf⟩ := fit
  have ht : (Cfg.one T t (acquireN ℓ c) p o).pool.val t = some (acquireN ℓ c, p) :=
    FMap.val_single_self _ _
  obtain ⟨_, _, hp⟩ := Cfg.take_thr hf.prod ht
  obtain ⟨_, free⟩ := free_of_full hf.agree full hp
  obtain ⟨_, _, _, _, _, action⟩ := hf.acquire ht rfl full free
  exact ⟨_, .mk hf (.acquire ht action) (Finset.disjoint_empty_left _)⟩

theorem nb_acquire (hw : NomSepAlg.W1 A W)
    (full : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (sup : Supports (↑D : Set A) (acquireN ℓ c))
    (next : ∀ r ∈ sem R, ∀ a p', Join p₀ (cell W ℓ (LCell.full true R)) a → Join a r p' →
      Nb M sem Sp (D ∪ supp r) c p') :
    Nb M sem Sp D (acquireN ℓ c) p := by
  rintro E _ K q t T o sub start ok fit _ rfl q' ⟨K', σ', reach, live, notBot, dead⟩
  have key : ∀ u, (sys M sem E).Reach u (K', σ', q') →
      ∀ V, u.2.1 = Cfg.one V t (acquireN ℓ c) p o → D ⊆ u.1 →
        Known E u.1 u.2.1 u.2.2 → Fits sem u.2.1 (E.part u.2.2) → False := by
    intro u run
    induction run using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro V eq _ _ hf
      change σ' = _ at eq
      subst σ'
      obtain ⟨v, hs⟩ := enabled (M := M) (D := K') full hf
      exact dead v (.inl hs)
    | @head u v tr rest ih =>
      intro V eq hD known hf
      obtain ⟨U, σ, a⟩ := u
      change σ = _ at eq
      subst σ
      rcases tr with step | ⟨acc, move⟩
      · have know := known.step hw step
        cases step with
        | @mk _ _ σ₁ _ s B N z hF hs hd =>
          have ht : s = t := one_thr_eq hs.mem_pool
          subst s
          obtain ⟨r, p', T', rfl, rfl, act, rfl⟩ := hs.acquire_inv (FMap.val_single_self _ _)
          have fit' := hs.fits hf
          have setEq : ((Cfg.one V t (acquireN ℓ c) p o).withTbl T').setThr t c p' =
              Cfg.one T' t c p' o := one_setThr ..
          rw [setEq] at know fit' rest
          -- A step may pick a smaller share. Flipping it changes the same full cell.
          obtain ⟨cl, _, a₁, hh, hj, hl, h₁, h₂, _⟩ := act.acquire_inv
          obtain ⟨v, hv, _⟩ := cell_sub (Sub.of_join_right hj)
          have plain := cell_plain_of_set hj h₁ hv hh
          have same : cl.fml = R := (cell_sub_fml (Sub.of_join_right hj) hv).1.symm.trans
            (cell_sub_fml (Sub.of_join_right full) hv).1
          have res : r ∈ sem R := same ▸ hF.good.free ℓ cl.fml r hl
          obtain rfl := join_func h₁ (cell_flip_part hj hv (hh.trans plain.symm) true)
          have nb := next r res _ p' (cell_flip_part full hv plain.symm true) h₂
          have sub' : D ∪ supp r ⊆ U ∪ supp r ∪ supp z.1 :=
            (Finset.union_subset_union_left hD).trans Finset.subset_union_left
          exact nb E _ a t T' o sub' know.start ok fit' Observations.dead rfl q'
            ⟨K', σ', rest, live, notBot, dead⟩
      · have know := known.move move
        cases move with
        | @mk _ _ σ₁ _ a' B N l z hF hm hmv hfit hd =>
          have shape : ∃ V', σ₁ = Cfg.one V' t (acquireN ℓ c) p o := by
            cases hmv with
            | quiet _ => exact ⟨_, rfl⟩
            | node _ _ => exact ⟨_, rfl⟩
            | cont ho _ _ => cases ho
          obtain ⟨V', eq⟩ := shape
          exact ih V' eq ((hD.trans Finset.subset_union_left).trans Finset.subset_union_left) know hfit
  exact key _ reach T rfl sub (start.known (sup.mono (Finset.coe_subset.mpr sub))) fit

end Proofs
end SSA.RunEffects
