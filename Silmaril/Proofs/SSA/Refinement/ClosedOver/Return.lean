module

public import Silmaril.Proofs.SSA.Refinement.ClosedOver.Cut

public section

namespace SSA.Refinement.ClosedOver.Proofs

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem W Fml X : Type}
  [NomSepAlg 𝔸 Mem] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

-- In a fixed frame, no environment step can take an outbox entry.
omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem keep_return {σ' : Cfg 𝔸 S W Fml X} {B D' : Finset 𝔸} {x : X}
    {p : Part 𝔸 W Fml} (path : RunG M sem g D σ B D' σ') (hout : σ.out.val t₀ = some (x, p)) :
    σ'.out.val t₀ = some (x, p) := by
  induction path with
  | refl => exact hout
  | step step _ ih =>
    cases step with
    | mk fit st _ =>
      have ne := Finset.disjoint_left.mp fit.out st.mem_pool
      exact ih (st.out_up hout (join_emp p) (join_emp g)
        (fun e => ne (e ▸ FMap.mem_dom_of_eq_some hout))).2

-- Capture the main's current submemory before recording its result.
-- Then retire all remaining threads to obtain the actual final index
-- for the post. The split adapts Neel Krishnaswami's RInv.done.
theorem finish {c : St 𝔸 S X × Views 𝔸} {m : Mem} {x : X}
    (inv : Linked R sem Post t₀ g D c m σ) (hx : c.1.Done x) :
    ∃ D' σ' pm f τ τ', RunG M sem g D σ ∅ D' σ' ∧ σ'.pool.dom = ∅ ∧
      FitsAt sem σ' g (R.erase m, τ') ∧ σ'.out.val t₀ = some (x, (R.erase pm, τ)) ∧
      (x, (R.erase pm, τ)) ∈ Post D' ∧ R.Cur (c.2.view Thr.main) pm ∧ Join pm f m ∧
      ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q f := by
  obtain ⟨hr, cur, live⟩ := inv
  obtain ⟨τ, fit⟩ := hr.whole
  rcases hr.corr.tree Thr.main _ (St.done_iff.mp hx).1 with ⟨ct, p, ht, e⟩ | ⟨absent, _⟩
  swap
  · exact (absent live).elim
  obtain rfl := Tree.forget_eq_ret e.symm
  have hp : σ.pool.val t₀ = some (Tree.ret x, p) := ht
  have mainCur := cur.thr t₀ _ p hp
  rw [untid_self] at mainCur
  obtain ⟨pm, ⟨f, split⟩, ep, hc⟩ := mainCur
  obtain ⟨E, hE, hpE⟩ := others fit hp
  have ef : R.erase f = E.1 := R.erase_frame (join_comm split) (by rw [ep]; exact hpE.1)
  have st := Step.ret (M := M) (sem := sem) (g := g) hp
  have hd := Finset.disjoint_empty_left (D ∪ supp (R.erase m))
  have hr₁ := hr.of_step st hd (st.whole fit (not_base_ret hp)) ((hr.corr.mono3 _ _).ret hp)
  obtain ⟨D', σ', tail, hr', empty⟩ := hr₁.flush (St.done_iff.mp hx).2
  have path := (RunG.single (.mk fit st hd)).trans tail
  rw [Finset.union_empty] at path
  have out : σ'.out.val t₀ = some (x, (R.erase pm, p.2)) := by
    rw [ep]
    exact keep_return tail (FMap.val_insert_self ..)
  obtain ⟨τ', fit'⟩ := hr'.whole
  refine ⟨D', σ', pm, f, p.2, τ', path, empty, fit', out, (hr'.ok.out _ _ _ out).2,
    hc, join_comm split, fun q hq hg => ?_⟩
  obtain ⟨r, hr, er⟩ := R.sub_of_erase (m := f) (h := R.erase q)
    (by rw [ef]; exact hg.trans (sub_env_of_others hE))
  obtain rfl := R.part_unique hq (hr.trans ⟨pm, join_comm split⟩) er.symm
  exact hr

end SSA.Refinement.ClosedOver.Proofs
