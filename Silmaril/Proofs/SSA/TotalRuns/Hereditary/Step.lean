module

public import Silmaril.Proofs.SSA.TotalRuns.Hereditary.Storage

/-! How an internal move decreases the multiset and preserves obligations.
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

/- Extends Krishnaswami's Step.safeDTF (PoolTotDiv, 3a3081d7).
The inversions are his. We retain the changes to the lockset and table. -/

omit [Infinite A] [NomSepAlg A W] [Nominal A F] [Nominal A X] in
private theorem childContract (f : F) :
    Contract (X := X) sem lvl cl (some f) (fun _ _ => ∅) (stopPost True sem f) (lvl f) := by
  refine ⟨fun _ _ ⟨_, h⟩ => h.1, fun _ _ _ _ h => h.elim, fun _ _ _ _ h => h.2 trivial, ?_⟩
  intro _ q eq
  rw [Option.some.inj eq]

theorem takeStep {z : Part A W F} {t : A} {B N : Finset A}
    (pool : Ranked M sem lvl cl D σ rk) (owners : cl → Owners σ)
    (h : Step M sem σ g t B N τ) (ht : σ.pool.val t = some (c, p))
    (ready : Ready M sem lvl cl D (σ.tok.val t) (rk t) c p)
    (hfit : FitsAt sem σ g z) (fresh : Disjoint B D) :
    Smaller M sem lvl cl (D ∪ N) σ τ rk ∧ (cl → Owners τ) := by
  obtain ⟨Q, Sp, m, O, D₀, β, sub, lt, ct, inv, hF⟩ := ready
  have hd := fresh.mono_right sub
  have has := h.mem_pool
  have grown := pool.mono (Finset.subset_union_left (s₂ := N))
  have names : D₀ ∪ N ⊆ D ∪ N := Finset.union_subset_union_left sub
  have start : D₀ ⊆ D ∪ N := sub.trans Finset.subset_union_left
  cases h with
  | @base k v κ p₁ e z₀ B b w' h' ht' he hpe hact hj' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨-, -, hst⟩ := hF.base k v κ rfl e.1 z₀.1 hpe.1
    obtain ⟨h'', hj'', hs⟩ := hst B b w' hact hd
    obtain rfl : h' = h'' := join_cancel hj' hj''
    rw [← Finset.union_assoc] at names
    refine ⟨grown.change has lt rfl rfl ⟨_, _, _, _, _, names, ct, ?_, hs⟩,
      fun ok => (owners ok).update has (owners ok).table⟩
    exact fun ok => HeldInv.of_le (HeldLe.of_tok_eq rfl) (inv ok)
  | @fork P Qf κ p₁ pc pp pp' z₀ a T' ht' hP hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨-, hjh, rfl⟩ := hact.fork_inv
    obtain ⟨-, pc', pp₀, hpc', hsplit', free, hall⟩ := hF.fork P Qf κ rfl
    obtain rfl : pc = pc' :=
      hP _ _ _ hpc hpc' (Sub.of_join_left hsplit) (Sub.of_join_left hsplit')
    obtain rfl : pp = pp₀ := join_cancel (join_comm hsplit) (join_comm hsplit')
    have haD : a ∉ D₀ := Finset.disjoint_singleton_left.1 hd
    rw [Finset.union_comm D₀, ← Finset.insert_eq] at names
    refine ⟨grown.spawn has lt hap rfl rfl ⟨_, _, _, _, _, names, ct, ?_, (hall a haD).2 pp' hjh⟩
      ⟨_, _, _, _, _, names, childContract _, fun _ => (free trivial).heldInv, (hall a haD).1⟩, ?_⟩
    · exact fun ok => HeldInv.of_le ((heldLe_of_join_noHeld hjh noHeld_hdl).trans
        (HeldLe.of_join_right hsplit)) (inv ok)
    intro ok
    obtain ⟨tb, sent, rest⟩ := owners ok
    refine ⟨?_, sent, rest⟩
    change Stored _ (insert t (insert a σ.pool.dom)) (σ.tok.insert a Qf)
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem has)]
    exact tb.fork
  | @stop κ p₁ f ht' _ _ _ =>
    refine ⟨grown.finish has rfl (fun _ ne => FMap.val_erase_of_ne _ ne), fun ok => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    have free := (ct.stopping ok _ _ _ (hF.stop κ rfl) ▸ inv ok).noHeld
    exact ⟨(owners ok).table.stop free, (owners ok).sent, (owners ok).rest⟩
  | @stopRest κ p₁ r f ht' _ _ absent join =>
    refine ⟨grown.finish has rfl (fun _ ne => FMap.val_erase_of_ne _ ne), fun ok => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    have free := (ct.stopping ok _ _ _ (hF.stop κ rfl) ▸ inv ok).noHeld
    have notRunning : ∀ q, σ.th.val t ≠ some (q, .running) := by rw [absent]; exact fun _ h => by cases h
    exact ⟨(owners ok).table.remove notRunning (fun _ ne => FMap.val_erase_of_ne _ ne),
      (owners ok).sent, NoHeld.join join free (owners ok).rest⟩
  | @ret x p₁ ht' =>
    refine ⟨grown.finish has rfl (fun _ _ => rfl), fun ok => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨empty, off⟩ := ct.ending ok _ _ _ (hF.ret x rfl)
    exact (owners ok).returnOut off (empty ▸ inv ok).noHeld
  | @join a κ p₁ pq p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨Q₁, p₀, hj, ha, hj', rfl⟩ := hact.join_inv
    obtain ⟨Qf, p₀', hj₀, -, hall⟩ := hF.join a κ rfl
    obtain rfl : Q₁ = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans (hdl_sub (Sub.of_join_right hj₀))))
    obtain rfl : p₀ = p₀' := join_cancel hj hj₀
    refine ⟨grown.change has lt rfl rfl ⟨_, _, _, _, _, names, ct, ?_,
      hall pq (hfit.good.stopped a Q₁ pq ha) p' hj'⟩, fun ok => (owners ok).update has (owners ok).table.forget⟩
    intro ok
    have le := heldLe_of_join_noHeld hj' ((owners ok).table.stopped _ _ _ ha)
    exact HeldInv.of_le (le.trans (HeldLe.of_join_left hj)) (inv ok)
  | @detach a κ p₁ p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨Q₁, e, hj, -, -, -, rfl⟩ := hact.detach_inv
    obtain ⟨Qf, p₀', hj₀, -, hs⟩ := hF.detach a κ rfl
    obtain rfl : Q₁ = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans (hdl_sub (Sub.of_join_right hj₀))))
    obtain rfl : p' = p₀' := join_cancel hj hj₀
    exact ⟨grown.change has lt rfl rfl ⟨_, _, _, _, _, start, ct,
      fun ok => HeldInv.of_le (HeldLe.of_join_left hj) (inv ok), hs⟩,
      fun ok => (owners ok).update has (owners ok).table.forget⟩
  | @newlock Rf κ p₁ r p' ℓ T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨p₀, hP, -, hr, hj, hj', rfl⟩ := hact.newlock_inv
    obtain ⟨-, pR', p₀', hr', hj₀, free, hall⟩ := hF.newlock Rf κ rfl
    obtain rfl : r = pR' := hP _ _ _ hr hr' (Sub.of_join_left hj) (Sub.of_join_left hj₀)
    obtain rfl : p₀ = p₀' := join_cancel (join_comm hj) (join_comm hj₀)
    have hlD : ℓ ∉ D₀ := Finset.disjoint_singleton_left.1 hd
    rw [Finset.union_comm D₀, ← Finset.insert_eq] at names
    refine ⟨grown.change has lt rfl rfl ⟨_, _, _, _, _, names, ct, ?_, hall ℓ hlD p' hj'⟩, ?_⟩
    · have le := heldLe_of_join_noHeld hj' (noHeld_cell_iff.mpr rfl)
      exact fun ok => HeldInv.of_le (le.trans (HeldLe.of_join_right hj)) (inv ok)
    exact fun ok => (owners ok).update has ((owners ok).table.lock fun _ e => LockE.free.inj e ▸ free trivial)
  | @acquire ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨cell₀, p₀, p₁, hh, hj, hl, hj₁, hj', rfl⟩ := hact.acquire_inv
    obtain ⟨cell₀', p₀', hh', hj₀, below, hall⟩ := hF.acquire ℓ κ rfl
    obtain ⟨c₀, hc, -⟩ := cell_sub (Sub.of_join_right hj)
    have hch : c₀.held = false := cell_plain_of_set hj hj₁ hc hh
    obtain rfl := join_func hj₁ (cell_flip_part hj hc (hh.trans hch.symm) true)
    have hfml : cell₀.fml = cell₀'.fml :=
      (cell_sub_fml (Sub.of_join_right hj) hc).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hj₀) hc).1
    have hr : r ∈ sem cell₀'.fml := hfml ▸ hfit.good.free ℓ cell₀.fml r hl
    have link := cell_flip_part hj₀ hc (hh'.trans hch.symm) true
    refine ⟨grown.change has lt rfl rfl ⟨_, _, _, _, _, names, ct, ?_, hall r hr _ p' link hj'⟩, ?_⟩
    · intro ok
      have le := heldLe_of_join_noHeld hj' ((owners ok).table.free _ _ _ hl)
      exact HeldInv.of_le le ((inv ok).acquire hj₀ link (below trivial).2)
    exact fun ok => (owners ok).update has ((owners ok).table.lock fun _ e => by cases e)
  | @release ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨cell₀, p₀, p₁, hh, hj, hl, hr, hj₀, hj', rfl⟩ := hact.release_inv
    obtain ⟨cell₀', q₀, pR', q₁, hh', -, hjq, hr', hjq₀, free, hall⟩ := hF.release ℓ κ rfl
    obtain ⟨c₀, hc, -⟩ := cell_sub (Sub.of_join_right hj)
    have hfml : cell₀.fml = cell₀'.fml :=
      (cell_sub_fml (Sub.of_join_right hj) hc).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hjq) hc).1
    have hP : Precise sem cell₀.fml := hfit.good.precise ℓ _ hl
    obtain rfl : r = pR' := hP _ _ _ hr (hfml ▸ hr')
      (Sub.trans (Sub.of_join_left hj₀) (Sub.of_join_left hj))
      (Sub.trans (Sub.of_join_left hjq₀) (Sub.of_join_left hjq))
    obtain ⟨x, hx, hrx⟩ := join_assoc hj₀ hj
    obtain ⟨y, hy, hry⟩ := join_assoc hjq₀ hjq
    obtain rfl : x = y := join_cancel (join_comm hrx) (join_comm hry)
    obtain ⟨cx, hcx, -⟩ := cell_sub (Sub.of_join_right hx)
    have hcxh : cx.held = true := (cell_sub_fml (Sub.of_join_right hx) hcx).2 hh
    obtain rfl := join_func hj' (cell_flip_part hx hcx (hh.trans hcxh.symm) false)
    have link := cell_flip_part hy hcx (hh'.trans hcxh.symm) false
    refine ⟨grown.change has lt rfl rfl ⟨_, _, _, _, _, start, ct, ?_, hall _ link⟩, ?_⟩
    · exact fun ok => (inv ok).release hjq hh' (Sub.of_join_right hjq₀) link
    exact fun ok => (owners ok).update has ((owners ok).table.lock fun _ e => LockE.free.inj e ▸ free trivial)
  | @destroy ℓ κ p₁ r p' T' ht' hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ht'))
    obtain ⟨R₁, p₀, hj, hl, hj', rfl⟩ := hact.destroy_inv
    obtain ⟨Rf, p₀', hj₀, hall⟩ := hF.destroy ℓ κ rfl
    obtain rfl : R₁ = Rf := congrArg LCell.fml (Option.some.inj
      ((cell_full_sub (Sub.of_join_right hj)).symm.trans (cell_full_sub (Sub.of_join_right hj₀))))
    obtain rfl : p₀ = p₀' := join_cancel hj hj₀
    refine ⟨grown.change has lt rfl rfl ⟨_, _, _, _, _, names, ct, ?_,
      hall r (hfit.good.free ℓ R₁ r hl) p' hj'⟩, fun ok => (owners ok).update has (owners ok).table.unlock⟩
    intro ok
    have le := heldLe_of_join_noHeld hj' ((owners ok).table.free _ _ _ hl)
    exact HeldInv.of_le (le.trans (HeldLe.of_join_left hj)) (inv ok)

end SSA.TotalRuns.Hereditary.Proofs
