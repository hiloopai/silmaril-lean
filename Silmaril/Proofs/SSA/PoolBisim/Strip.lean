module

public import Silmaril.Proofs.SSA.PoolBisim.Core

/-!
# Commuting a continuation edit past one thread action

New proof for Neel Krishnaswami’s *ssa-v2*, concurrent notes P7, P8 and G4.
-/

@[expose] public section

universe u

namespace SSA.PoolBisim.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

local notation "Tr" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Pt" => Part 𝔸 W Fml
local notation "Cf" => Cfg 𝔸 S W Fml X

private theorem change_same {σ : Cf} {t : 𝔸} {c d : Tr} {p : Pt} (h : Replaces M sem p c d) :
    Swap M sem (σ.setThr t c p) (σ.setThr t d p) :=
  ⟨t, c, d, p, FMap.val_insert_self _ _ _, h, (Cfg.setThr_setThr ..).symm⟩

private theorem change_after {σ : Cf} {t : 𝔸} {d c₁ d₁ : Tr} {p p₁ : Pt} {T : Tbl 𝔸 W Fml}
    (h : Replaces M sem p₁ c₁ d₁) :
    Relation.ReflTransGen (Swap M sem) ((σ.withTbl T).setThr t c₁ p₁)
      (((σ.setThr t d p).withTbl T).setThr t d₁ p₁) := by
  change Relation.ReflTransGen _ _ (((σ.withTbl T).setThr t d p).setThr t d₁ p₁)
  rw [Cfg.setThr_setThr]
  exact .single (change_same h)

private theorem change_fork {σ : Cf} {t a : 𝔸} {Q : Fml} {d cc cp dc dp : Tr}
    {p pc pp : Pt} {T : Tbl 𝔸 W Fml} (hta : t ≠ a)
    (hc : Replaces M sem pc cc dc) (hp : Replaces M sem pp cp dp) :
    Relation.ReflTransGen (Swap M sem)
      ((((σ.setThr a cc pc).withTbl T).setThr t cp pp).setTok a Q)
      (((((σ.setThr t d p).setThr a dc pc).withTbl T).setThr t dp pp).setTok a Q) := by
  let τ := (σ.withTbl T).setTok a Q
  change Relation.ReflTransGen _ ((τ.setThr a cc pc).setThr t cp pp)
    (((τ.setThr t d p).setThr a dc pc).setThr t dp pp)
  rw [Cfg.setThr_comm _ hta, Cfg.setThr_setThr]
  refine Relation.ReflTransGen.tail ?_ (change_same hp)
  rw [Cfg.setThr_comm _ hta.symm, Cfg.setThr_comm _ hta.symm]
  exact .single (change_same hc)

variable {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {c d : Tree (thrSigF 𝔸 Fml S).R X}
  {p g : Part 𝔸 W Fml} {B N : Finset 𝔸}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Agreement with a good table forces precision of every cell in a thread's part. -/
private theorem thread_precise {z : Pt} (h : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, p)) : LocksPrecise sem p := by
  obtain ⟨e, _, hj⟩ := h.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  refine LocksPrecise.sub (Sub.of_join_left hj) ?_
  intro ℓ cl hc
  have hv := (h.agree.cells ℓ).symm.trans hc
  cases he : σ.toTbl.lk.val ℓ with
  | none => rw [he] at hv; cases hv
  | some e =>
    rw [he] at hv
    obtain rfl := Option.some.inj hv
    exact h.good.precise ℓ e he

private theorem edit_node {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ' : ThrKind.Ret 𝔸 k → Tr} {p' : Pt} (he : Edit M sem p B c d) (hl : LocksPrecise sem p)
    (ht : (σ.setThr t d p).pool.val t =
      some (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ', p')) :
    p' = p ∧ ∃ (κ : ThrKind.Ret 𝔸 k → Tr) (G : Finset 𝔸),
      c = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ ∧ Disjoint B G ∧
      ∀ r m G' p', Gives sem G p k v r m G' p' → Replaces M sem p' (κ r) (κ' r) := by
  obtain ⟨k₀, v₀, κ₀, κ₀', G, hc, rfl, hd, hcont⟩ := he
  obtain ⟨hn, hp⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans (FMap.val_insert_self _ _ _)))
  cases Tree.node_act_inj hn
  cases Tree.node_inj hn
  exact ⟨hp, κ₀, G, hc, hd, hcont hl⟩

private theorem step_strip_one (ht : σ.pool.val t = some (c, p)) (he : Edit M sem p B c d)
    (hF : Fits sem σ g) (hs : Step M sem (σ.setThr t d p) g t B N σ') :
    ∃ τ : Cf, Step M sem σ g t B N τ ∧ Relation.ReflTransGen (Swap M sem) τ σ' := by
  obtain ⟨z, hz⟩ := hF
  have hL := thread_precise hz ht
  cases hs with
  | base ht' =>
    obtain ⟨_, _, _, _, _, _, rfl, -⟩ := he
    cases Tree.node_act_inj
      (Prod.mk.inj (Option.some.inj (ht'.symm.trans (FMap.val_insert_self _ _ _)))).1
  | ret ht' =>
    obtain ⟨_, _, _, _, _, _, rfl, -⟩ := he
    exact (Tree.ret_ne_node _ _ _
      (Prod.mk.inj (Option.some.inj (ht'.symm.trans (FMap.val_insert_self _ _ _)))).1).elim
  | @fork P Q κ' p₀ pc pp pp' z' a T ht' hP hpc hsplit hap hao hact hwhole ha =>
    obtain ⟨rfl, κ, G, rfl, hd, hcont⟩ := edit_node he hL ht'
    have haG := Finset.disjoint_singleton_left.1 hd
    have htmem := FMap.mem_dom_of_eq_some ht
    have hslots := Cfg.thr_mem_slots.2 htmem
    have hta : t ≠ a := fun e => hap (e ▸ FMap.mem_dom_of_eq_some ht')
    have hap' : a ∉ σ.pool.dom := fun h => hap (Finset.mem_insert_of_mem h)
    have hp₀ : σ.part g (.thr t) = p₀ := Cfg.part_thr_of ht
    rw [Cfg.slots_setThr, Finset.insert_eq_of_mem hslots, Cfg.part_setThr,
      ← hp₀, Function.update_eq_self] at hwhole
    refine ⟨_, Step.fork ht hP hpc hsplit hap' hao hact hwhole ha, change_fork hta ?_ ?_⟩
    · exact hcont _ (.child Q) (insert a G) pc
        ⟨pc, pp, hpc, hsplit, a, haG, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact hcont _ .main (insert a G) pp'
        ⟨pc, pp, hpc, hsplit, a, haG, rfl, Or.inr ⟨rfl, rfl, hact.fork_inv.2.1⟩⟩
  | stop ht' htok hth hmem =>
    obtain ⟨rfl, κ, G, rfl, -⟩ := edit_node he hL ht'
    refine ⟨_, Step.stop ht htok hth hmem, ?_⟩
    simp only [Cfg.setThr, Cfg.withTbl, Cfg.dropThr, fmap_erase_insert_self]
    exact .refl
  | stopRest ht' htok hmem hth hj =>
    obtain ⟨rfl, κ, G, rfl, -⟩ := edit_node he hL ht'
    refine ⟨_, Step.stopRest ht htok hmem hth hj, ?_⟩
    simp only [Cfg.setThr, Cfg.dropThr, fmap_erase_insert_self]
    exact .refl
  | @join a κ' p₀ pq p' T ht' hact =>
    obtain ⟨rfl, κ, G, rfl, -, hcont⟩ := edit_node he hL ht'
    obtain ⟨Q, q, hj, hq, hj', -⟩ := hact.join_inv
    exact ⟨_, Step.join ht hact, change_after (hcont _ .main (G ∪ supp pq) p'
      ⟨Q, q, pq, hj, hz.good.stopped a Q pq hq, hj', rfl, rfl⟩)⟩
  | @detach a κ' p₀ p' T ht' hact =>
    obtain ⟨rfl, κ, G, rfl, -, hcont⟩ := edit_node he hL ht'
    obtain ⟨Q, _, hj, hQ, -⟩ := hact.detach_inv
    exact ⟨_, Step.detach ht hact, change_after (hcont _ .main G p' ⟨Q, hj, hQ, rfl, rfl⟩)⟩
  | @newlock R κ' p₀ r p' ℓ T ht' hact =>
    obtain ⟨rfl, κ, G, rfl, hd, hcont⟩ := edit_node he hL ht'
    obtain ⟨q, -, -, hr, hj, hj', -⟩ := hact.newlock_inv
    exact ⟨_, Step.newlock ht hact, change_after (hcont _ .main (insert ℓ G) p'
      ⟨r, q, hr, hj, Finset.disjoint_singleton_left.1 hd, hj', rfl, rfl⟩)⟩
  | @acquire ℓ κ' p₀ r p' T ht' hact =>
    obtain ⟨rfl, κ, G, rfl, -, hcont⟩ := edit_node he hL ht'
    obtain ⟨cl, q, q', hcl, hj, hr, hj', hjr, -⟩ := hact.acquire_inv
    exact ⟨_, Step.acquire ht hact, change_after (hcont _ .main (G ∪ supp r) p'
      ⟨cl, q, r, q', hcl, hj, hz.good.free ℓ _ r hr, hj', hjr, rfl, rfl⟩)⟩
  | @release ℓ κ' p₀ r p' T ht' hact =>
    obtain ⟨rfl, κ, G, rfl, -, hcont⟩ := edit_node he hL ht'
    obtain ⟨cl, q, q', hcl, hj, -, hr, hjr, hj', -⟩ := hact.release_inv
    exact ⟨_, Step.release ht hact, change_after (hcont _ .main G p'
      ⟨cl, q, r, q', hcl, hj, hr, hjr, hj', rfl, rfl⟩)⟩
  | @destroy ℓ κ' p₀ r p' T ht' hact =>
    obtain ⟨rfl, κ, G, rfl, -, hcont⟩ := edit_node he hL ht'
    obtain ⟨R, q, hj, hr, hj', -⟩ := hact.destroy_inv
    exact ⟨_, Step.destroy ht hact, change_after (hcont _ .main (G ∪ supp r) p'
      ⟨R, q, r, hj, hz.good.free ℓ R r hr, hj', rfl, rfl⟩)⟩

/-- Removing the head edits leaves one genuine step with the same names.
    Each edit is deferred to a continuation, or to both continuations at a fork. -/
theorem step_strip (ht : σ.pool.val t = some (c, p))
    (he : Relation.ReflTransGen (Edit M sem p B) c d) (hF : Fits sem σ g)
    (hs : Step M sem (σ.setThr t d p) g t B N σ') :
    ∃ τ : Cf, Step M sem σ g t B N τ ∧ Relation.ReflTransGen (Swap M sem) τ σ' := by
  induction he generalizing σ' with
  | refl =>
    rw [Cfg.setThr_self ht] at hs
    exact ⟨σ', hs, .refl⟩
  | @tail d e _ hed ih =>
    have ht' : (σ.setThr t d p).pool.val t = some (d, p) := FMap.val_insert_self _ _ _
    obtain ⟨_, -, -, hf⟩ := replace_start ht hF
    obtain ⟨τ, htau, hswap⟩ := step_strip_one ht' hed (hf d).2 (σ' := σ') (N := N)
      (by rw [Cfg.setThr_setThr]; exact hs)
    obtain ⟨τ', hτ', hswap'⟩ := ih htau
    exact ⟨τ', hτ', hswap'.trans hswap⟩

end SSA.PoolBisim.Proofs
