module

public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClDead.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotClDead.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {Rk : 𝔸 → Ordinal.{u}} {g z : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_noHeld_optTok (t : 𝔸) (o : Option Fml) : NoHeld (optTok W t o) := by
  cases o with
  | none => exact noHeld_emp
  | some Q =>
    intro ℓ c h
    have h' : (none : Option (LCell Fml)) = some c := h
    cases h'

theorem GoodCl.proof_noHeld_slot (hG : GoodCl M sem lvl D σ Rk) (hg : NoHeld g) (i : Slot 𝔸)
    (hi : ∀ t, i ≠ Slot.thr t) : NoHeld (σ.part g i) := by
  cases i with
  | thr t => exact (hi t rfl).elim
  | tok t => exact proof_noHeld_optTok t _
  | lock ℓ =>
    show NoHeld (((σ.lk.val ℓ).map fun e => e.2.part).getD emp)
    cases hl : σ.lk.val ℓ with
    | none => exact noHeld_emp
    | some e =>
      obtain ⟨R, e⟩ := e
      cases e with
      | free r => exact hG.free ℓ R r hl
      | held => exact noHeld_emp
  | ent a =>
    show NoHeld (((σ.th.val a).map fun e => e.2.part).getD emp)
    cases ha : σ.th.val a with
    | none => exact noHeld_emp
    | some e =>
      obtain ⟨Q, e⟩ := e
      cases e with
      | running => exact noHeld_emp
      | stopped r => exact hG.stopped a Q r ha
  | out t =>
    show NoHeld (((σ.out.val t).map Prod.snd).getD emp)
    cases ho : σ.out.val t with
    | none => exact noHeld_emp
    | some e => exact hG.out t e.1 e.2 ho
  | rest => exact hG.rest
  | env => exact hg

theorem GoodCl.proof_waits (hG : GoodCl M sem lvl D σ Rk) (hg : NoHeld g) (hF : FitsAt sem σ g z)
    {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {R : SafeRelDT 𝔸 S W Fml X}
    {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {m : WithTop ℕ} {O : Finset ℕ}
    (ht : σ.pool.val t = some (c, p)) (hw : Waits M D σ z c)
    (hc : M.SafeDTFRev True sem lvl R Q Sp D₀ c p m O) :
    ∃ n, Below n m O ∧ Awaited lvl σ n := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨E, hE, hpE⟩ := hF.prod.take hts
  rw [Cfg.part_thr_of ht] at hpE
  cases hw with
  | @act k v κ e hnone hno =>
    -- an action of the model has an outcome, in the total mode
    exfalso
    have hne : M.step ⟨k, v⟩ z.1 ≠ some ∅ := (hc.base k v κ e E.1 z.1 hpE.1).2.1 trivial
    cases hO : M.step ⟨k, v⟩ z.1 with
    | none => exact hnone hO
    | some Os =>
      rcases Set.eq_empty_or_nonempty Os with rfl | ⟨o, ho⟩
      · exact hne hO
      · obtain ⟨B, ⟨b, w'⟩, rfl, hB⟩ := Res.exists_rep_disjoint o (D ∪ supp z.1)
        have hB' : Disjoint (B ∩ supp (b, w')) (D ∪ supp z.1) :=
          hB.mono_left Finset.inter_subset_left
        refine hno (B ∩ supp (b, w')) b w' ⟨Os, hO, ?_, Finset.inter_subset_right,
          hB'.mono_right Finset.subset_union_right⟩ (hB'.mono_right Finset.subset_union_left)
        rw [Res.mk_inter_supp]
        exact ho
  | @join a κ Qt e hrun =>
    obtain ⟨Qf, p₀, hj, hb, -⟩ := hc.join a κ e
    have hz := hdl_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpE))
    rw [hF.agree.hdls, hrun] at hz
    obtain rfl : Qt = Qf := Excl.mk.inj (Option.some.inj hz)
    obtain ⟨ham, hat⟩ := hG.run a Qt hrun
    obtain ⟨⟨ca, pa⟩, hap⟩ := FMap.mem_dom_iff.1 ham
    exact ⟨lvl Qt, hb trivial, Or.inl ⟨a, ca, pa, Qt, hap, hat, rfl⟩⟩
  | @acquire ℓ κ Rt e hheld =>
    obtain ⟨cl, p₀, -, hj, hb, -⟩ := hc.acquire ℓ κ e
    obtain ⟨e', hl', -⟩ := lock_of_cell hF ht hj
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hl'.symm.trans hheld))
    have hzc : z.2.2.1.val ℓ = some (LCell.full true cl.fml) := by
      rw [hF.agree.cells, hheld]
      rfl
    obtain ⟨i, his, c', hc', hh', hf'⟩ := BigJoin.held hF.prod hzc rfl
    refine ⟨lvl cl.fml, hb trivial, Or.inr ?_⟩
    cases i with
    | thr j =>
      obtain ⟨⟨cj, pj⟩, hjp⟩ := FMap.mem_dom_iff.1 (Cfg.thr_mem_slots.1 his)
      rw [Cfg.part_thr_of hjp] at hc'
      exact ⟨j, cj, pj, ℓ, c', hjp, hc', hh', by rw [hf', LCell.full_fml]⟩
    | tok j =>
      rw [hG.proof_noHeld_slot hg (.tok j) (fun _ h => by cases h) ℓ c' hc'] at hh'
      cases hh'
    | lock j =>
      rw [hG.proof_noHeld_slot hg (.lock j) (fun _ h => by cases h) ℓ c' hc'] at hh'
      cases hh'
    | ent j =>
      rw [hG.proof_noHeld_slot hg (.ent j) (fun _ h => by cases h) ℓ c' hc'] at hh'
      cases hh'
    | out j =>
      rw [hG.proof_noHeld_slot hg (.out j) (fun _ h => by cases h) ℓ c' hc'] at hh'
      cases hh'
    | rest =>
      rw [hG.proof_noHeld_slot hg .rest (fun _ h => by cases h) ℓ c' hc'] at hh'
      cases hh'
    | env =>
      rw [hG.proof_noHeld_slot hg .env (fun _ h => by cases h) ℓ c' hc'] at hh'
      cases hh'

theorem GoodCl.proof_not_dead {E : SSA.Pool.Env 𝔸 W Fml X} {q : E.Q} (hG : GoodCl M sem lvl D σ Rk)
    (hg : NoHeld (E.part q)) (hF : FitsAt sem σ (E.part q) z) (hn : ¬ LFault M sem D σ)
    (hstep : ∀ t c p, σ.pool.val t = some (c, p) →
      ∃ (R : SafeRelDT 𝔸 S W Fml X) (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml) (D₀ : Finset 𝔸)
        (m : WithTop ℕ) (O : Finset ℕ), M.SafeDTFRev True sem lvl R Q Sp D₀ c p m O ∧
          HeldInv lvl p O ∧ ThrPost sem lvl (σ.tok.val t) Q Sp m)
    (hne : σ.pool.dom ≠ ∅) : ¬ (sys M sem E).Dead (D, σ, q) := by
  intro hd
  have hw : ∀ t c p, σ.pool.val t = some (c, p) → Waits M D σ z c :=
    fun t c p ht => waits_of_dead hd hF hn ht
  have hdesc : ∀ n, ¬ Awaited lvl σ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro (⟨a, ca, pa, Qf, hap, hat, rfl⟩ | ⟨j, cj, pj, ℓ, cl, hjp, hcl, hh, rfl⟩)
      · obtain ⟨R, Q, Sp, D₀, m, O, hc, -, hP⟩ := hstep a ca pa hap
        obtain ⟨n', hb, hw'⟩ := hG.proof_waits hg hF hap (hw a ca pa hap) hc
        rw [hP.level Qf hat] at hb
        exact ih n' (WithTop.coe_lt_coe.1 hb.1) hw'
      · obtain ⟨R, Q, Sp, D₀, m, O, hc, hI, -⟩ := hstep j cj pj hjp
        obtain ⟨n', hb, hw'⟩ := hG.proof_waits hg hF hjp (hw j cj pj hjp) hc
        exact ih n' (hb.2 _ (hI.mem hcl hh)) hw'
  obtain ⟨t, htm⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.1 htm
  obtain ⟨R, Q, Sp, D₀, m, O, hc, -, -⟩ := hstep t c p ht
  obtain ⟨n, -, hw'⟩ := hG.proof_waits hg hF ht (hw t c p ht) hc
  exact hdesc n hw'

end SC.Pool

end SSA
