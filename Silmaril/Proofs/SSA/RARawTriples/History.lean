module

public import Silmaril.SSA.RARawTriples.Defs
import Silmaril.Proofs.SSA.RARawTriples.Initial
import Silmaril.Proofs.SSA.RARawTriples.Heap

/-! History persistence and the limit on exact heap transport. -/

public section

namespace Silmaril.Proofs.SSA.RARawTriples

open _root_.SSA Nom RA Machine SepAlg Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]

omit [Infinite A] [Nominal A V] in
private theorem history_out {Y : Type} {k₁ k₂ x : A} {H : Hist A V} {w w' : Store A V}
    {b : Y} {f : Upd A V Y} (ho : Out k₁ k₂ f w b w') (hx : w.val x = some (.hist H))
    (hf : ∀ a c a' o, f a c b a' o → a ≠ .hist H ∧
      (c = .hist H → ∃ H', o = some (.hist H'))) : ∃ H', w'.val x = some (.hist H') := by
  obtain ⟨-, a, c, a', o, ha, hc, hu, rfl⟩ := ho
  obtain ⟨h₁, h₂⟩ := hf a c a' o hu
  have hn : x ≠ k₁ := fun e => h₁ (Option.some.inj (ha.symm.trans (e ▸ hx)))
  rw [Store.put_val_ne _ _ hn]
  by_cases he : x = k₂
  · subst x
    rw [Store.put_val_self]
    exact h₂ (Option.some.inj (hc.symm.trans hx))
  · rw [Store.put_val_ne _ _ he]
    exact ⟨H, hx⟩

private theorem history_step {x : A} {H : Hist A V} {w w' : Store A V} {B : Finset A}
    {c c' : Tree (raSig A V).R X} (st : (raMachine A V).Step c w B c' w')
    (hx : w.val x = some (.hist H)) : ∃ H', w'.val x = some (.hist H') := by
  obtain ⟨⟨k, v⟩, κ, O, b, rfl, hs, hm, hsub, ⟨s, hsup, hd⟩, hdw, -⟩ := st
  have hda := hd.mono_right (supp_subset (Tree.supports_node_act hsup))
  cases k with
  | read =>
    obtain ⟨τ, y⟩ := v
    rw [RA.step_read] at hs
    refine history_out (relStep_mem hs hm hsub).2 hx ?_
    rintro _ _ _ _ ⟨_, H₀, _, _, rfl, rfl, _, _, _, rfl⟩
    exact ⟨(fun e => by cases e), fun _ => ⟨H₀, rfl⟩⟩
  | write =>
    obtain ⟨τ, y, u⟩ := v
    rw [RA.step_write] at hs
    refine history_out (relStep_mem hs hm hsub).2 hx ?_
    rintro _ _ _ _ ⟨_, _, _, rfl, rfl, _, _, _, rfl⟩
    exact ⟨(fun e => by cases e), fun _ => ⟨_, rfl⟩⟩
  | cas =>
    obtain ⟨τ, y, u, u'⟩ := v
    rw [RA.step_cas] at hs
    refine history_out (relStep_mem hs hm hsub).2 hx ?_
    rintro _ _ _ _ ⟨_, _, _, _, _, rfl, rfl, _, _, hr⟩
    refine ⟨(fun e => by cases e), fun _ => ?_⟩
    rcases hr with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact ⟨_, rfl⟩
  | join =>
    obtain ⟨τ, y⟩ := v
    rw [RA.step_join] at hs
    refine history_out (relStep_mem hs hm hsub).2 hx ?_
    rintro _ _ _ _ ⟨_, _, rfl, rfl, -⟩
    exact ⟨(fun e => by cases e), fun e => by cases e⟩
  | alloc =>
    obtain ⟨τ, u⟩ := v
    rw [RA.step_alloc] at hs
    obtain ⟨_, _, _, _, _, hb, _, rfl⟩ := newStep_mem
      (fun _ _ _ hf hc hπ => allocF_fix hf hc (smul_eq_of_fixes_supp (𝔸 := A) hπ))
      hs hm hsub hdw (hda.mono_right (supp_val_subset_alloc τ u))
    have hne : x ≠ b := fun e => hb (e ▸ Store.mem_supp_of_val hx)
    rw [Store.put_val_ne _ _ hne]
    exact ⟨H, hx⟩
  | fork =>
    rw [RA.step_fork] at hs
    obtain ⟨_, _, _, _, _, hb, _, rfl⟩ := newStep_mem
      (fun _ _ _ hf hc _ => forkF_fix hf hc) hs hm hsub hdw (Finset.disjoint_empty_right _)
    have hne : x ≠ b := fun e => hb (e ▸ Store.mem_supp_of_val hx)
    rw [Store.put_val_ne _ _ hne]
    exact ⟨H, hx⟩
  | ch =>
    rw [RA.step_ch] at hs
    obtain rfl := Option.some.inj hs
    rcases hm with he | he <;>
      have eq := (Prod.mk.inj (res_eq_empty he hsub).1).2 <;> rw [eq] <;> exact ⟨H, hx⟩

theorem history_reaches {c c' : Tree (raSig A V).R X} {w w' : WStore A V} {x : A} {H : Hist A V}
    (hr : (raW A V).Reaches c w c' w') (hx : w.val.val x = some (.hist H)) :
    ∃ H', w'.val.val x = some (.hist H') := by
  induction hr generalizing H with
  | refl => exact ⟨_, hx⟩
  | step hs _ ih =>
    obtain ⟨_, hx'⟩ := history_step (Step.of_sub hs) hx
    exact ih hx'

theorem heap_free (x : A) (v : Val A) :
    (heapMachine A).Triple (Tree.op (⟨.free, x⟩ : (heapSig A).Act))
      {Heap.single x v} {q | q.2 = Heap.empty} := by
  refine LocalAct.triple Heap.w1 (localAct_free x)
    (supports_snd_mem (B := Tick) (supports_emp (𝔸 := A) (W := Heap A))) ?_
  rintro _ rfl
  have hx : x ∈ (Heap.single x v).dom := by simp [Heap.single]
  refine ⟨by rw [step_free, ite_eq_left hx]; exact Option.some_ne_none _, ?_⟩
  intro _ _ _ _ hs hm hsub _ _
  obtain ⟨-, -, rfl⟩ := free_mem hx hs hm hsub
  refine Heap.ext_val (funext fun y => ?_)
  by_cases he : y = x <;> simp [Heap.erase_val, Heap.single_val, Heap.empty, he]

theorem free_not_exact (τ x : A) (v : Val A) (hne : τ ≠ x) :
    ¬ (raW A (Val A)).Triple (lower τ (Tree.op (⟨.free, x⟩ : (heapSig A).Act)))
      (pre τ {Heap.single x v}) (post τ {q | q.2 = Heap.empty}) := by
  let h := Heap.single x v
  let w : WStore A (Val A) := ⟨initial {τ} h, initial_wf _ _⟩
  let a : (raSig A (Val A)).Act := ⟨.write, (τ, x, .num 0)⟩
  let c : Tree (raSig A (Val A)).R Tick := Tree.node a (fun _ => Tree.ret .tick)
  have ht : h.val τ = none := by simp [h, Heap.single_val, hne]
  have hx : w.val.val x = some (.hist (Hist.empty.add 0 (v, View.zero))) := by
    simp [w, initial, h, Heap.single_val, hne.symm]
  have hw : w.val.val τ = some (.view View.zero) := by simp [w, initial]
  have hrep : w ∈ pre τ {h} := ⟨h, rfl, initial_sc τ h ht⟩
  have hc : lower τ (Tree.op (⟨.free, x⟩ : (heapSig A).Act)) = c := Tree.mapSig_op _ _ _
  have hd : Supports (↑(supp (𝔸 := A) a) : Set A) c := by
    intro π hf
    unfold c
    rw [Tree.smul_node]
    refine Tree.node_congr (supp_supports a π hf) fun _ _ _ => ?_
    exact Tree.smul_ret π Tick.tick
  have hnf : (raMachine A (Val A)).step a w.val ≠ none := RA.write_ne_none_iff.mpr ⟨_, _, hw, hx⟩
  have hrel : ∃ b z, Out τ x (writeF x (.num 0)) w.val b z := relStep_ne_none.mp hnf
  obtain ⟨b, z, hb⟩ := id hrel
  have st : (raMachine A (Val A)).Step c w.val ∅ (Tree.ret .tick) z :=
    step_node_empty hd (relStep_some hrel) ⟨b, z, hb, rfl⟩
  obtain ⟨y, -, st'⟩ := st.sub ra_keeps
  obtain ⟨H, hy⟩ := history_reaches (.step st' (.refl _ _)) hx
  intro tr
  rw [hc] at tr
  obtain ⟨B, t, k, w', he, -, -, hj, hout, hzero, hsc⟩ :=
    (tr w hrep emp w (join_emp w)).2 _ _ _ (Exits.step st' (.ret _ _))
  obtain rfl := join_func (join_emp k) hj
  obtain ⟨π, hπ, -⟩ := Res.mk_eq_mk.mp he
  have heq : π • y = k := congrArg Prod.snd hπ
  change hout = Heap.empty at hzero
  change SC k.val τ hout.val at hsc
  rw [hzero, ← heq] at hsc
  have back := SC.smul π⁻¹ hsc
  change SC (π⁻¹ • π • y.val) (π⁻¹ τ) (fun _ => none) at back
  rw [inv_smul_smul] at back
  obtain ⟨_, hv, -, hall⟩ := back
  by_cases ee : x = π⁻¹ τ
  · rw [ee, hv] at hy
    cases hy
  · rcases hall x ee with ⟨-, h0⟩ | ⟨_, _, _, h0, -⟩
    · rw [h0] at hy
      cases hy
    · cases h0

end Silmaril.Proofs.SSA.RARawTriples
