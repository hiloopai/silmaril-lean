module

public import Silmaril.SSA.FairPools.Spin.Defs
public import Silmaril.Proofs.SSA.FairPools.Spin.Cycle
import Silmaril.Proofs.SSA.FairPools.Spin.Labels
import Silmaril.Proofs.SSA.FairPools.Spin.Progress
import Silmaril.Proofs.SSA.FairPools.Spin.Offers

/-! Two infinite CAS executions differing only in when the waiter probes. -/

public section

namespace SSA.FairPools.Spin.Proofs
open Nom RAModelBridge RAModelBridge.Spin
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A] {root ℓ a : A}
  {c : State A PUnit}

private def stamp (k : ℕ) := 2*(k/4)+1
private def freeAt (b : Bool) (k : ℕ) : Bool := decide (k % 4 = 3 ∨ b = true ∧ k % 4 = 2)
private def probe (b : Bool) (k : ℕ) : Prop := k % 4 = 0 ∨ k % 4 = if b then 2 else 1

open Classical in
private def pick (a : A) (b : Bool) (k : ℕ) : Thr A := if probe b k then .inl a else Thr.main
open Classical in
private def msg (ℓ : A) (b : Bool) (k : ℕ) : Option (A × ℕ) :=
  if probe b k then some (ℓ,stamp k) else none

private theorem next {b k} (h : Position ℓ a (stamp k) (freeAt b k) c) :
    ∃ d, Tick root c (pick a b k) ∅ d (msg ℓ b k) ∧
      Position ℓ a (stamp (k+1)) (freeAt b (k+1)) d := by
  classical
  by_cases hm : probe b k
  · have eq : stamp (k+1) = stamp k ∧ freeAt b (k+1) = freeAt b k := by
      constructor
      · cases b <;> simp [probe, stamp] at hm ⊢ <;> omega
      · unfold freeAt
        congr 1
        apply propext
        cases b <;> simp [probe] at hm ⊢ <;> omega
    rw [eq.1, eq.2, pick, msg, ite_eq_left hm, ite_eq_left hm]
    exact ⟨c, ⟨rfl,rfl,h.miss⟩, h⟩
  rw [pick, msg, ite_eq_right hm, ite_eq_right hm]
  cases he : freeAt b k
  · have eq : stamp (k+1) = stamp k ∧ freeAt b (k+1) = true := by
      cases b <;> simp [stamp, freeAt, probe] at hm he ⊢ <;> omega
    rw [he] at h
    rw [eq.1,eq.2]
    exact open_word h
  · have eq : stamp (k+1) = stamp k + 2 ∧ freeAt b (k+1) = false := by
      cases b <;> simp [stamp, freeAt, probe] at hm he ⊢ <;> omega
    rw [he] at h
    rw [eq.1,eq.2]
    exact close_word h

private theorem build (h : Position ℓ a 1 false c) (b : Bool) :
    ∃ p : Trace root PUnit, p.state 0 = c ∧ p.pick = pick a b ∧ p.miss = msg ℓ b ∧
      ∀ k, Position ℓ a (stamp k) (freeAt b k) (p.state k) := by
  let T k := {d // Position ℓ a (stamp k) (freeAt b k) d}
  have init : Position ℓ a (stamp 0) (freeAt b 0) c := by simpa [stamp, freeAt] using h
  have path (k : ℕ) (s : T k) := next (root := root) s.2
  let f : ∀ k, T k := Nat.rec ⟨c,init⟩ fun k s => ⟨(path k s).choose,(path k s).choose_spec.2⟩
  exact ⟨⟨fun k => (f k).1, pick a b, fun _ => ∅, msg ℓ b,
    fun k => (path k (f k)).choose_spec.1⟩,rfl,rfl,rfl,fun k => (f k).2⟩

private theorem contenders {i : Thr A} {r free} (h : Position ℓ a r free c) (hi : Eligible root c i) :
    i = Thr.main ∨ i = Sum.inl a := by
  cases i with
  | inr u => cases u; exact .inl rfl
  | inl x =>
    have hx := St.inl_mem_threads.mp (St.mem_threads.mpr (has_tree hi))
    change x ∈ c.thr.dom at hx
    rw [h.children] at hx
    exact .inr (congrArg Sum.inl (Finset.mem_singleton.mp hx))

private theorem tags {r free} (h : Position ℓ a r free c) :
    tag root c Thr.main = (Thr.main,true) ∧ tag root c (Sum.inl a) = (Sum.inl a,free) := by
  classical
  have owner : ∃ B d, Takes root c Thr.main B d := by
    cases free
    · obtain ⟨d,hd,_⟩ := open_word (root := root) h
      exact ⟨∅,d,hd⟩
    · obtain ⟨d,hd,_⟩ := close_word (root := root) h
      exact ⟨∅,d,hd⟩
  refine ⟨by simp [tag, owner], ?_⟩
  obtain ⟨w,hw,_,hs⟩ := h.lock
  cases free
  · have hn : ¬ ∃ B d, Takes root c (Sum.inl a) B d := by
      rintro ⟨_,_,ha⟩
      have he := takes_free h.child hw ha
      rw [hs] at he
      cases he
    simp [tag, hn]
  · have hh := ready (root := root) ⟨_,h.child⟩ ⟨w,hw,hs⟩
    simp [tag, hh]

theorem losing (h : Position ℓ a 1 false c) (b : Bool) :
    ∃ p : Trace root PUnit, p.state 0 = c ∧ p.starves ℓ a ∧ p.fair .strong ∧ p.propagates ∧
      (if b then p.tagged else p.latest) := by
  classical
  obtain ⟨p,hp,he,hm,H⟩ := build (root := root) h b
  have child (n : ℕ) : p.pick (4*n) = Sum.inl a := by simp [he,pick,probe]
  have last (n : ℕ) : p.pick (4*n+3) = Thr.main ∧ p.miss (4*n+3) = none := by
    cases b <;> simp [he,hm,pick,msg,probe,Nat.add_mod]
  have openLast (n : ℕ) : freeAt b (4*n+3) = true := by simp [freeAt, Nat.add_mod]
  refine ⟨p,hp,⟨?_,?_⟩,?_,?_,?_⟩
  · intro k
    refine ⟨⟨_,(H k).child⟩,?_⟩
    rintro ⟨_,hi,hv⟩
    by_cases ht : probe b k
    · simp [hm,msg,ht] at hv
    · simp [he,pick,ht,Thr.main] at hi
  · intro n
    have hh := H (4*n+3)
    rw [openLast] at hh
    obtain ⟨w,hw,_,hf⟩ := hh.lock
    exact ⟨4*n+3,by omega,⟨w,hw,hf⟩,⟨_,hh.owner⟩,last n⟩
  · intro i hi n
    obtain ⟨j,_,hj⟩ := hi n
    rcases contenders (H j) hj with rfl | rfl
    · exact ⟨4*n+3,by omega,(last n).1⟩
    · exact ⟨4*n,by omega,child n⟩
  · intro i x u _
    refine ⟨4*u, fun k r hk _ hv => ?_⟩
    rw [hm,msg] at hv
    split at hv
    · have := (Prod.mk.inj (Option.some.inj hv)).2
      unfold stamp at this
      omega
    · cases hv
  cases b
  · intro k x r w hv hw
    rw [hm,msg] at hv
    split at hv
    · rename_i ht
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hv)
      obtain ⟨_,hw',hr,_⟩ := (H k).lock
      obtain rfl := Option.some.inj (hw.symm.trans hw')
      have hc : freeAt false k = false := by simp [freeAt,probe] at ht ⊢; omega
      simpa [hc] using hr.symm
    · cases hv
  · apply scheduled_iff.mpr
    constructor
    · intro k
      apply offered
      have hr := p.tick k
      cases hv : p.miss k with
      | none => rw [hv] at hr; exact .inl ⟨_,_,hr⟩
      | some pair => rw [hv] at hr; exact .inr ⟨_,_,hr.2.2⟩
    · intro i hi n
      obtain ⟨k,_,hk⟩ := hi n
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      rcases contenders (H k) (Finset.mem_filter.mp hj).2 with rfl | rfl
      · refine ⟨4*n+3,by omega,?_⟩
        simp only [(last n).1,(tags (H _)).1]
      rw [(tags (H k)).2]
      cases freeAt true k
      · refine ⟨4*n,by omega,?_⟩
        simp [child,(tags (H _)).2,freeAt]
      · have hu : p.pick (4*n+2) = Sum.inl a := by simp [he,pick,probe,Nat.add_mod]
        refine ⟨4*n+2,by omega,?_⟩
        simp [hu,(tags (H _)).2,freeAt,Nat.add_mod]

end
end SSA.FairPools.Spin.Proofs
