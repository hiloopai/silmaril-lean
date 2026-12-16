module

public import Silmaril.Proofs.SSA.CASWinners.Flip.Invariant

public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV CASOutcomes
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {l : A} {out : Val A → X} {m n : Mem A} {V U : RA.View A} {B : Finset A}
    {σ : St A (Atomic.asig A) X} {c : St A (Atomic.asig A) X × Views A}
    {vs : Views A} {z : Option (Val A)}

-- Equate the history counter with the CAS reply, covering any allocation
-- timestamp. In particular the winner cannot read a stale mismatch.
theorem election {d : Val A} {b : Val A ⊕ PUnit.{1}}
    (hm : Stored l m z) (hd : Candidate d)
    (hs : (Atomic.mach A).ActStep ⟨.inr .cas, ((l, .num 0, d), V)⟩ m B (b, U) n) :
    ∃ w, Stored l n (some w) ∧
      ((z = none ∧ w = d ∧ b = .inr .unit ∧ writes m n = 1) ∨
        (z = some w ∧ b ≠ .inr .unit ∧ writes m n = 0)) := by
  obtain ⟨O, step, mem, sub, disj⟩ := hs
  cases z with
  | none =>
    obtain ⟨t, ht, P, e⟩ := hm
    let h := Hist.one t ht (.num 0, P)
    have hc : h.Chain := Hist.chain_one t ht _
    obtain ⟨hv, rfl, _⟩ := Atomic.cas_mem e step mem sub
    have ha : Step l h.lastVal d V m b U n := by
      rw [show h.lastVal = .num 0 from Hist.lastVal_one ..]
      exact ⟨O, step, mem, sub, disj⟩
    have ht' : h.lastTs ≤ V.ts l := by simpa [h] using hv
    obtain ⟨hit, _, rfl⟩ := (CASRetry.last_iff e hc ht').1 ha
    let H := h.add (h.lastTs + 1) (Nat.succ_pos _) (d, U)
    have f : (m.insert l ⟨H⟩).val l = some ⟨H⟩ := FMap.val_insert_self ..
    refine ⟨d, ⟨hd, .inr ⟨H, f, hc.add_succ _, Hist.lastVal_add _ _ _ (Nat.lt_succ_self _)⟩⟩,
      .inl ⟨rfl, rfl, hit, ?_⟩⟩
    unfold writes
    apply ite_eq_left
    exact ⟨l, h, H, e, f, (Hist.firstTs_add _ _ (Nat.lt_succ_self _)).symm,
      lt_of_lt_of_eq (Nat.lt_succ_self _) (Hist.lastTs_add _ _ (Nat.lt_succ_self _)).symm⟩
  | some w =>
    obtain ⟨hw, missing | ⟨h, e, hc, last⟩⟩ := hm
    · obtain ⟨_, loc, _⟩ := Atomic.cas_ne_none (step.trans_ne (Option.some_ne_none _))
      rw [missing] at loc
      cases loc
    obtain ⟨_, _, _, _, miss, _, rfl⟩ | ⟨bad, _⟩ := Atomic.cas_mem_chain hc e step mem sub
    · exact ⟨w, ⟨hw, .inr ⟨h, e, hc, last⟩⟩, .inr ⟨rfl, miss ▸ Sum.inl_ne_inr,
        writes_zero fun _ _ eq => .inl eq⟩⟩
    · rcases hw with rfl | rfl <;> simp [last] at bad

theorem advance (hm : Stored l m z) (all : Tracks l out z σ)
    (hs : RPoolStep (Atomic.mach A) (σ, vs) m B c n) :
    ∃ z', Stored l n z' ∧ Tracks l out z' c.1 ∧
      ((z' = z ∧ writes m n = 0) ∨ (z = none ∧ z' ≠ none ∧ writes m n = 1)) := by
  cases hs
  all_goals
    have atNode := ‹σ.tree _ = _›
    have hi := St.mem_threads.2 ⟨_, atNode⟩
    have supported := St.hasSupp_tree atNode
    have ok := all _ _ atNode
    generalize eq : Tree.node _ _ = t at ok
    cases ok
  all_goals first
    | exact (Tree.ret_ne_node _ _ _ eq.symm).elim
    | have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kinds

  case base.contender.refl =>
    rename_i d hd arg κ b _ step
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    obtain ⟨w, stored, hit | miss⟩ := election hm hd step
    · have old : Tracks l out (some w) σ := fun i t h => (all i t h).elect hit.1 w
      exact ⟨_, stored, old.set hi (hasSupp_sub supported b) .stop,
        .inr ⟨hit.1, Option.some_ne_none w, hit.2.2.2⟩⟩
    · rw [miss.1] at all
      exact ⟨_, stored, all.set hi (hasSupp_sub supported b) .stop, .inl ⟨miss.1.symm, miss.2.2⟩⟩
  case base.unshare.refl =>
    rename_i w k sub arg κ b _ act
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    obtain ⟨_, step, mem, bound, _⟩ := act
    obtain ⟨hw, missing | ⟨h, e, hc, last⟩⟩ := hm
    · obtain ⟨_, loc, _⟩ := Atomic.unshare_ne_none (step.trans_ne (Option.some_ne_none _))
      rw [missing] at loc; cases loc
    obtain ⟨read, t, ht, _, _, _, rfl⟩ := Atomic.unshare_mem_chain hc e step mem bound
    have result : b = w := read.trans last
    refine ⟨some w, ⟨hw, .inr ⟨_, FMap.val_insert_self .., Hist.chain_one t ht _,
      (Hist.lastVal_one ..).trans last⟩⟩, ?_, .inl ⟨rfl, writes_wr ..⟩⟩
    apply all.set hi (hasSupp_sub supported b)
    rwa [result]
  case base.free.refl =>
    rename_i w k sub arg κ b _ act
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    obtain ⟨_, step, mem, bound, _⟩ := act
    change (RAV.mach A).step ⟨Std.SEOpD16.free, (arg, _)⟩ m = _ at step
    obtain ⟨_, e, _⟩ := RAV.free_ne_none (step.trans_ne (Option.some_ne_none _))
    obtain ⟨_, _, _, rfl⟩ := RAV.free_mem e step mem bound
    exact ⟨some w, ⟨hm.1, .inl (FMap.val_erase_self ..)⟩,
      all.set hi (hasSupp_sub supported b) sub, .inl ⟨rfl, writes_erase ..⟩⟩
  case fork.fork.refl =>
    rename_i κ sub
    cases Tree.node_inj eq
    exact ⟨z, hm, (all.set hi (hasSupp_sub supported _) (sub _)).add _ (hasSupp_sub supported _) (sub _),
      .inl ⟨rfl, writes_zero fun _ _ h => .inl h⟩⟩
  case join.join.refl =>
    rename_i i id k _ ready a κ sub
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    obtain ⟨t, e, ended⟩ := ready
    have childCode := all (.inl id) t.1 (show σ.tree (.inl id) = some t.1 by simp [St.tree, e])
    cases z with
    | none => exact (childCode.ended ended rfl).elim
    | some w =>
      exact ⟨_, hm, (all.set hi (hasSupp_sub supported _) (sub w)).drop _,
        .inl ⟨rfl, writes_zero fun _ _ h => .inl h⟩⟩

end SSA.CASWinners.Flip.Proofs
