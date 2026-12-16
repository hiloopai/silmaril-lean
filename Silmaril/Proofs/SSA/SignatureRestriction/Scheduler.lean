module

public import Silmaril.SSA.SignatureRestriction.Closed.Thms

/-! Compare the actual closed SC scheduler, modulo private-name renaming. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Machine
open RAV (PRelab)

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] {S U : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} {hf : f.RetBij} {M : Machine 𝔸 U W}
  {σ σ' : St 𝔸 S X} {τ τ' : St 𝔸 U X} {w w' : W} {B : Finset 𝔸}

private abbrev Next (M : Machine 𝔸 U W) (a : St 𝔸 U X × W) (B : Finset 𝔸) (b : St 𝔸 U X × W) :=
  M.PoolStep a.1 a.2 B b.1 b.2

private theorem chain_ends {a b : St 𝔸 U X × W} (h : Chain (Next M) a B b) :
    M.PoolReaches a.1 a.2 b.1 b.2 ∧ ∀ x, b.1.Done x → M.PoolExits a.1 a.2 B x b.2 := by
  induction h with
  | refl => exact ⟨.refl _ _, fun _ hx => .done hx⟩
  | step hs _ ih => exact ⟨.step hs ih.1, fun x hx => .step hs (ih.2 x hx)⟩

/-- Apply the same fresh-run arguments in both directions. -/
private theorem carry {L : Machine 𝔸 S W} (hL : L.Equivariant) (hM : M.Equivariant)
    (R : St 𝔸 S X → St 𝔸 U X → Prop)
    (go : ∀ {s t v B s' v'}, R s t → L.PoolStep s v B s' v' → Disjoint B (supp t) →
      ∃ t', M.PoolStep t v B t' v' ∧ R s' t')
    (done : ∀ {s t x}, R s t → s.Done x → t.Done x)
    (bot : ∀ {s t i}, R s t → s.tree i = some ⊥ → t.tree i = some ⊥)
    (bad : ∀ {s t v}, R s t → L.PoolFault s v → M.PoolFault t v)
    (dead : ∀ {s t v}, R s t → L.PoolStuck s v → M.PoolStuck t v)
    (h : R σ τ) (w : W) :
    (∀ o, L.withSched.ExitsTo (run σ) w o → M.withSched.ExitsTo (run τ) w o) ∧
    (L.withSched.Faults (run σ) w → M.withSched.Faults (run τ) w) ∧
    (L.withSched.Diverges (run σ) w → M.withSched.Diverges (run τ) w) ∧
    (L.withSched.Blocked (run σ) w → M.withSched.Blocked (run τ) w) := by
  let P (s : St 𝔸 S X) (v : W) (a : St 𝔸 U X × W) := R s a.1 ∧ v = a.2
  let F (a : St 𝔸 U X × W) := supp (𝔸 := 𝔸) a.1
  have next : ∀ s v a B s' v', P s v a → L.PoolStep s v B s' v' → Disjoint B (F a) →
      ∃ a', Next M a B a' ∧ P s' v' a' := by
    rintro s v ⟨t, u⟩ B s' v' ⟨hr, rfl⟩ hs hd
    obtain ⟨t', ht, hr'⟩ := go hr hs hd
    exact ⟨(t', v'), ht, hr', rfl⟩
  have start : P σ w (τ, w) := ⟨h, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro o hx
    obtain ⟨B, x, v, hs, rfl⟩ := (exitsTo_run_iff hL).mp hx
    obtain ⟨C, y, u, s, a, path, ⟨hr, rfl⟩, hy, eq⟩ :=
      PoolExits.chain hL P F (Next M) next hs start
    exact (exitsTo_run_iff hM).mpr ⟨C, y, a.2, (chain_ends path).2 y (done hr hy), eq⟩
  · intro hb
    obtain ⟨n, hn⟩ := ((faults_run_iff hL).mp hb).faultsIn
    apply (faults_run_iff hM).mpr
    suffices ∀ n s t v, R s t → L.PoolFaultsIn n s v → M.PoolFaults t v from this n σ τ w h hn
    intro n; induction n with
    | zero => exact fun _ t v hr hs => ⟨t, v, .refl _ _, bad hr hs⟩
    | succ n ih =>
      intro s t v hr hs
      obtain ⟨B, s', v', hstep, hd, rest⟩ := PoolFaultsIn.avoid hL hs (supp t)
      obtain ⟨t', ht, hr'⟩ := go hr hstep hd
      obtain ⟨z, u, path, hz⟩ := ih _ _ _ hr' rest
      exact ⟨z, u, .step ht path, hz⟩
  · intro hi
    apply (diverges_run_iff hM).mpr
    refine ⟨fun t v => ∃ s, R s t ∧ L.withSched.Diverges (run s) v, ⟨σ, h, hi⟩, ?_⟩
    rintro t v ⟨s, hr, hi⟩
    rcases diverges_run_step hL hi (supp t) with ⟨i, ht⟩ | ⟨B, s', v', hs, hd, rest⟩
    · exact .inl ⟨i, bot hr ht⟩
    · obtain ⟨t', ht, hr'⟩ := go hr hs hd
      exact .inr ⟨B, t', v', ht, s', hr', rest⟩
  · intro hb
    obtain ⟨_, _, _, a, path, ⟨hr, rfl⟩, hs⟩ :=
      PoolDeadlocks.chain hL P F (Next M) next ((blocked_run_iff hL).mp hb) start
    exact (blocked_run_iff hM).mpr ⟨a.1, a.2, (chain_ends path).1, dead hr hs⟩

/-- All four SC scheduler observations agree, even on faulting or unsafe states. -/
theorem scheduled (hE : M.Equivariant) (h : PRelab f hf σ τ) (w : W) :
    (∀ o, (M.restrict f).withSched.ExitsTo (run σ) w o ↔ M.withSched.ExitsTo (run τ) w o) ∧
    ((M.restrict f).withSched.Faults (run σ) w ↔ M.withSched.Faults (run τ) w) ∧
    ((M.restrict f).withSched.Diverges (run σ) w ↔ M.withSched.Diverges (run τ) w) ∧
    ((M.restrict f).withSched.Blocked (run σ) w ↔ M.withSched.Blocked (run τ) w) := by
  have hR := restrict_equivariant hE f
  have a := carry hR hE (PRelab f hf) (fun r s _ => closed_step r s) (fun r => r.done_iff.mp)
    (fun r ht => (r.right ht).trans (congrArg some (Tree.relabel₀_bot f hf)))
    (fun r => (closed_fault r).mp) (fun r => (closed_stuck r).mp) h w
  have b := carry hE hR (fun t s => PRelab f hf s t)
    (fun r s => (closed_step_back_iff r s).mpr) (fun r => r.done_iff.mpr)
    (fun r ht => by
      obtain ⟨_, hs, e⟩ := r.left ht
      exact hs.trans (congrArg some (Tree.relabel₀_eq_bot.mp e.symm)))
    (fun r => (closed_fault r).mpr) (fun r => (closed_stuck r).mpr) h w
  exact ⟨fun o => ⟨a.1 o, b.1 o⟩, ⟨a.2.1, b.2.1⟩, ⟨a.2.2.1, b.2.2.1⟩, ⟨a.2.2.2, b.2.2.2⟩⟩

/-- Equality of the released outcome sets. Blocking is separate in `scheduled`. -/
theorem out_eq (hE : M.Equivariant) (h : PRelab f hf σ τ) (w : W) :
    (M.restrict f).withSched.out (run σ) w = M.withSched.out (run τ) w := by
  obtain ⟨he, hb, hd, _⟩ := scheduled hE h w
  unfold Machine.out
  rw [hb, hd]
  split
  · rfl
  · apply congrArg some
    apply Set.ext
    rintro (_ | o)
    · simp
    · simpa only [Set.mem_ofPred_eq, Option.some.injEq, Option.some_ne_none, and_false, or_false,
        Machine.ExitsTo] using he o

end SSA.SignatureRestriction.Proofs
