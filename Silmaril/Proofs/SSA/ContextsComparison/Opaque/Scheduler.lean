module

public import Silmaril.Proofs.SSA.ContextsComparison.Opaque.Single
public import Silmaril.Proofs.SSA.ContextsComparison.Opaque.Model

/-! # Relating finite replay to exits of the original scheduler -/

public section

noncomputable section

namespace SSA.ContextsComparison.Opaque.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

variable {X : Type} [Nominal ℤ X] {Q : Finset ℤ → Set (X × Piece)}
  {c : threads.Tr X} {D : Finset ℤ} {v w : World}

/-- Pull a scheduler exit back along a growing finite support. The
pin's chain theorem renames fresh names away from that support. -/
theorem to_trace (hs : I.Mt.SafeD threads.sem Q (fun _ => ∅) D c (piece v))
    (j : Join v blue w) {o} (ho : I.Mt.withSched.ExitsTo (run (start c)) w o) :
    ∃ n t x, Trace n (D, w) c t x := by
  have eqv := Model.mt_equivariant equivariant
  obtain ⟨B, x, u, hex, _⟩ := (Machine.exitsTo_run_iff eqv).mp ho
  let R (σ : St ℤ I.sig X) (w' : World) (E : Finset ℤ) :=
    ∃ c' p, σ = start c' ∧ I.Mt.SafeD threads.sem Q (fun _ => ∅) E c' (piece p) ∧
      Join p blue w' ∧ (∀ {n t x}, Trace n (E, w') c' t x → ∃ i, Trace i (D, w) c t x)
  have step (σ : St ℤ I.sig X) (u E B σ' u') (r : R σ u E)
      (st : I.Mt.PoolStep σ u B σ' u') (dis : Disjoint B E) : ∃ E', True ∧ R σ' u' E' := by
    obtain ⟨d, p, rfl, safe, hj, prev⟩ := r
    cases st with
    | base atNode hb _ =>
      obtain ⟨rfl, head⟩ := only_main safe.supports atNode
      obtain ⟨a, κ, e, ea, rfl⟩ := Tree.forget_eq_node head
      subst_vars
      obtain ⟨q, jq, hq⟩ := (safe.unfold.base _ _ _ rfl _ _ hj).2 _ _ _ hb dis
      exact ⟨_, trivial, _, q, rfl, hq, jq, fun h => prev (.node (.mk hb dis) h)⟩
    | fork hn _ _ | join hn _ | detach hn _ | newlock hn _ _ | acquire hn _
    | release hn _ | destroy hn _ => exact (no_thread safe hj hn).elim
  have init : R (start c) w D := ⟨c, v, rfl, hs, j, fun h => ⟨_, h⟩⟩
  obtain ⟨_, y, u', _, E, _, ⟨d, _, rfl, hd, _, prev⟩, done, _⟩ :=
    Machine.PoolExits.chain eqv R id (fun _ _ _ => True) step hex init
  have e := Tree.forget_eq_ret (only_main hd.supports (St.done_iff.mp done).1).2
  obtain ⟨n, h⟩ := prev (e.symm ▸ Path.ret (E, u') y)
  exact ⟨n, _, _, h⟩

/-- Every replayed return is a legal exit. No bound names or individual
steps need to be visible to the observer. -/
theorem of_trace {n s t x} (h : Trace n s c t x)
    (hs : I.Mt.SafeD threads.sem Q (fun _ => ∅) s.1 c (piece v)) (j : Join v blue s.2) :
    ∃ B, I.Mt.PoolExits (start c) s.2 B x t.2 := by
  induction h generalizing v with
  | ret => exact ⟨∅, .done (done_ret hs.supports)⟩
  | node st _ ih =>
    cases st with
    | mk hb dis =>
      obtain ⟨q, jq, hq⟩ := (hs.unfold.base _ _ _ rfl _ _ j).2 _ _ _ hb dis
      obtain ⟨B, hB⟩ := ih hq jq
      have atNode := St.tree_init_main ⟨_, Tree.forget_supports hs.supports⟩
      conv at atNode => rhs; erw [Tree.forget_node]
      exact ⟨_, .step (.base atNode hb (dis.mono_right (known hs.supports))) hB⟩

end SSA.ContextsComparison.Opaque.Proofs
