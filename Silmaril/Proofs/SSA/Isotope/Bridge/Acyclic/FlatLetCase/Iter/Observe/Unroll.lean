module

public import Silmaril.Semantics.ITree.Trace.Thms
public import Silmaril.Semantics.NondeterministicTrace.Thms

/-! # Finite traces of weak iteration come from finite unrollings -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Unroll

open Silmaril.Elgot.ITree

variable {E : Type → Type} {A B : Type}

/-- Unroll a weak iteration `n` times, diverging afterwards. -/
@[expose] noncomputable def unroll (f : A → Tree E (B ⊕ A)) : Nat → A → Tree E B
  | 0, _ => diverge
  | n + 1, a => f a >>= Sum.elim pure (unroll f n)

theorem iterate_unfold (f : A → Tree E (B ⊕ A)) (a : A) :
    iterate f a = f a >>= Sum.elim pure (iterate f) :=
  congrFun (iterate_fixpoint f) a

theorem traceLE_unroll (f : A → Tree E (B ⊕ A)) : ∀ n a, TraceLE (unroll f n a) (iterate f a)
  | 0, _ => traceLE_diverge _
  | n + 1, a => by
      rw [iterate_unfold]
      exact TraceLE.bind_right _ fun x => by
        cases x with
        | inl b => exact fun _ h => h
        | inr a' => exact traceLE_unroll f n a'

theorem eq_ret_of_out {X : Type} {t : Tree E X} {x : X} (h : Visible.ret x ∈ out t) : t = pure x := by
  apply out_injective
  rw [Part.eq_some_iff.mpr h]
  exact (out_ret x).symm

theorem eq_vis_of_out {X R : Type} {t : Tree E X} {e : E R} {next : R → Tree E X}
    (h : Visible.vis e next ∈ out t) : t = vis e next := by
  apply out_injective
  rw [Part.eq_some_iff.mpr h, out_vis]

theorem mem_normalize_inr {f : A → Tree E (B ⊕ A)} {t t₁ : Tree E (B ⊕ A)}
    (h : Sum.inr t₁ ∈ normalizeStep f t) : ∃ a, t = pure (.inr a) ∧ t₁ = f a := by
  unfold normalizeStep at h
  obtain ⟨y, hy, hm⟩ := Part.mem_bind_iff.mp h
  rcases y with (b | a) | ⟨e, next⟩
  · simp at hm
  · simp only [Part.mem_some_iff, Sum.inr.injEq] at hm
    exact ⟨a, eq_ret_of_out hy, hm⟩
  · simp at hm

theorem mem_normalize_inl {f : A → Tree E (B ⊕ A)} {t : Tree E (B ⊕ A)} {node : Visible E B (Tree E B)}
    (h : Sum.inl node ∈ normalizeStep f t) :
    (∃ b, t = pure (.inl b) ∧ node = .ret b) ∨
      (∃ (R : Type) (e : E R) (next : R → Tree E (B ⊕ A)),
        t = vis e next ∧ node = .vis e (fun r => resume f (next r))) := by
  unfold normalizeStep at h
  obtain ⟨y, hy, hm⟩ := Part.mem_bind_iff.mp h
  rcases y with (b | a) | ⟨e, next⟩
  · simp only [Part.mem_some_iff, Sum.inl.injEq] at hm
    exact Or.inl ⟨b, eq_ret_of_out hy, hm⟩
  · simp at hm
  · simp only [Part.mem_some_iff, Sum.inl.injEq] at hm
    exact Or.inr ⟨_, e, next, eq_vis_of_out hy, hm⟩

theorem runs_chain {f : A → Tree E (B ⊕ A)} {t : Tree E (B ⊕ A)} {node : Visible E B (Tree E B)}
    (hr : Silmaril.Elgot.Part.Runs (normalizeStep f) t node) :
    ∃ j t', (∀ m, t >>= Sum.elim pure (unroll f (j + m)) = t' >>= Sum.elim pure (unroll f m)) ∧
      Sum.inl node ∈ normalizeStep f t' := by
  induction hr with
  | done h => exact ⟨0, _, fun m => by rw [Nat.zero_add], h⟩
  | more h _ ih =>
    obtain ⟨a, rfl, rfl⟩ := mem_normalize_inr h
    obtain ⟨j, t', hj, hfin⟩ := ih
    refine ⟨j + 1, t', fun m => ?_, hfin⟩
    rw [pure_bind, Sum.elim_inr, show j + 1 + m = (j + m) + 1 by omega]
    exact hj m

theorem hasTrace_resume {f : A → Tree E (B ⊕ A)} :
    ∀ (p : Trace E B) (t : Tree E (B ⊕ A)), HasTrace (resume f t) p →
      ∃ n, HasTrace (t >>= Sum.elim pure (unroll f n)) p
  | .prefix, _, _ => ⟨0, trivial⟩
  | .result b, t, h => by
      obtain ⟨j, t', hj, hfin⟩ := runs_chain ((out_resume_runs_iff f t _).mp h)
      rcases mem_normalize_inl hfin with ⟨b', rfl, hb⟩ | ⟨R, e, next, _, hb⟩
      · cases hb
        refine ⟨j, ?_⟩
        rw [← Nat.add_zero j, hj 0, pure_bind, Sum.elim_inl]
        exact out_ret b
      · cases hb
  | .request e, t, h => by
      obtain ⟨k, hk⟩ := h
      obtain ⟨j, t', hj, hfin⟩ := runs_chain ((out_resume_runs_iff f t _).mp hk)
      rcases mem_normalize_inl hfin with ⟨b', _, hb⟩ | ⟨R, e', next, rfl, hb⟩
      · cases hb
      · obtain ⟨rfl, he, -⟩ := Visible.vis.inj hb
        cases he
        refine ⟨j, fun r => next r >>= Sum.elim pure (unroll f 0), ?_⟩
        rw [← Nat.add_zero j, hj 0, vis_bind, out_vis]
  | .exchange e r tail, t, h => by
      obtain ⟨k, hk, htail⟩ := h
      obtain ⟨j, t', hj, hfin⟩ := runs_chain ((out_resume_runs_iff f t _).mp hk)
      rcases mem_normalize_inl hfin with ⟨b', _, hb⟩ | ⟨R, e', next, rfl, hb⟩
      · cases hb
      · obtain ⟨rfl, he, hk'⟩ := Visible.vis.inj hb
        cases he
        cases hk'
        obtain ⟨m, hm⟩ := hasTrace_resume tail (next r) htail
        refine ⟨j + m, fun r => next r >>= Sum.elim pure (unroll f m), ?_, hm⟩
        rw [hj m, vis_bind, out_vis]

/-- Finite traces of weak iteration are exactly those of its finite unrollings. -/
theorem hasTrace_iterate_iff (f : A → Tree E (B ⊕ A)) (a : A) (p : Trace E B) :
    HasTrace (iterate f a) p ↔ ∃ n, HasTrace (unroll f n a) p := by
  constructor
  · intro h
    have h' : HasTrace (resume f (f a)) p := by
      rw [resume_body]
      exact h
    obtain ⟨n, hn⟩ := hasTrace_resume p (f a) h'
    exact ⟨n + 1, hn⟩
  · rintro ⟨n, hn⟩
    exact traceLE_unroll f n a p hn

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Unroll

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Unroll

open Silmaril.Semantics.NondeterministicTrace

variable {W T X B : Type} [Monoid W]

/-- Unroll a tagged iteration `n` times, with no outcome afterwards. -/
@[expose] noncomputable def unrollT (G : X → Tagged W T (B ⊕ X)) : Nat → X → Tagged W T B
  | 0, _ => Tagged.ofOutcomes ∅
  | n + 1, x => G x >>= Sum.elim pure (unrollT G n)

theorem unrollT_eq (G : X → Tagged W T (B ⊕ X)) :
    ∀ n x, (unrollT G n x).outcomes = ((Finite.unfoldLoop (Elgot.ExceptT.body G))^[n] (fun _ => ∅)) x
  | 0, _ => rfl
  | n + 1, x => by
      rw [Function.iterate_succ_apply', Tagged.unfold_eq_bind]
      change Tagged.outcomes (G x >>= Sum.elim pure (unrollT G n)) = _
      congr 2
      funext y
      cases y with
      | inl b => rfl
      | inr x' =>
        apply Tagged.outcomes_injective
        simp only [Sum.elim_inr, Tagged.outcomes_ofOutcomes]
        exact unrollT_eq G n x'

/-- Tagged iteration is the union of its finite unrollings. -/
theorem outcomes_iter_iff (G : X → Tagged W T (B ⊕ X)) (x : X) (o : Except T B × W) :
    o ∈ Tagged.outcomes (Silmaril.Elgot.iter G x) ↔ ∃ n, o ∈ (unrollT G n x).outcomes := by
  obtain ⟨r, w⟩ := o
  rw [Tagged.mem_iter]
  constructor
  · intro h
    induction h with
    | done h => exact ⟨1, by rw [unrollT_eq]; exact Or.inl h⟩
    | more h _ ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [unrollT_eq] at hn ⊢
      rw [Function.iterate_succ_apply']
      exact Or.inr ⟨_, _, _, h, hn, rfl⟩
  · rintro ⟨n, hn⟩
    rw [← Tagged.mem_iter]
    have hle : ∀ n, (Finite.unfoldLoop (Elgot.ExceptT.body G))^[n] (fun _ => ∅) ≤
        fun a => Tagged.outcomes (Silmaril.Elgot.iter G a) := by
      intro n
      induction n with
      | zero => intro a; exact Set.empty_subset _
      | succ n ih =>
        rw [Function.iterate_succ_apply', Tagged.iter_eq_lfp]
        rw [Tagged.iter_eq_lfp] at ih
        calc _ ≤ Finite.unfoldLoop (Elgot.ExceptT.body G) (Finite.unfoldLoop (Elgot.ExceptT.body G)).lfp :=
              (Finite.unfoldLoop (Elgot.ExceptT.body G)).monotone ih
          _ = _ := OrderHom.map_lfp _
    rw [unrollT_eq] at hn
    exact hle n x hn

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Unroll
