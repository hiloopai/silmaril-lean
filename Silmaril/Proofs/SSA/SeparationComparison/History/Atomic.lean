module

public import Silmaril.SSA.SeparationComparison.History.Defs

/-! Atomic invariant restoration on two cells of Neel Krishnaswami's
release/acquire machine. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.History.Proofs
open Nom SepAlg Machine RA

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {D : Finset A} {τ x : A} {U : View A} {h : WStore A V} {P : V → Prop}

/-- Separate the updated cells and derive cross-compatibility from the
well-formed whole produced by the actual step. -/
private theorem safe_update {a : (raSig A V).Act} {F : Upd A V ((raSig A V).R a)}
    {R : (raSig A V).R a → View A → Prop}
    (sa : supp a ⊆ D) (hu : h.1.val τ = some (.view U))
    (step : ∀ w, (raMachine A V).step a w = relStep (Out τ x F) w)
    (ok : ∀ (w : WStore A V) H, w.1.val τ = some (.view U) → w.1.val x = some (.hist H) →
      (raW A V).step a w ≠ none)
    (change : ∀ H, Messages x P H → ∀ b c o, F (.view U) (.hist H) b c o →
      ∃ U' H', c = .view U' ∧ o = some (.hist H') ∧ Messages x P H' ∧
        (∀ y, U.ts y ≤ U'.ts y) ∧ R b U') :
    (raW A V).Safe (Shared x P) D (Tree.op a) h (fun _ => Post τ U R) := by
  have support := Tree.supports_op ((supp_supports a).mono (Finset.coe_subset.mpr sa))
  refine ⟨fun K t k => (K = D ∧ t = Tree.op a ∧ k = h) ∨
    ∃ b, t = Tree.ret b ∧ Supports (↑K : Set A) t ∧ (b, k) ∈ Post τ U R,
    .inl ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro K t k (⟨rfl, rfl, rfl⟩ | ⟨b, rfl, sb, hb⟩)
  · refine ⟨support, fun _ eq => (Tree.ret_ne_node _ _ _ eq.symm).elim, ?_⟩
    rintro s p g w ⟨H, ex, inv⟩ j f
    change Join k.1 s.1 p.1 at j
    change Join p.1 g.1 w.1 at f
    have pu := Store.join_val j hu
    have px := Store.join_val (join_comm j) ex
    have wu := Store.join_val f pu
    have wx := Store.join_val f px
    refine ⟨fun b _ e => Tree.node_act_inj e ▸ ok w H wu wx, ?_⟩
    intro B N z w' st _
    have sz := (st.supports support).mono (Finset.coe_subset.mpr
      (Finset.union_subset_union (Finset.subset_union_left (s₂ := supp w)) subset_rfl))
    obtain ⟨O, b, eq, mem, sub, _, _, rfl⟩ := step_op_iff.mp st.step.of_sub
    obtain ⟨_, ne, _, _, _, _, e, e', res, endval⟩ := relStep_mem ((step _).symm.trans eq) mem sub
    rw [wu] at e
    rw [wx] at e'
    obtain rfl := Option.some.inj e
    obtain rfl := Option.some.inj e'
    obtain ⟨U', H', rfl, rfl, inv', adv, result⟩ := change H inv _ _ _ res
    let v := some (RA.Cell.view U' : RA.Cell A V)
    let o := some (RA.Cell.hist H')
    have pτ := Store.join_none j (hu ▸ Option.some_ne_none _)
    have pk := Store.join_none (join_comm j) (ex ▸ Option.some_ne_none _)
    have fg := Store.join_none f (pu ▸ Option.some_ne_none _)
    have fx := Store.join_none f (px ▸ Option.some_ne_none _)
    have j' := Store.join_put (join_comm (Store.join_put (join_comm j) pk o))
      ((Store.put_val_ne _ o ne).trans pτ) v
    have f' : Join ((p.1.put x o).put τ v) g.1 w'.1 := by
      rw [endval]
      exact Store.join_put (Store.join_put f fx o) fg v
    have wf := w'.wf.down f'
    exact ⟨⟨_, wf.down j'⟩, ⟨_, wf.down (join_comm j')⟩, ⟨_, wf⟩,
      ⟨H', Store.put_val_self .., inv'⟩, j', f',
      .inr ⟨b, rfl, sz, U', Store.put_val_self .., adv, result⟩⟩
  · exact safeF_ret sb hb

omit [Infinite A] [Nominal A V] in
private theorem publish {H : Hist A V} (m : Messages x P H) {v : V} (hv : P v)
    (U : View A) (t : ℕ) : Messages x P (H.add t (v, U.set x t)) := by
  intro s z K eq
  by_cases st : s = t
  · subst s
    rw [Hist.add_msg_self] at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨hv, View.set_ts_self ..⟩
  · exact m s z K ((Hist.add_msg_ne _ _ st).symm.trans eq)

omit [Infinite A] in
private theorem advance (K : View A) {t : ℕ} (ht : U.ts x ≤ t)
    (old : ∀ y, U.ts y ≤ K.ts y) : ∀ y, U.ts y ≤ (K.set x t).ts y := by
  intro y
  by_cases e : y = x
  · simpa only [e, View.set_ts_self]
  · rw [View.set_ts_ne _ _ e]
    exact old y

theorem read_safe (hu : h.1.val τ = some (.view U))
    (sa : supp (⟨RKind.read, (τ, x)⟩ : (raSig A V).Act) ⊆ D) :
    (raW A V).Safe (Shared x P) D (Tree.op ⟨RKind.read, (τ, x)⟩) h
      (fun _ => Post τ U fun v _ => P v) := by
  refine safe_update sa hu (F := readF x) (fun _ => rfl)
    (fun _ _ a b => raW_read_ne_none a b) ?_
  rintro H hm b c o ⟨_, _, t, K, e, f, _, msg, rfl, rfl⟩
  obtain rfl := RA.Cell.view.inj e
  obtain rfl := RA.Cell.hist.inj f
  exact ⟨_, H, rfl, rfl, hm, fun y => le_max_left _ _, (hm t b K msg).1⟩

theorem write_safe {v : V} (hv : P v) (hu : h.1.val τ = some (.view U))
    (sa : supp (⟨RKind.write, (τ, x, v)⟩ : (raSig A V).Act) ⊆ D) :
    (raW A V).Safe (Shared x P) D (Tree.op ⟨RKind.write, (τ, x, v)⟩) h
      (fun _ => Post τ U fun _ K => U.ts x < K.ts x) := by
  refine safe_update sa hu (F := writeF x v) (fun _ => rfl)
    (fun _ H a b => sub_step_ne_none.mpr (write_ne_none_iff.mpr ⟨U, H, a, b⟩)) ?_
  rintro H hm b c o ⟨_, _, t, e, f, lt, _, rfl, rfl⟩
  obtain rfl := RA.Cell.view.inj e
  obtain rfl := RA.Cell.hist.inj f
  exact ⟨_, _, rfl, rfl, publish hm hv U t, advance U lt.le fun _ => le_rfl,
    by simpa only [View.set_ts_self] using lt⟩

theorem cas_safe {test v : V} (hv : P v) (hu : h.1.val τ = some (.view U))
    (sa : supp (⟨RKind.cas, (τ, x, test, v)⟩ : (raSig A V).Act) ⊆ D) :
    (raW A V).Safe (Shared x P) D (Tree.op ⟨RKind.cas, (τ, x, test, v)⟩) h
      (fun _ => Post τ U fun b K => (b = true ∧ P test ∧ U.ts x < K.ts x) ∨
        (b = false ∧ ∃ u, P u ∧ u ≠ test)) := by
  refine safe_update sa hu (F := casF x test v) (fun _ => rfl) ?_ ?_
  · intro w H a b
    exact sub_step_ne_none.mpr (cas_ne_none_iff.mpr
      (read_ne_none_iff.mp (read_ne_none_of_wf w.wf a b)))
  · rintro H hm b c o ⟨_, _, t, u, K, e, f, le, msg, res⟩
    obtain rfl := RA.Cell.view.inj e
    obtain rfl := RA.Cell.hist.inj f
    have p := (hm t u K msg).1
    have up : ∀ y, U.ts y ≤ (U ⊔ K).ts y := fun _ => le_max_left _ _
    rcases res with ⟨ne, rfl, rfl, rfl⟩ | ⟨eq, _, rfl, rfl, rfl⟩
    · exact ⟨_, H, rfl, rfl, hm, up, .inr ⟨rfl, u, p, ne⟩⟩
    · have lt : U.ts x < t + 1 := Nat.lt_succ_of_le le
      exact ⟨_, _, rfl, rfl, publish hm hv _ _, advance _ lt.le up,
        .inl ⟨rfl, eq ▸ p, by simpa only [View.set_ts_self] using lt⟩⟩

end SSA.SeparationComparison.History.Proofs
