module

public import Silmaril.Proofs.SSA.BasePreservation.ObservedHeaps.Trial

/-! The non-unit observation survives the earlier disjoint edits and
fails their footprint test at every choice of its fixed answer. -/

public section
namespace SSA.BasePreservation.ObservedHeaps.Proofs
open Ref Nom SSA.Std BaseStructure Standard Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {i : sig.CTy} {b : Bool}

private theorem unbounded : ¬ Footprints.Owned (offer N []) := by
  intro h
  obtain ⟨x⟩ := Infinite.nonempty N
  let δ : (model N).env [Addr, Addr, Addr] := ((((), x), x), x)
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) δ)
  apply hy (h δ (Heap.single x (.name y)) ((offer_iff (Γ := []) () x x x _).mpr ⟨rfl, .inl ⟨y, rfl⟩⟩) ?_)
  rw [Heap.supp_single, Val.supp_name]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)

private def Blocked : {Γ : Ctx sig} → {l : sig.LTy} → {i : sig.CTy} → RTm (model N) Γ l i → Prop
  | _, _, _, .op _ _ r | _, _, _, .new r => Blocked r
  | _, _, _, .observe A H _ => A ≠ .unit ∧ ¬ Footprints.Owned H
  | _, _, _, _ => False

private theorem no_embedded (t : LTm sig Γ l i) : ¬ Blocked (Conservativity.Sequential.embed (model N) t) := by
  induction t <;> simp_all [Blocked, Conservativity.Sequential.embed]

private theorem blocks {t : RTm (model N) Γ l i} (h : Blocked t) : ¬ ProtectedNames.Check b t := by
  induction t <;> try exact h.elim
  case new ih | op ih => exact ih h
  case observe => exact fun k => h.2 k.1

private theorem pull {t : RTm (model N) Γ l i} (σ : Subst Γ Δ) (h : Blocked (t.subst σ)) : Blocked t := by
  induction t generalizing Δ <;> try exact h.elim
  case new ih | op ih => exact ih _ h
  case observe => exact ⟨h.1, fun k => h.2 (k.substitute _)⟩

private theorem no_value {r : RTm (model N) Γ l .reg} (h : RootBeta.valueHead r) (g : Blocked r) : False := by
  cases r <;> first | exact h | exact g

private theorem resists {r t : RTm (model N) Γ l .reg} (e : ChangeExits.Edit r t) (g : Blocked r) : Blocked t := by
  induction e <;> try exact g.elim
  case same | observe => exact g
  case unit => exact (g.1 rfl).elim
  case discard r eq =>
    rw [eq, wk_eq_subst] at g
    exact pull _ g
  case contract h =>
    cases h with
    | arrow => exact g.elim
    | value _ k => exact (no_value k g).elim
  case expand h =>
    obtain ⟨v, _, eq⟩ := h.toContract.reflect
    exact (no_embedded v (eq.symm ▸ g)).elim
  case new ih | alloc ih | op ih => exact ih g

theorem remaining : IsolatedCell.Remaining (code N) := by
  have g : Blocked (code N).c := ⟨(by intro e; cases e), unbounded⟩
  refine ⟨fun _ e => blocks (resists e g), .inr ⟨?_, fun _ e => blocks (resists e g)⟩⟩
  rintro ⟨⟩ _ ⟨y, v, w, _, h, key, _⟩
  rw [(Weakening.result_iff y v w).mp h |>.2] at key
  exact Finset.notMem_empty _ key

theorem escaping : ProducerTest.Escaping (code N) := by
  refine ⟨⟨(), SepAlg.emp, rfl⟩, ?_⟩
  rintro ⟨⟩ _ y v w _ h
  obtain ⟨rfl, rfl⟩ := (Weakening.result_iff y v w).mp h
  change y ∈ supp (𝔸 := N) (Val.name y, (SepAlg.emp : Heap N))
  rw [supp_prod, Val.supp_name]
  exact Finset.mem_union_left _ (Finset.mem_singleton_self _)

theorem stopped : ¬ ObservationRelay.Ready (code N) (ObservationRelay.relay false (code N).c) := by
  have h (b : Bool) : ¬ ProtectedNames.Relayed b (program N []) := by
    rintro ⟨owned | jump, _⟩
    · exact unbounded owned
    · cases jump
  exact fun k => k.elim (h true) (fun a => h false a.1)

end SSA.BasePreservation.ObservedHeaps.Proofs
