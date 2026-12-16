module

public import Silmaril.SSA.ExecGhost.Observation.Defs

/-! # Decision 41 in Neel Krishnaswami's unrestricted and typed ghost machines -/

public section

namespace SSA.ExecGhost.Proofs

open Nom SepAlg Machine

variable {𝔸 W A Sorts X : Type} {El : Sorts → Type} {S : ActSig}
  [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 A] [NomSepAlg 𝔸 W]
  [∀ s, Nominal 𝔸 (El s)] {w : W}

/-- Any permutation fixing the family and the whole fixes the unique
witness, even if it permutes the splits of that whole. -/
theorem determines_supp {P : Fam 𝔸 A W} {e : A} (h : Determines P w e) :
    supp (𝔸 := 𝔸) e ⊆ supp P ∪ supp w := by
  obtain ⟨⟨g, v, hj, hp⟩, hu⟩ := h
  apply supp_subset
  intro π hπ
  apply hu
  have eq : π • w = w := supp_supports w π fun a ha => hπ a (Finset.mem_union_right _ ha)
  exact ⟨π • g, π • v, eq ▸ NomSepAlg.join_smul π hj,
    Fam.smul_mem (fun a ha => hπ a (Finset.mem_union_left _ ha)) hp⟩

theorem observe_set {P : Fam 𝔸 A W} {e : A} (h : Determines P w e) :
    observeSet P w = {Res.mk ∅ (e, w)} := by
  have he := Finset.sdiff_eq_empty_iff_subset.mpr (determines_supp h)
  ext o
  constructor
  · rintro ⟨b, g, v, hj, hp, rfl⟩
    rw [h.2 _ ⟨g, v, hj, hp⟩, he]
    rfl
  · rintro rfl
    obtain ⟨g, v, hj, hp⟩ := h.1
    exact ⟨e, g, v, hj, hp, by rw [he]⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {s : Sorts} {P : Fam 𝔸 (El s) W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem observe_step {e : El s} (h : Determines P w e) :
    (M.withGhost El).step (obsA S s P) w = some {Res.mk ∅ (e, w)} := by
  change orFault (observeSet P w) = _
  rw [observe_set h, orFault_singleton]
  rfl

/-- A fixed witness at the framed precondition suffices for the concurrent
read-only predicate. Unrelated states need not have unique witnesses. -/
theorem observe_readonly (D : Finset 𝔸) {v : W} {e : El s}
    (h : ∀ g w, Join v g w → Determines P w e) :
    (M.withGhost El).psiRo (El s) D (observeT S s P) v := by
  exact psiRo_op (a := obsA S s P) (b := e) D fun g w hj => observe_step (h g w hj)

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- On the pinned typed machine an observation either faults or has a
unique witness and a singleton outcome. -/
theorem typed_observe (hn : (M.withGhostT El).step (obsA S s P) w ≠ none) :
    ∃ e, Determines P w e ∧ (M.withGhostT El).step (obsA S s P) w = some {Res.mk ∅ (e, w)} := by
  have hf : P.Functional := only_mem hn
  rw [withGhostT_step_observe hf] at hn
  have hne : observeSet P w ≠ ∅ := by
    intro he
    exact hn (by rw [orFault, ite_eq_left he]; rfl)
  obtain ⟨_, e, g, v, hj, hp, _⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have h : Determines P w e :=
    ⟨⟨g, v, hj, hp⟩, fun _ ⟨_, _, hj', hp'⟩ => hf hj' hj hp' hp⟩
  refine ⟨e, h, ?_⟩
  rw [withGhostT_step_observe hf, observe_set h, orFault_singleton]
  rfl

/-- No separate observation hypothesis is needed on a fault-free typed run. -/
theorem valid_of_no_fault [Nominal 𝔸 X] (exec : S.Kind → Prop) {σ : St 𝔸 (ghostSig 𝔸 S El W) X}
    (hn : ¬ (M.withGhostT El).PoolFaults σ w) :
    Valid (kinds exec) (M.withGhostT El) σ w := by
  rintro τ v hr i (k | k) a f ht hp
  · by_cases h : exec k <;> simp [kinds, h] at hp
  · cases k with
    | inhale _ | exhale _ | new => cases hp
    | observe s =>
      have hk : (M.withGhostT El).step (obsA S s a) v ≠ none :=
        fun hh => hn ⟨τ, v, hr, .base ht hh⟩
      obtain ⟨b, _, hb⟩ := typed_observe hk
      exact ⟨b, hb⟩

/-- Agreement with pure return includes the absence of extra exits,
divergence and blocking beside fitting frames. -/
theorem observe_agrees (D : Finset 𝔸) {v : W} {e : El s}
    (h : ∀ g w, Join v g w → Determines P w e) :
    (M.withGhost El).AgreeNom D (observeT S s P) (Tree.ret e) v := by
  exact (agreeAlong_op_ret (a := obsA S s P) (b := e) fun g w hj =>
    observe_step (h g w hj)).agreeNom D

/-- Precondition-local functionality suffices on the unrestricted machine. -/
theorem valid_of_determines [Nominal 𝔸 X] (exec : S.Kind → Prop)
    {σ : St 𝔸 (ghostSig 𝔸 S El W) X}
    (h : ∀ τ v, (M.withGhost El).PoolReaches σ w τ v →
      ∀ i s (P : Fam 𝔸 (El s) W) f, τ.tree i = some (Tree.node ⟨.inl (.inr (.observe s)), P⟩ f) →
        ∃ e, Determines P v e) :
    Valid (kinds exec) (M.withGhost El) σ w := by
  rintro τ v hr i (k | k) a f ht hp
  · by_cases h : exec k <;> simp [kinds, h] at hp
  · cases k with
    | inhale _ | exhale _ | new => cases hp
    | observe s =>
      obtain ⟨b, hb⟩ := h τ v hr i s a f ht
      exact ⟨b, observe_step hb⟩

end SSA.ExecGhost.Proofs
