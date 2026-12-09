module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.DirectedRun
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.RefineShape
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Reflection
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.Normalize
public import Silmaril.SSA.Isotope.LetCase.Ordered.Defs

/-! # Proofs: ordered readback for one directed inequality

At a separated environment, inclusion of directed runs of two request heads
reflects into refinement over `lo ⊑ hi`:
- the pending tag at the empty log identifies the left head. The right head
  must be the same primitive at the same operand, or the left head is `lo`
  and the right head is `hi`;
- the left head's own labelled exchange then cancels against the right head's
  continuation at every reply. `hi` answering as `lo` uses the same
  continuation, and own labels are unambiguous;
- an empty reply type has no shape, and every continuation is then equal;
- continuations are compared shape by shape, with fresh atoms, and refinement
  shape extensionality closes the slot.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (AbortEquiv AbortSequence Derivation Equiv HasType Refinement Tm TypedRenaming)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetSeq.StraightLine.Structural (Event Log)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Ordered.Directed (DirSig dirModel extra dirTheory)
open scoped LetSeq.StraightLine.Structural

set_option backward.isDefEq.respectTransparency false

variable {α Ψ : Type} [HasTy Ψ (Ty α)] {S T : Ty α}

local notation "Σ'" => DirSig Ψ S T
local notation "Q" => Ordered.caseTheory (dirTheory (Ψ := Ψ) (S := S) (T := T))

/-! ## The directed theory is stable under renaming -/

theorem dir_renameStable : RenameStable (Φ := Σ') Q := by
  intro n m β β' a b A ρ h
  rcases h with ⟨t, rfl, rfl⟩ | h
  · exact Or.inl ⟨t.rename ρ.toFun, rfl, rfl⟩
  · right
    cases h with
    | sequence h => exact .sequence (h.rename ρ)
    | unsequence h => exact .unsequence (h.rename ρ)

theorem refine_of_abortEquiv {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Σ' n} {A : Ty α}
    (h : AbortEquiv false Γ₀ β a b A) : Refinement false Γ₀ Q β a b A :=
  h.monotone fun s => Or.inr s

/-! ## Outcomes of the directed primitives -/

theorem mem_pend {f : Σ'} {x : Val α (instrSrc (τ := Ty α) f)}
    {r : Except (Call α Σ') (Val α (instrTrg (τ := Ty α) f))} {w : Log α Σ'} :
    (r, w) ∈ Tagged.outcomes ((pendingModel (Φ := Σ')).eval f x) ↔
      (r = .error ⟨f, x⟩ ∧ w = 1) ∨ ∃ y, r = .ok y ∧ w = FreeMonoid.of ⟨f, x, y⟩ := by
  change (r, w) ∈ insert _ _ ↔ _
  rw [Set.mem_insert_iff, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨y, hy⟩)
    · exact .inl h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
      exact .inr ⟨y, rfl, rfl⟩
  · rintro (h | ⟨y, rfl, rfl⟩)
    · exact .inl h
    · exact .inr ⟨y, rfl⟩

theorem mem_deval {f : Σ'} {x : Val α (instrSrc (τ := Ty α) f)}
    {o : Except (Call α Σ') (Val α (instrTrg (τ := Ty α) f)) × Log α Σ'} :
    o ∈ Tagged.outcomes ((dirModel (Ψ := Ψ) (S := S) (T := T)).eval f x) ↔
      o ∈ Tagged.outcomes ((pendingModel (Φ := Σ')).eval f x) ∨ o ∈ extra f x := by
  simp only [dirModel, Tagged.outcomes_ofOutcomes, Set.mem_union]

theorem of_mul_ne_one' (e : Event (α := α) (Φ := Σ')) (w : Log α Σ') :
    FreeMonoid.of e * w ≠ 1 := by
  intro h
  have := congrArg FreeMonoid.toList h
  simp at this

theorem of_mul_inj' {e e' : Event (α := α) (Φ := Σ')} {w w' : Log α Σ'}
    (h : FreeMonoid.of e * w = FreeMonoid.of e' * w') : e = e' ∧ w = w' := by
  have := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq] at this
  exact ⟨this.1, by simpa using congrArg FreeMonoid.ofList this.2⟩

/-- Error outcomes of a directed primitive: its own pending call, or for `hi`
the pending `lo` call at the same operand. All have the empty log. -/
theorem deval_error {f : Σ'} {x : Val α (instrSrc (τ := Ty α) f)} {c : Call α Σ'} {w : Log α Σ'}
    (h : (Except.error c, w) ∈ Tagged.outcomes ((dirModel (Ψ := Ψ) (S := S) (T := T)).eval f x)) :
    w = 1 ∧ (c = ⟨f, x⟩ ∨ (f = .hi ∧ c.generator = .lo ∧ HEq c.argument x)) := by
  rcases mem_deval.mp h with h | h
  · rcases mem_pend.mp h with ⟨hc, hw⟩ | ⟨_, hc, _⟩
    · exact ⟨hw, .inl (Except.error.inj hc)⟩
    · cases hc
  · cases f with
    | base _ => exact h.elim
    | lo => exact h.elim
    | hi =>
      rcases mem_pend.mp h with ⟨hc, hw⟩ | ⟨_, hc, _⟩
      · obtain rfl := Except.error.inj hc
        exact ⟨hw, .inr ⟨rfl, rfl, HEq.rfl⟩⟩
      · cases hc

/-- Successful outcomes of a directed primitive log exactly one exchange. -/
theorem deval_ok {f : Σ'} {x : Val α (instrSrc (τ := Ty α) f)} {y : Val α (instrTrg (τ := Ty α) f)}
    {w : Log α Σ'}
    (h : (Except.ok y, w) ∈ Tagged.outcomes ((dirModel (Ψ := Ψ) (S := S) (T := T)).eval f x)) :
    ∃ e, w = FreeMonoid.of e := by
  rcases mem_deval.mp h with h | h
  · rcases mem_pend.mp h with ⟨hc, _⟩ | ⟨_, _, hw⟩
    · cases hc
    · exact ⟨_, hw⟩
  · cases f with
    | base _ => exact h.elim
    | lo => exact h.elim
    | hi =>
      rcases mem_pend.mp h with ⟨hc, _⟩ | ⟨_, _, hw⟩
      · cases hc
      · exact ⟨_, hw⟩

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

theorem request_drun {A : Ty α} {b : Tm Empty Σ' (n + 1)} (f : Σ')
    (a : Symbol Δ (instrSrc (τ := Ty α) f))
    (d : Derivation Σ' Γ₀ (Δ.snoc (instrTrg f)) b A) (ρ : BoundEnv (Val α) Δ) :
    drun (.let₁ (.op (f := f) a.derivation) d) ρ =
      ((dirModel (Ψ := Ψ) (S := S) (T := T)).eval f (a.eval ρ) >>= fun x => drun d (ρ.snoc x)) := by
  change ((drun a.derivation ρ >>= dirModel.eval f) >>= _) = _
  rw [symbol_drun, pure_bind]
  rfl

/-- The empty-log outcomes of a request are its pending tags. -/
theorem request_one {A : Ty α} {b : Tm Empty Σ' (n + 1)} {f : Σ'}
    {a : Symbol Δ (instrSrc (τ := Ty α) f)} {d : Derivation Σ' Γ₀ (Δ.snoc (instrTrg f)) b A}
    {ρ : BoundEnv (Val α) Δ} {r : Except (Call α Σ') (Val α A)}
    (h : (r, 1) ∈ Tagged.outcomes (drun (.let₁ (.op (f := f) a.derivation) d) ρ)) :
    ∃ c, r = .error c ∧ (c = ⟨f, a.eval ρ⟩ ∨ (f = .hi ∧ c.generator = .lo ∧ HEq c.argument (a.eval ρ))) := by
  rw [request_drun, Tagged.mem_bind] at h
  rcases h with ⟨c, rfl, hc⟩ | ⟨y, u, v, hy, _, huv⟩
  · exact ⟨c, rfl, (deval_error hc).2⟩
  · obtain ⟨e, rfl⟩ := deval_ok hy
    exact (of_mul_ne_one' e v huv).elim

theorem request_tag {A : Ty α} {b : Tm Empty Σ' (n + 1)} (f : Σ')
    (a : Symbol Δ (instrSrc (τ := Ty α) f)) (d : Derivation Σ' Γ₀ (Δ.snoc (instrTrg f)) b A)
    (ρ : BoundEnv (Val α) Δ) :
    (Except.error ⟨f, a.eval ρ⟩, (1 : Log α Σ')) ∈
      Tagged.outcomes (drun (.let₁ (.op (f := f) a.derivation) d) ρ) := by
  rw [request_drun, Tagged.mem_bind]
  exact .inl ⟨_, rfl, mem_deval.mpr (.inl (mem_pend.mpr (.inl ⟨rfl, rfl⟩)))⟩

/-- The left head's own labelled exchange, followed by its continuation. -/
theorem request_own {A : Ty α} {b : Tm Empty Σ' (n + 1)} (f : Σ')
    (a : Symbol Δ (instrSrc (τ := Ty α) f)) (d : Derivation Σ' Γ₀ (Δ.snoc (instrTrg f)) b A)
    (ρ : BoundEnv (Val α) Δ) (y : Val α (instrTrg (τ := Ty α) f))
    {r : Except (Call α Σ') (Val α A)} {w : Log α Σ'}
    (h : (r, w) ∈ Tagged.outcomes (drun d (ρ.snoc y))) :
    (r, FreeMonoid.of ⟨f, a.eval ρ, y⟩ * w) ∈
      Tagged.outcomes (drun (.let₁ (.op (f := f) a.derivation) d) ρ) := by
  rw [request_drun, Tagged.mem_bind]
  exact .inr ⟨y, _, w, mem_deval.mpr (.inl (mem_pend.mpr (.inr ⟨y, rfl, rfl⟩))), h, rfl⟩

/-- An outcome starting with an exchange comes from a reply of the head. -/
theorem request_exchange {A : Ty α} {b : Tm Empty Σ' (n + 1)} {g : Σ'}
    {a : Symbol Δ (instrSrc (τ := Ty α) g)} {d : Derivation Σ' Γ₀ (Δ.snoc (instrTrg g)) b A}
    {ρ : BoundEnv (Val α) Δ} {r : Except (Call α Σ') (Val α A)} {e : Event (α := α) (Φ := Σ')}
    {w : Log α Σ'}
    (h : (r, FreeMonoid.of e * w) ∈ Tagged.outcomes (drun (.let₁ (.op (f := g) a.derivation) d) ρ)) :
    ∃ y, (Except.ok y, FreeMonoid.of e) ∈
        Tagged.outcomes ((dirModel (Ψ := Ψ) (S := S) (T := T)).eval g (a.eval ρ)) ∧
      (r, w) ∈ Tagged.outcomes (drun d (ρ.snoc y)) := by
  rw [request_drun, Tagged.mem_bind] at h
  rcases h with ⟨c, rfl, hc⟩ | ⟨y, u, v, hy, hv, huv⟩
  · exact (of_mul_ne_one' e w (deval_error hc).1).elim
  · obtain ⟨e', rfl⟩ := deval_ok hy
    obtain ⟨rfl, rfl⟩ := of_mul_inj' huv
    exact ⟨y, hy, hv⟩

/-- Same head: continuations are included at every reply. -/
theorem cancel_same {A : Ty α} {k l : Tm Empty Σ' (n + 1)} {f : Σ'}
    {a : Symbol Δ (instrSrc (τ := Ty α) f)}
    {dk : Derivation Σ' Γ₀ (Δ.snoc (instrTrg f)) k A} {dl : Derivation Σ' Γ₀ (Δ.snoc (instrTrg f)) l A}
    {ρ : BoundEnv (Val α) Δ}
    (h : Tagged.outcomes (drun (.let₁ (.op (f := f) a.derivation) dk) ρ) ⊆
      Tagged.outcomes (drun (.let₁ (.op (f := f) a.derivation) dl) ρ))
    (y : Val α (instrTrg (τ := Ty α) f)) :
    Tagged.outcomes (drun dk (ρ.snoc y)) ⊆ Tagged.outcomes (drun dl (ρ.snoc y)) := by
  rintro ⟨r, w⟩ hrw
  obtain ⟨y', hy', hw⟩ := request_exchange (h (request_own f a dk ρ y hrw))
  suffices y' = y by subst this; exact hw
  rcases mem_deval.mp hy' with hp | hp
  · rcases mem_pend.mp hp with ⟨hc, _⟩ | ⟨z, hz, hev⟩
    · cases hc
    · obtain rfl := Except.ok.inj hz
      have := FreeMonoid.of_injective hev
      exact (eq_of_heq (Event.mk.inj this).2.2).symm
  · cases f with
    | base _ => exact hp.elim
    | lo => exact hp.elim
    | hi =>
      rcases mem_pend.mp hp with ⟨hc, _⟩ | ⟨z, _, hev⟩
      · cases hc
      · have := (Event.mk.inj (FreeMonoid.of_injective hev)).1
        cases this

/-- Left `lo`, right `hi`: the right head's `lo` alternative continues as the
right head, so continuations are included at every reply. -/
theorem cancel_lohi {A : Ty α} {k l : Tm Empty Σ' (n + 1)} {a : Symbol Δ S}
    {dk : Derivation Σ' Γ₀ (Δ.snoc T) k A} {dl : Derivation Σ' Γ₀ (Δ.snoc T) l A}
    {ρ : BoundEnv (Val α) Δ}
    (h : Tagged.outcomes (drun (.let₁ (.op (f := DirSig.lo) a.derivation) dk) ρ) ⊆
      Tagged.outcomes (drun (.let₁ (.op (f := DirSig.hi) a.derivation) dl) ρ))
    (y : Val α T) :
    Tagged.outcomes (drun dk (ρ.snoc y)) ⊆ Tagged.outcomes (drun dl (ρ.snoc y)) := by
  rintro ⟨r, w⟩ hrw
  obtain ⟨y', hy', hw⟩ := request_exchange (h (request_own DirSig.lo a dk ρ y hrw))
  suffices y' = y by subst this; exact hw
  rcases mem_deval.mp hy' with hp | hp
  · rcases mem_pend.mp hp with ⟨hc, _⟩ | ⟨z, _, hev⟩
    · cases hc
    · have := (Event.mk.inj (FreeMonoid.of_injective hev)).1
      cases this
  · rcases mem_pend.mp hp with ⟨hc, _⟩ | ⟨z, hz, hev⟩
    · cases hc
    · obtain rfl := Except.ok.inj hz
      exact (eq_of_heq (Event.mk.inj (FreeMonoid.of_injective hev)).2.2).symm

/-! ## Ordered readback of heads -/

theorem mem_pure_one {X : Type} {x y : X} {r : Except (Call α Σ') X}
    (h : (r, (1 : Log α Σ')) ∈ Tagged.outcomes (pure y : Obs α Σ' X)) (hx : r = .ok x) : x = y := by
  have e : (r, (1 : Log α Σ')) = (Except.ok y, 1) := h
  subst hx
  exact Except.ok.inj (Prod.mk.inj e).1

/-- **Inclusion of directed runs of heads reflects into refinement over
`lo ⊑ hi`**, in a separated environment. -/
theorem Head.reflect_le {A : Ty α} {t u : Tm Empty Σ' n} (p : Head Δ A t) (q : Head Δ A u)
    (ρ : BoundEnv (Val α) Δ) (sep : Separated ρ) (N : Nat) (bnd : Bounded ρ N)
    (h : Tagged.outcomes (drun p.typing ρ) ⊆ Tagged.outcomes (drun q.typing ρ)) :
    Refinement false Γ₀ Q Δ t u A := by
  induction p generalizing N with
  | ret a =>
    have hm : (Except.ok (a.eval ρ), (1 : Log α Σ')) ∈
        Tagged.outcomes (drun (Head.ret (Φ := Σ') a).typing ρ) := by
      rw [Head.typing, symbol_drun]
      exact rfl
    cases q with
    | ret b =>
      have hb := h hm
      rw [Head.typing, symbol_drun] at hb
      obtain rfl := Symbol.eval_injective_of sep (mem_pure_one hb rfl)
      exact Refinement.refl (symbol_typed a)
    | request g b dl next' q hq =>
      obtain ⟨c, hc, _⟩ := request_one (h hm)
      cases hc
  | request f a dk next p hp ih =>
    cases q with
    | ret b =>
      have hb := h (request_tag f a dk ρ)
      rw [Head.typing, symbol_drun] at hb
      have e : ((Except.error ⟨f, a.eval ρ⟩ : Except (Call α Σ') _), (1 : Log α Σ')) =
        (Except.ok (b.eval ρ), 1) := hb
      cases (Prod.mk.inj e).1
    | request g b dl next' q hq =>
      obtain ⟨c, hc, hcls⟩ := request_one (h (request_tag f a dk ρ))
      obtain rfl := (Except.error.inj hc).symm
      rcases hcls with hsame | ⟨hg, hlo, harg⟩
      · obtain ⟨rfl, hargs⟩ := Call.mk.inj hsame
        obtain rfl := Symbol.eval_injective_of sep (eq_of_heq hargs)
        have cont := refine_shape_ext (dir_renameStable (Ψ := Ψ) (S := S) (T := T)) _
          dk.toHasType dl.toHasType (fun s => by
          obtain ⟨sep', bnd'⟩ := s.freshEnv_separated sep bnd
          obtain ⟨dko⟩ := Derivation.ofHasType (s.open_typed dk.toHasType)
          obtain ⟨dlo⟩ := Derivation.ofHasType (s.open_typed dl.toHasType)
          have conts := cancel_same h ((s.symbol _).eval (s.freshEnv ρ N))
          have runs : Tagged.outcomes (drun (p s).typing (s.freshEnv ρ N)) ⊆
              Tagged.outcomes (drun (q s).typing (s.freshEnv ρ N)) := by
            rw [← drun_of_abortEquiv dko (p s).typing (hp s), drun_open s dk dko ρ N,
              ← drun_of_abortEquiv dlo (q s).typing (hq s), drun_open s dl dlo ρ N]
            exact conts
          exact (refine_of_abortEquiv (hp s)).trans
            ((ih s (q s) _ sep' (N + s.size) bnd' runs).trans
              (refine_of_abortEquiv (AbortEquiv.symm (hq s)))))
        exact Refinement.let₁ (Refinement.refl (.op (symbol_typed a))) cont
      · change f = DirSig.lo at hlo
        subst hg hlo
        obtain rfl := Symbol.eval_injective_of (A := S) sep (eq_of_heq harg)
        have cont := refine_shape_ext (dir_renameStable (Ψ := Ψ) (S := S) (T := T)) _
          dk.toHasType dl.toHasType (fun s => by
          obtain ⟨sep', bnd'⟩ := s.freshEnv_separated sep bnd
          obtain ⟨dko⟩ := Derivation.ofHasType (s.open_typed dk.toHasType)
          obtain ⟨dlo⟩ := Derivation.ofHasType (s.open_typed dl.toHasType)
          have conts := cancel_lohi h ((s.symbol _).eval (s.freshEnv ρ N))
          have runs : Tagged.outcomes (drun (p s).typing (s.freshEnv ρ N)) ⊆
              Tagged.outcomes (drun (q s).typing (s.freshEnv ρ N)) := by
            rw [← drun_of_abortEquiv dko (p s).typing (hp s), drun_open s dk dko ρ N,
              ← drun_of_abortEquiv dlo (q s).typing (hq s), drun_open s dl dlo ρ N]
            exact conts
          exact (refine_of_abortEquiv (hp s)).trans
            ((ih s (q s) _ sep' (N + s.size) bnd' runs).trans
              (refine_of_abortEquiv (AbortEquiv.symm (hq s)))))
        have ha := HasType.op (Φ := Σ') (Γ := Γ₀) (f := DirSig.lo) (symbol_typed a)
        have hb := HasType.op (Φ := Σ') (Γ := Γ₀) (f := DirSig.hi) (symbol_typed a)
        exact (Refinement.let₁ (Refinement.refl ha) cont).trans
          (Refinement.let₁ (.primitive (Or.inl ⟨a.term, rfl, rfl⟩) ha hb) (Refinement.refl dl.toHasType))

/-- **Ordered readback at an atomic context**: inclusion of directed runs at the
canonical environment reflects into refinement over `lo ⊑ hi`. -/
theorem refine_atomic (hΔ : Atomic Δ) {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (h : Tagged.outcomes (drun d (atomEnv hΔ)) ⊆ Tagged.outcomes (drun e (atomEnv hΔ))) :
    Refinement false Γ₀ Q Δ t u A := by
  have nd := normalize_proof d (idAssignment hΔ)
  have ne := normalize_proof e (idAssignment hΔ)
  rw [idAssignment_terms, Tm.bsubst_id] at nd ne
  obtain ⟨_, p, hp⟩ := nd
  obtain ⟨_, q, hq⟩ := ne
  have heads : Tagged.outcomes (drun p.typing (atomEnv hΔ)) ⊆
      Tagged.outcomes (drun q.typing (atomEnv hΔ)) := by
    rw [← drun_of_abortEquiv d p.typing hp, ← drun_of_abortEquiv e q.typing hq]
    exact h
  exact (refine_of_abortEquiv hp).trans
    ((p.reflect_le q (atomEnv hΔ) (atomEnv_separated hΔ) n (atomEnv_bounded hΔ) heads).trans
      (refine_of_abortEquiv (AbortEquiv.symm hq)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
