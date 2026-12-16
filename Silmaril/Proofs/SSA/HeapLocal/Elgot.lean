module

public import Silmaril.SSA.HeapLocal.Elgot.Defs

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X Y : Obj A} (D : Obj A)

private theorem ctx_hits {f : K X Y} (p : tensor D X) (r : Res A (tensor D Y)) :
    Hits (ctx D f) p r ↔ ∃ v, Hits f p.snd v ∧ Out.bind (.inl v) (attach p.fst) = .inl r := by
  change Out.bind (f p.snd).run (attach p.fst) = .inl r ↔ _
  constructor
  · intro h
    rcases e : (f p.snd).run with v | ⟨⟩
    · exact ⟨v, e, e ▸ h⟩
    · rw [e] at h; cases h
  · rintro ⟨v, e, h⟩
    exact (congrArg (Out.bind · (attach p.fst)) e).trans h

theorem union_ctx {f : ℕ → K X Y} {g : K X Y} (h : UnionGraph f g) :
    UnionGraph (fun n => ctx D (f n)) (ctx D g) := by
  intro p r
  constructor
  · intro hr
    obtain ⟨v, e, hv⟩ := (ctx_hits D p r).mp hr
    obtain ⟨n, hn⟩ := (h _ _).mp e
    exact ⟨n, (ctx_hits D p r).mpr ⟨v, hn, hv⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨v, e, hv⟩ := (ctx_hits D p r).mp hn
    exact (ctx_hits D p r).mpr ⟨v, h.upper n _ _ e, hv⟩

/-- The Elgot strength law, with the separating tensor as context. -/
theorem iter_strength (f : K X (plus Y X)) : ctx D (iter f) = iter (loopCtx D f) := by
  have h : ∀ n, ctx D (approx f n) = approx (loopCtx D f) n := by
    intro n
    induction n with
    | zero => exact ctx_zero D X Y
    | succ n ih =>
      change ctx D (step f _) = step _ _
      rw [step, ctx_kc, ctx_copair, ctx_unit, ih, step, loopCtx, kc_assoc, ret_kc]
  have he := union_ctx D (iter_union f)
  rw [funext h] at he
  exact he.unique (iter_union _)

end Silmaril.SSA.HeapLocal.Proofs
