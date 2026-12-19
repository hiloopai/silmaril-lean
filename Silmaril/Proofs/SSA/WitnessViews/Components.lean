module

public import Silmaril.Proofs.SSA.WitnessViews.Residual
import Silmaril.SSA.RecordBasis.Witness.Thms

/-! # Preserve the orbit and argument ambiguity tests

Independent extension of **Neel Krishnaswami**’s *ssa-v2* base label equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-views.md`.
-/

@[expose] public noncomputable section

namespace SSA.WitnessViews.Proofs

open Ref Nom SSA.Std SepAlg HeapTypicality RecordSaturation RecordBasis RecordObstruction Relation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}
  {l : sig.LTy} {L : LTyR (model N) Γ l} {P : Assn (model N) (A :: Y :: Γ)}
  {t u : RTm (model N) Γ l (.lab (.arr A))}
  {γ : (model N).env Γ} {w p q : Heap N}

private theorem seed (h : p ∈ (clash P).ex.sat γ) : p ∈ (components P).sat γ := by
  refine ⟨?_, p, h, .refl⟩
  obtain ⟨x, ⟨y, g, _⟩ | ⟨y, g, _⟩⟩ := h <;> exact ⟨x, y, g⟩

private theorem along (h : p ∈ (components P).sat γ) (hq : q ∈ (hidden P).ex.sat γ)
    (c : Compatible p q) : q ∈ (components P).sat γ :=
  let ⟨a, v, b, s⟩ := h
  ⟨hq, v, b, s.tail ⟨a, hq, c⟩⟩

private theorem covers : (remainder P).Entails (hidden (retain P)) := by
  rintro ⟨γ, x⟩ w ⟨⟨y, h⟩, p, v, path⟩
  have a : p ∈ (components P).sat γ := seed ⟨x, v⟩
  have b : w ∈ (components P).sat γ := by
    clear h
    induction path with
    | refl => exact a
    | tail _ e ih => exact along ih ⟨x, e.2.1⟩ e.2.2
  exact ⟨y, h, b⟩

theorem retain_iff (d : EqAt L.wk t.wk u.wk P) :
    EqAt L t u (hidden P) ↔ EqAt L t u (hidden (retain P)) := by
  refine ⟨fun e => e.subEq (.arr (fun _ _ ⟨y, p, _⟩ => ⟨y, p⟩) (Fx.le_refl _)),
    fun e => (remainder_iff d).mpr (e.subEq (.arr covers (Fx.le_refl _)))⟩

private theorem clash_kept (h : p ∈ (clash P).ex.sat γ) :
    p ∈ (clash (retain P)).ex.sat γ := by
  have s := seed h
  obtain ⟨x, ⟨y, a, z, n, q, b, c⟩ | ⟨y, a, z, n, q, b, c⟩⟩ := h
  · exact ⟨x, .inl ⟨y, ⟨a, s⟩, z, n, q, ⟨b, along s ⟨z, y, b⟩ c⟩, c⟩⟩
  · exact ⟨x, .inr ⟨y, ⟨a, s⟩, z, n, q, ⟨b, along s ⟨x, z, b⟩ c⟩, c⟩⟩

theorem components_kept : (components P).Entails (components (retain P)) := by
  rintro γ w ⟨_, p, h, path⟩
  have a : p ∈ (components (retain P)).sat γ := seed (clash_kept h)
  induction path with
  | refl => exact a
  | tail _ e ih =>
    obtain ⟨_, _, _, s⟩ := (ih e.1).1
    obtain ⟨x, y, g⟩ := e.2.1
    exact along (ih e.1) ⟨x, y, g, along s e.2.1 e.2.2⟩ e.2.2

theorem retain_twice (P : Assn (model N) (A :: Y :: Γ)) : retain (retain P) = retain P := by
  apply Assn.ext
  intro δ
  ext w
  exact ⟨fun h => h.1, fun h => ⟨h, components_kept (P := P) _ h.2⟩⟩

private theorem ambiguity_kept (h : (hidden P).Entails (ambiguous (hidden P))) :
    (hidden (retain P)).Entails (ambiguous (hidden (retain P))) := by
  rintro ⟨γ, x⟩ p ⟨y, a, s⟩
  obtain ⟨_, z, n, q, ⟨v, b⟩, c⟩ := h (γ, x) ⟨y, a⟩
  exact ⟨⟨y, a, s⟩, z, n, q, ⟨v, b, along s ⟨z, v, b⟩ c⟩, c⟩

theorem ambiguous_failure_iff : AmbiguousFailure N Γ Y ↔ ClashFailure N Γ Y := by
  constructor
  · rintro ⟨C, A, t, u, P, min, orbit, inv, amb, d, bad⟩
    refine ⟨C, A, t, u, retain P, ?_, ?_, ?_, ambiguity_kept amb, retain_twice P,
      d.subEq (.arr (fun _ _ p => p.1) (Fx.le_refl _)), fun e => bad ((retain_iff d).mpr e)⟩
    · rintro δ p f w ⟨y, a, _⟩ ⟨z, b, _⟩ j
      exact min δ p f w ⟨y, a⟩ ⟨z, b⟩ j
    · exact fun γ x w y z a b => orbit γ x w y z a.1 b.1
    · exact fun δ _ p => inv δ ⟨p.1.1, p.2⟩
  · rintro ⟨C, A, t, u, P, min, orbit, inv, amb, _, d, bad⟩
    exact ⟨C, A, t, u, P, min, orbit, inv, amb, d, bad⟩

/-- Unconditional. The separate binary test is unchanged. -/
theorem failure_iff :
    (∃ Γ Y, ExFailure N Γ Y) ↔
      (∃ Γ, ReducedFailure N Γ) ∨ (∃ Γ b, ClashFailure N Γ (.base b)) := by
  refine RecordBasis.all_failure_iff.trans ?_
  exact or_congr Iff.rfl (exists_congr fun _ => exists_congr fun _ => ambiguous_failure_iff)

end SSA.WitnessViews.Proofs
