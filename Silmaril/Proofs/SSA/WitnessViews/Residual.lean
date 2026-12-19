module

public import Silmaril.Proofs.SSA.WitnessViews.Hiding

/-! # Remove components with reversible observations

Independent extension of **Neel Krishnaswami**’s *ssa-v2* base label equations.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/witness-views.md`.
-/

@[expose] public noncomputable section

namespace SSA.WitnessViews.Proofs

open Ref Nom SSA.Std SepAlg HeapTypicality RecordSaturation RecordBasis BaseRecordEquality
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Z Y : sig.Ty}
  {l : sig.LTy} {L : LTyR (model N) Γ l} {P : Assn (model N) (A :: Y :: Γ)}
  {t u : RTm (model N) Γ l (.lab (.arr A))}

private theorem incl : (clash P).Entails (remainder P) := by
  intro δ w h
  refine ⟨?_, w, h, .refl⟩
  rcases h with ⟨y, hp, _⟩ | ⟨y, hp, _⟩ <;> exact ⟨y, hp⟩

private theorem stable {δ : (model N).env (A :: Γ)} {p q : Heap N}
    (hp : p ∈ (remainder P).sat δ) (hq : q ∈ (hidden P).sat δ) (c : Compatible p q) :
    q ∈ (remainder P).sat δ :=
  let ⟨a, v, h, path⟩ := hp
  ⟨hq, v, h, path.tail ⟨a, hq, c⟩⟩

theorem self_exposes {R : Assn (model N) (A :: Y :: Γ)} (h : R.Entails P) : Exposes R P :=
  fun γ y _ _ p => ⟨y, h _ p, by rw [supp_prod]; exact Finset.subset_union_right⟩

theorem discarded_reads (Q : Assn (model N) (A :: Z :: Γ)) :
    let R := diff Q (skip (remainder Q) Z)
    Reads R ∧ Reads (WitnessPackets.swap R) := by
  let R := diff Q (skip (remainder Q) Z)
  have f : Reads R := by
    rintro ⟨γ, y⟩ w a p b q x z j k hp hq
    by_contra ne
    apply hp.2
    exact incl (P := Q) (γ, x) (.inl ⟨y, hp.1, z, Ne.symm ne, q, hq.1, w, a, b, j, k⟩)
  have g : Reads (WitnessPackets.swap R) := by
    rintro ⟨γ, x⟩ w a p b q y z j k hp hq
    by_contra ne
    apply hp.2
    exact incl (P := Q) (γ, x) (.inr ⟨y, hp.1, z, Ne.symm ne, q, hq.1, w, a, b, j, k⟩)
  exact ⟨f, g⟩

/-- On all discarded components use the key in the given graph. -/
private theorem other {Q : Assn (model N) (A :: Z :: Γ)}
    (d : EqAt L.wk t.wk u.wk P) (exposed : Exposes Q P) :
    EqAt L t u (diff (hidden Q) (remainder Q)) := by
  obtain ⟨f, g⟩ := discarded_reads Q
  have e := on_view d f g (fun γ z x w h => exposed γ z x w h.1)
  refine e.subEq (.arr ?_ (Fx.le_refl _))
  rintro δ w ⟨⟨y, p⟩, b⟩
  exact ⟨y, p, b⟩

private theorem on_remainder {Q : Assn (model N) (A :: Z :: Γ)}
    (d : EqAt L.wk t.wk u.wk P) (h : Exposes Q P) :
    EqAt L t u (hidden Q) ↔ EqAt L t u (remainder Q) := by
  let H := hidden Q
  let B := remainder Q
  refine ⟨fun e => e.subEq (.arr (fun _ _ p => p.1) (Fx.le_refl _)), fun e => ?_⟩
  have cover : ObservableCover B (diff H B) :=
    ⟨B, diff H B, fun _ _ z => z, fun _ _ z => z, fun _ _ z => z,
      fun _ _ _ w a b hp hq j k => hq.2 (stable hp hq.1 ⟨_, _, _, j, k⟩)⟩
  have eq := (meet_covered (M := arr B) (N := arr (diff H B)) cover
    (typed e) (typed (other d h))).equation
  refine eq.subEq (.arr ?_ (Fx.le_none _))
  intro δ w p
  by_cases b : w ∈ B.sat δ
  · exact .inl b
  · exact .inr ⟨p, b⟩

/-- No functionality assumptions on either graph. The key sort may differ
from the witness sort, and may carry argument data. -/
theorem key_iff {Q : Assn (model N) (A :: Z :: Γ)}
    (d : EqAt L.wk t.wk u.wk P) (h : Exposes Q P)
    (c : (hidden P).Entails ((hidden Q).star .top)) :
    EqAt L t u (hidden P) ↔ EqAt L t u (remainder Q) := by
  rw [← on_remainder d h]
  have p := typed d
  refine ⟨fun e => e.subEq (.arr ?_ (Fx.le_refl _)), fun e =>
    of_framed (Der.exLab p.left) (Der.exLab p.right) e (fun γ x => c (γ, x))⟩
  rintro ⟨γ, x⟩ w ⟨z, b⟩
  obtain ⟨y, a, _⟩ := h γ z x w b
  exact ⟨y, a⟩

/-- No additional hypotheses for the default key. -/
theorem remainder_iff (d : EqAt L.wk t.wk u.wk P) :
    EqAt L t u (hidden P) ↔ EqAt L t u (remainder P) :=
  on_remainder d (self_exposes (fun _ _ a => a))

/-- Every counterexample must exhibit a clash. This condition alone is insufficient. -/
theorem clash_of_failure (d : EqAt L.wk t.wk u.wk P) (bad : ¬ EqAt L t u (hidden P)) :
    ∃ δ, ((clash P).sat δ).Nonempty := by
  by_contra none
  apply bad
  refine (other d (self_exposes (R := P) (fun _ _ a => a))).subEq (.arr ?_ (Fx.le_refl _))
  intro δ w p
  exact ⟨p, fun ⟨_, v, h, _⟩ => none ⟨δ, v, h⟩⟩

/-- Exact for the chosen graph. This characterizes an empty remainder. -/
theorem remainder_empty_iff (Q : Assn (model N) (A :: Z :: Γ)) :
    (remainder Q).Entails .bot ↔ Reads Q ∧ Reads (WitnessPackets.swap Q) := by
  constructor
  · intro e
    have eq : diff Q (skip (remainder Q) Z) = Q := by
      apply Assn.ext
      rintro ⟨⟨γ, z⟩, x⟩
      ext w
      exact ⟨fun h => h.1, fun p => ⟨p, fun h => e (γ, x) h⟩⟩
    have h := discarded_reads Q
    rw [eq] at h
    exact h
  · rintro ⟨f, g⟩ ⟨γ, x⟩ _ ⟨_, p, b, _⟩
    rcases b with ⟨z, v, a, ne, q, h, _, _, _, j, k⟩ | ⟨z, v, a, ne, q, h, _, _, _, j, k⟩
    · exact ne (f (γ, z) k j h v)
    · exact ne (g (γ, x) k j h v)

end SSA.WitnessViews.Proofs
