module

public import Silmaril.Proofs.SSA.RecordBasis.Orbits
import Silmaril.Proofs.SSA.RecordBasis.Meet

public noncomputable section

namespace SSA.RecordBasis.Proofs

open Ref Nom SSA.Std SepAlg BaseRuleRepair RecordSaturation HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
    {A Y : sig.Ty} {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
    {P R : Assn (model N) (A :: Y :: Γ)}

theorem hiding_basis (d : EqAt L.wk t.wk u.wk P) :
    ∃ R, R.Entails P ∧ hidden R = basis (hidden P) ∧ OneOrbit R ∧ EqAt L.wk t.wk u.wk R ∧
      (EqAt L t u (hidden P) ↔ EqAt L t u (hidden R)) := by
  obtain ⟨R, a, b, c⟩ := witness_basis P
  refine ⟨R, a, b, c, restrict d a, ?_⟩
  rw [b]
  refine ⟨fun h => restrict h (fun _ _ z => z.1), fun h => ?_⟩
  exact of_framed (.exLab (typed d).left) (.exLab (typed d).right) h
    (fun γ x => basis_covers (hidden P) (γ, x))

theorem ex_failure_iff : ExFailure N Γ Y ↔ OrbitFailure N Γ Y := by
  constructor
  · intro h
    obtain ⟨C, T, v, z, B, _, d, f⟩ := RecordSaturation.ex_failure_iff.mp h
    obtain ⟨R, _, he, ho, dr, hr⟩ := hiding_basis d
    exact ⟨C, T, v, z, R, he.symm ▸ basis_antichain _, ho, dr, fun e => f (hr.mpr e)⟩
  · rintro ⟨_, _, _, _, _, _, _, d, f⟩
    have p := typed d
    exact ⟨_, _, _, _, _, _, p, .exLab p.left, .exLab p.right, f⟩

-- Under the binary test we may discard individual heaps, without
-- closing the discarded sets along common-frame paths.
private theorem join_eq (meet : ¬ ReducedFailure N Γ) {V T : Assn (model N) (A :: Γ)}
    (a : EqAt L t u V) (b : EqAt L t u T) : EqAt L t u (V.or T) := by
  by_contra h
  apply meet
  apply RecordBasis.meet_failure_iff.mp
  refine ⟨_, _, L, t, u, _, _, typed a, typed b, ?_, ?_, fun d => h (d.effEqLab rfl rfl)⟩
  · exact ((typed a).left.meet (typed b).left).subLab (.arr (fun _ _ z => z) (Fx.le_none _))
  · exact ((typed a).right.meet (typed b).right).subLab (.arr (fun _ _ z => z) (Fx.le_none _))

private def withInput (P : Assn (model N) (A :: Y :: Γ)) (T : Assn (model N) (A :: Γ)) :=
  P.and (T.map (fun δ => (δ.1.1, δ.2)) (fun _ _ => rfl))

private theorem smaller_hidden (h : R.Entails P) : (hidden R).Entails (hidden P) := by
  rintro ⟨γ, x⟩ w ⟨y, hy⟩
  exact ⟨y, h ((γ, y), x) hy⟩

private theorem shrink (meet : ¬ ReducedFailure N Γ) (d : EqAt L.wk t.wk u.wk P)
    (f : ¬ EqAt L t u (hidden P)) :
    ∃ R, R.Entails P ∧ (visible R).Entails .bot ∧ (hidden R).Entails (ambiguous (hidden R)) ∧
      ¬ EqAt L t u (hidden R) := by
  let U := diff P (visible P)
  let T := ambiguous (hidden U)
  let R := withInput U T
  let V := diff U R
  have vis : EqAt L t u (hidden (visible P)) := by
    apply (ex_of_visible (typed (restrict (Q := visible P) d (fun _ _ a => a.1))) ?_).equation
    rintro ⟨γ, x⟩ w ⟨y, a, b⟩
    exact ⟨w, emp, ⟨y, ⟨a, b⟩, b⟩, trivial, join_emp w⟩
  have recov : EqAt L t u (hidden V) := by
    have dv := typed (restrict (Q := V) d (fun _ _ a => a.1.1))
    apply (BaseRecordEquality.ex_recoverable (BaseStructure.heapSubst N) (ε := Fx.one) trivial ?_ dv).equation
    rintro γ _ _ _ _ _ _ _ j k ⟨y, hy, hn⟩ ⟨z, hz, _⟩
    by_contra e
    exact hn ⟨hy, ⟨y, hy⟩, _, Ne.symm e, _, ⟨z, hz⟩, _, _, _, j, k⟩
  refine ⟨R, fun _ _ a => a.1.1, fun _ _ a => a.1.1.2 ⟨a.1.1.1, a.2⟩, ?_, ?_⟩
  · rintro ⟨γ, x⟩ w ⟨y, hy⟩
    obtain ⟨_, x', ne, w', ⟨y', hy'⟩, v, a, b, j, k⟩ := hy.2
    have tgt : w' ∈ T.sat (γ, x') :=
      ⟨⟨y', hy'⟩, x, ne.symm, w, ⟨y, hy.1⟩, v, b, a, k, j⟩
    exact ⟨⟨y, hy⟩, x', ne, w', ⟨y', hy', tgt⟩, v, a, b, j, k⟩
  · intro good
    apply f
    apply restrict (join_eq meet vis (join_eq meet recov good))
    rintro ⟨γ, x⟩ w ⟨y, hy⟩
    by_cases hv : w ∈ (visible P).sat ((γ, y), x)
    · exact .inl ⟨y, hv⟩
    by_cases hr : w ∈ R.sat ((γ, y), x)
    · exact .inr (.inr ⟨y, hr⟩)
    · exact .inr (.inl ⟨y, ⟨hy, hv⟩, hr⟩)

theorem ambiguous_iff (meet : ¬ ReducedFailure N Γ) : ExFailure N Γ Y ↔ AmbiguousFailure N Γ Y := by
  rw [ex_failure_iff]
  constructor
  · rintro ⟨C, B, s, v, W, ha, ho, d, f⟩
    obtain ⟨R, h, a, b, c⟩ := shrink meet d f
    have sR := smaller_hidden h
    refine ⟨C, B, s, v, R, ?_, ?_, a, b, restrict d h, c⟩
    · exact fun δ p f w hp hw => ha δ p f w (sR δ hp) (sR δ hw)
    · exact fun γ x w y z hy hz => ho γ x w y z (h _ hy) (h _ hz)
  · rintro ⟨C, B, s, v, R, a, b, _, _, d, f⟩
    exact ⟨C, B, s, v, R, a, b, d, f⟩

theorem all_failure_iff :
    (∃ Γ Y, ExFailure N Γ Y) ↔
      (∃ Γ, ReducedFailure N Γ) ∨ (∃ Γ b, AmbiguousFailure N Γ (.base b)) := by
  constructor
  · intro h
    obtain ⟨Γ, b, f⟩ := RecordSaturation.base_failure_iff.mp h
    by_cases m : ReducedFailure N Γ
    · exact .inl ⟨Γ, m⟩
    · exact .inr ⟨Γ, b, (ambiguous_iff m).mp (RecordSaturation.ex_failure_iff.mpr f)⟩
  · rintro (⟨Γ, m⟩ | ⟨Γ, b, C, B, s, v, R, a, o, _, _, d, f⟩)
    · exact ⟨Γ, _, bit_failure_iff.mpr m⟩
    · exact ⟨Γ, _, ex_failure_iff.mpr ⟨C, B, s, v, R, a, o, d, f⟩⟩

end SSA.RecordBasis.Proofs
