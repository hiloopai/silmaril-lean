module

public import Silmaril.SSA.WitnessElimination.Reduction.Defs
public import Silmaril.Proofs.SSA.WitnessElimination.Fibers
import Silmaril.SSA.WitnessViews.Thms
import Silmaril.SSA.RecordBasis.Witness.Thms

/-! Reduce the base question of Neel Krishnaswami's *ssa-v2*. The binary
failure is a separate disjunct. See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessElimination.Proofs
open Ref SSA.Std Nom BaseStructure BaseRuleRepair RecordBasis RecordSaturation SepAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y C : sig.Ty} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
  {P : Assn (model N) (A :: Y :: Γ)}

theorem union (m : ¬ ReducedFailure N Γ) {U V : Assn (model N) (A :: Γ)}
    (a : EqAt L t u U) (b : EqAt L t u V) : EqAt L t u (U.or V) := by
  by_contra no
  apply m
  apply RecordBasis.meet_failure_iff.mp
  refine ⟨_, _, L, t, u, _, _, typed a, typed b, ?_, ?_, fun p => no (p.effEqLab rfl rfl)⟩
  · exact ((typed a).left.meet (typed b).left).subLab (.arr (fun _ _ p => p) (Fx.le_none _))
  · exact ((typed a).right.meet (typed b).right).subLab (.arr (fun _ _ p => p) (Fx.le_none _))

theorem uncovered_iff (m : ¬ ReducedFailure N Γ) (d : EqAt L.wk t.wk u.wk P)
    (es : List (Tm sig .pure Γ Y)) :
    EqAt L t u (hidden P) ↔ EqAt L t u (uncovered P es) := by
  refine ⟨fun p => p.subEq (.arr (fun _ _ z => z.1) (Fx.le_refl _)), fun h => ?_⟩
  induction es with
  | nil => exact h.subEq (.arr (fun _ _ z => ⟨z, by simp⟩) (Fx.le_refl _))
  | cons e es ih =>
    apply ih
    have sub : SubD (.arr A (hidden P) .none) (.arr A (uncovered P es) .none) :=
      .arr (fun _ _ z => z.1) (Fx.le_refl _)
    have lift := union m (instance_eq (heapSubst N) e d) h
    apply of_framed (M := .arr A (uncovered P es) .none)
      ((typed d).left.exLab.subLab sub) ((typed d).right.exLab.subLab sub) lift
    intro γ x w z
    by_cases g : w ∈ ((fiber P e).star .top).sat (γ, x)
    · obtain ⟨p, f, a, b, j⟩ := g
      exact ⟨p, f, .inl a, b, j⟩
    · refine ⟨w, emp, .inr ⟨z.1, ?_⟩, trivial, join_emp w⟩
      exact fun v hv => (List.mem_cons.mp hv).elim (fun eq => eq ▸ g) (z.2 v)

private def inside (P : Assn (model N) (A :: Y :: Γ)) : Assn (model N) (A :: Y :: Γ) where
  sat δ := {w | w ∈ P.sat δ ∧ supp (𝔸 := N) δ.1.2 ⊆ supp ((δ.1.1, δ.2), w)}
  smul_mem π δ w h :=
    ⟨P.smul_mem π δ w h.1, fun _ a => mem_supp_smul.mpr (h.2 (mem_supp_smul.mp a))⟩

private theorem split (m : ¬ ReducedFailure N Γ) (bad : ¬ EqAt L t u (hidden P))
    (V : Assn (model N) (A :: Y :: Γ)) :
    ¬ EqAt L t u (hidden V) ∨ ¬ EqAt L t u (hidden (diff P V)) := by
  by_cases a : EqAt L t u (hidden V)
  · right
    intro b
    apply bad
    refine (union m a b).subEq (.arr ?_ (Fx.le_refl _))
    rintro ⟨γ, x⟩ w ⟨y, h⟩
    by_cases q : w ∈ V.sat ((γ, y), x)
    · exact .inl ⟨y, q⟩
    · exact .inr ⟨y, h, q⟩
  · exact .inl a

private theorem uniform_part (m : ¬ ReducedFailure N Γ) (bad : ¬ EqAt L t u (hidden P)) :
    ∃ R, R.Entails P ∧ Uniform R ∧ ¬ EqAt L t u (hidden R) := by
  rcases split m bad (inside P) with a | b
  · exact ⟨inside P, fun _ _ z => z.1, .inl (fun _ _ _ _ z => z.2), a⟩
  · exact ⟨diff P (inside P), fun _ _ z => z.1, .inr (fun _ _ _ _ z p => z.2 ⟨z.1, p⟩), b⟩

-- Preserve the selected witness domain when passing to an ambiguous failure.
private def unclear (P : Assn (model N) (A :: Y :: Γ)) :=
  P.and ((ambiguous (hidden P)).map (fun δ => (δ.1.1, δ.2)) (fun _ _ => rfl))

private theorem unclear_bad (m : ¬ ReducedFailure N Γ) (d : EqAt L.wk t.wk u.wk P)
    (bad : ¬ EqAt L t u (hidden P)) : ¬ EqAt L t u (hidden (unclear P)) := by
  apply (split m bad (unclear P)).resolve_right
  intro h
  let V := diff P (unclear P)
  have e : EqAt L.wk t.wk u.wk V := d.subEq (.arr (fun _ _ z => z.1) (Fx.le_refl _))
  apply h
  apply (BaseRecordEquality.ex_recoverable (heapSubst N) (ε := Fx.one) trivial ?_ (typed e)).equation
  rintro γ _ _ _ _ _ _ _ j k ⟨y, p, no⟩ ⟨z, q, _⟩
  by_contra ne
  exact no ⟨p, ⟨y, p⟩, _, Ne.symm ne, _, ⟨z, q⟩, _, _, _, j, k⟩

private theorem ambiguous_kept :
    let U := WitnessViews.retain (unclear P)
    (hidden U).Entails (ambiguous (hidden U)) := by
  dsimp only
  rintro ⟨γ, x⟩ p ⟨y, ⟨hy, hq⟩, s⟩
  obtain ⟨_, v, ne, q, ⟨z, hz⟩, w, f, g, j, k⟩ := hq
  have a : p ∈ (unclear P).sat ((γ, y), x) := ⟨hy, ⟨y, hy⟩, v, ne, q, ⟨z, hz⟩, w, f, g, j, k⟩
  have b : q ∈ (unclear P).sat ((γ, z), v) := ⟨hz, ⟨z, hz⟩, x, ne.symm, p, ⟨y, hy⟩, w, g, f, k, j⟩
  refine ⟨⟨y, a, s⟩, v, ne, q, ⟨z, b, ?_⟩, w, f, g, j, k⟩
  obtain ⟨ps, r, hr, path⟩ := s
  exact ⟨⟨v, z, b⟩, r, hr, path.tail ⟨ps, ⟨v, z, b⟩, w, f, g, j, k⟩⟩

theorem persist {t u : RTm (model N) Γ (.arr C) (.lab (.arr A))}
    {accept : (model N).ty Y → Prop} (m : ¬ ReducedFailure N Γ)
    (shape : ∀ γ x w y, w ∈ P.sat ((γ, y), x) → accept y) (inv : (visible P).Entails .bot)
    (d : EqAt (LTyR.arr C .top .one).wk t.wk u.wk P)
    (bad : ¬ EqAt (.arr C .top .one) t u (hidden P)) :
    PersistentFailure N Γ Y accept := by
  obtain ⟨R, sub, fixed, nr⟩ := uniform_part m bad
  have dr := d.subEq (.arr sub (Fx.le_refl _))
  obtain ⟨B, sm, hb, orbit, db, eq⟩ := hiding_basis dr
  have min : Antichain (hidden B) := hb.symm ▸ basis_antichain _
  let U := WitnessViews.retain (unclear B)
  have uc : EqAt (LTyR.arr C .top .one).wk t.wk u.wk (unclear B) :=
    db.subEq (.arr (fun _ _ z => z.1) (Fx.le_refl _))
  have e : EqAt (LTyR.arr C .top .one).wk t.wk u.wk U :=
    uc.subEq (.arr (fun _ _ z => z.1) (Fx.le_refl _))
  have toR : U.Entails R := fun δ _ z => sm δ z.1.1
  refine ⟨C, A, t, u, U, fun γ x w y p => shape γ x w y (sub _ (toR _ p)), ?_, ?_, ?_, ?_,
    ambiguous_kept, WitnessViews.retain_twice _, e, ?_⟩
  · exact fixed.imp (fun h γ x w y p => h γ x w y (toR _ p)) (fun h γ x w y p => h γ x w y (toR _ p))
  · rintro δ p f w ⟨y, hy⟩ ⟨z, hz⟩ j
    exact min δ p f w ⟨y, hy.1.1⟩ ⟨z, hz.1.1⟩ j
  · exact fun γ x w y z p q => orbit γ x w y z p.1.1 q.1.1
  · exact fun δ _ p => inv δ ⟨sub δ (toR δ p.1), p.2⟩
  · intro es h
    apply unclear_bad m db (mt eq.mpr nr)
    exact (WitnessViews.retain_iff uc).mpr ((uncovered_iff m e es).mpr h)

end SSA.WitnessElimination.Proofs
