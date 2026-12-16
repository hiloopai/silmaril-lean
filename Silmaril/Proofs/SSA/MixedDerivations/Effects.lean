module

public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EffAlg.Thms
import Silmaril.SSA.Krishnaswami9BA.Std.Eff.Thms

public section
namespace Silmaril.Proofs.SSA.MixedDerivations
open _root_.SSA SSA.Nom SSA.Guarded.Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {I : Interpretation 𝔸 S W} (T : ThrModel I)

/-- Use Krishnaswami’s three predicates, assigning only nonblocking to
machine instructions. This builds a syntax algebra, not an effect
soundness claim. -/
theorem effects_exist : Nonempty (CEffAlg T) := by
  refine' ⟨{ E := fun _ => Fx, one := Fx.one, seq := Fx.both, join := Fx.both, star := id,
             par := Fx.both, act := fun _ _ => Fx.nbOnly, observe := Fx.one,
             fork := Fx.nbOnly, joinT := fun _ => Fx.none, detach := fun _ => Fx.nbOnly,
             newlock := Fx.nbOnly, acquire := fun _ => Fx.none, acquire1 := fun _ => Fx.none,
             release := fun _ => Fx.nbOnly, destroy := fun _ => Fx.nbOnly,
             actAny := fun _ => Fx.nbOnly, joinAny := Fx.none, detachAny := Fx.nbOnly,
             acquireAny := Fx.none, acquire1Any := Fx.none, releaseAny := Fx.nbOnly, destroyAny := Fx.nbOnly,
             wk := id, subst := fun _ => id, pred := fun π e => e.has π, le := fun _ => Fx.le,
             wk_bound := fun _ ε => ⟨ε, Fx.le_refl _, fun _ => Iff.rfl⟩,
             pred_le := fun _ _ _ _ h h' => h.has h',
             seq_mono := fun h h' => Fx.both_mono h h',
             par_mono := fun h h' => Fx.both_mono h h',
             join_le := fun h h' => Fx.le_both h h',
             le_trans := fun h h' => h.trans h',
             .. }⟩
  all_goals intros
  all_goals first
    | rfl
    | assumption
    | exact True.intro
    | exact Fx.le_refl _
    | exact Fx.has_both.mp ‹_›
    | exact Fx.has_both.mpr ⟨‹_›, ‹_›⟩
    | exact Fx.not_has_none _
    | exact Fx.has_one _
    | exact Fx.both_assoc_le _ _ _
    | exact Fx.both_assoc_le' _ _ _
    | exact Fx.both_comm_le _ _
    | exact Fx.both_distrib_right _ _ _
    | exact Fx.both_distrib_left _ _ _
    | exact Fx.both_le_left _ _
    | exact Fx.both_le_right _ _
    | exact Fx.one_le _
    | exact Fx.le_both (Fx.one_le _) (Fx.le_refl _)
    | exact Fx.le_both (Fx.le_refl _) (Fx.one_le _)
    | exact Fx.le_both (Fx.one_le _) (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))

end Silmaril.Proofs.SSA.MixedDerivations
