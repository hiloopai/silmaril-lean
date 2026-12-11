module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.Ground
public import Silmaril.Logic.Lem.Recursion.Targets.Native.Unfolding
public import Silmaril.Logic.Lem.Recursion.Ranked.Targets

/-! # Testing a native implementation against a linked recursive export -/

public section
namespace Silmaril.Logic.Lem.Recursion
open Core
variable {w v : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}

/-- The operator uses only the preceding runtime. The expected
value is the actual qualified symbol after any checked continuation. -/
theorem Signed.Origin.determines (o : Signed.Origin w s b) (q : Signed.Checked w o.body)
    (tail : Elaboration.Extension (w.install (o.primitives q)) v) (δ : TyEnv 0) :
    v.lookup (s.key (Source.name b)) = some ⟨⟨0, o.ty⟩, tail.hom _ (.inr .fresh)⟩ ∧
    letI := w.types
    Native.Determines (.lam o.body) w.runtime δ
      ((v.runtimeAt tail.types_eq).reduct tail.hom _ (.inr .fresh) δ) := by
  refine ⟨tail.lookup (o.lookup q), ?_⟩
  rw [tail.runtime_reduct]
  exact q.program.determines q.validates δ

/-- No numerical hypotheses beyond the checked rank and the
preceding world's standard data operations. -/
theorem Ranked.Origin.determines (o : Ranked.Origin w s b) (r : o.Ranks) (on : w.rules.isSome)
    (tail : Elaboration.Extension (o.world r) v) (δ : TyEnv 0) :
    v.lookup (s.key (Source.name b)) = some (o.entry.map tail.hom) ∧
    letI := w.types
    Native.Determines (o.arms.operator w.data) w.runtime δ
      ((v.runtimeAt tail.types_eq).reduct tail.hom _ (.inr (.fn 0)) δ) := by
  refine ⟨tail.lookup (o.lookup r), ?_⟩
  rw [tail.runtime_reduct]
  exact o.arms.determines (w.dataLaw on) δ (o.arms.total _ r δ) (o.arms.equations _ r δ)

end Silmaril.Logic.Lem.Recursion
