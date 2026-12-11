module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.NatMatch.Defs
public import Silmaril.Logic.Lem.Recursion.Targets.Native.Ground
import Silmaril.Proofs.Logic.Lem.Recursion.Targets.Native.NatMatch.Dispatch

/-! # Independent native implementations of checked nat matches -/

public section
namespace Silmaril.Logic.Lem.Recursion.NatMatch
open Core Pattern
variable {I : TypeModel} {F : Fragment} {k : Kind}
  (e : Arms F k) {g : Hom Data.fragment F} {M : Model F}
  (std : M.reduct g = Data.model) (δ : TyEnv 1)

include std

/-- These two laws compare the original arms for every recursive oracle. -/
theorem Arms.operator_small (f : Val δ k.type) (i : Fin k.offset) :
    k.pin i ((e.operator g).value (M.sum Primitives.model) δ f) = e.small M δ f i :=
  Proofs.operator_small e std δ f i

theorem Arms.operator_large (f : Val δ k.type) (j : Nat) :
    k.pin (j + k.offset) ((e.operator g).value (M.sum Primitives.model) δ f) = e.large M δ f j :=
  Proofs.operator_large e std δ f j

/-- Reassembling the rows needs no termination or template hypothesis. -/
theorem Arms.fixed_iff (f : Val δ k.type) :
    f = (e.operator g).value (M.sum Primitives.model) δ f ↔ e.Solves M δ f :=
  Proofs.fixed_iff e std δ f

theorem Arms.determines (q : Program F k) (ok : q.Validates M e) :
    Native.Determines (e.operator g) (M.sum Primitives.model) δ (q.value M δ) :=
  fun f => (e.fixed_iff std δ f).trans (q.solves_iff ok δ f)

omit std

/-- The value in the criterion is the qualified export in the final
runtime. The operator only uses preceding imports and pattern operations. -/
theorem Origin.determines {w v : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
    (o : Origin w s b) (q : Program w.frag o.kind) (ok : @Program.Validates w.types _ w.runtime _ q o.arms)
    (on : w.rules.isSome) (tail : Elaboration.Extension (w.install (o.primitives q)) v) (δ : TyEnv 1) :
    v.lookup (s.key (Source.name b)) = some ⟨⟨1, o.kind.type⟩, tail.hom _ (.inr .fresh)⟩ ∧
      letI := w.types
      Native.Determines (o.arms.operator w.data) (w.runtime.sum Primitives.model) δ
        ((v.runtimeAt tail.types_eq).reduct tail.hom _ (.inr .fresh) δ) := by
  refine ⟨tail.lookup (o.lookup q), ?_⟩
  rw [tail.runtime_reduct]
  exact o.arms.determines (w.dataLaw on) δ q ok

end Silmaril.Logic.Lem.Recursion.NatMatch
