module

public import Silmaril.Logic.Lem.Recursion.Ranked.Targets
public import Silmaril.Logic.Lem.Development.Recursive.Total
import Silmaril.Proofs.Logic.Lem.Recursion.Ranked.Coverage

/-! # Totality and coverage for reinterpreted tail calls -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked
open Core
namespace Arms
variable {n : Nat} {F : Fragment} {a c b : Ty n} {I : TypeModel}
  (e : Arms F a c b) (M : Model F) (δ : TyEnv n)

/-- Take the least successful call depth as rank. No computable
uniform bound or recognition by the syntax checker is required. -/
theorem total_iff_rank : e.group.Total M δ ↔ Nonempty (e.Rank M δ) :=
  ⟨Proofs.rank_of_total e M δ, fun ⟨r⟩ => e.group.total_of_decreases M δ r.order.wf r.checked⟩

variable {e M δ} {J : TypeModel} {N : @Model J F} {ε : TyEnv n}

/-- Rank transfer only inspects keys where the candidate calls.
It may stop earlier and change the accumulator and result freely. -/
def Rank.pullback (r : e.Rank M δ) (key : @Val _ J ε a → @Val _ I δ a)
    (calls : ∀ x, e.stops N ε x = false →
      e.stops M δ (key x) = false ∧ key (e.key N ε x) = e.key M δ (key x)) :
    e.Rank N ε :=
  ⟨r.size ∘ key, fun x h => by
    obtain ⟨go, step⟩ := calls x h
    simpa only [Function.comp_apply, step] using r.decreases _ go⟩

variable (e)

/-- A relation on accumulator values need not be a bijection. On
related arguments, compare the selected arms. Nothing follows about
candidate inputs outside the relation without a coverage proof. -/
theorem related (r : e.Rank M δ)
    (A : @Val _ I δ a → @Val _ J ε a → Prop)
    (C : @Val _ I δ c → @Val _ J ε c → Prop)
    (B : @Val _ I δ b → @Val _ J ε b → Prop)
    (guard : ∀ x y, A x y → e.stops M δ x = e.stops N ε y)
    (base : ∀ x y u v, A x y → C u v → e.stops M δ x = true → B (e.answer M δ x u) (e.answer N ε y v))
    (next : ∀ x y, A x y → e.stops M δ x = false → A (e.key M δ x) (e.key N ε y))
    (update : ∀ x y u v, A x y → C u v → e.stops M δ x = false → C (e.accum M δ x u) (e.accum N ε y v))
    {f : @Val _ I δ a → @Val _ I δ c → @Val _ I δ b} {g : @Val _ J ε a → @Val _ J ε c → @Val _ J ε b}
    (hf : e.Equation M δ f) (hg : e.Equation N ε g) :
    ∀ x y u v, A x y → C u v → B (f x u) (g y v) :=
  Proofs.related e r A C B guard base next update hf hg

end Arms

namespace Origin
open Development (Contract totalSolutions)
variable {w : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
  (o : Origin w s b) (r : o.Ranks) (C : Contract w.frag)

/-- Keep the actual installed symbols and names. Recompute the
least solution in each admitted interpretation of the imports. -/
def totalEmbedding (on : w.rules.isSome) :
    Development.Embedding ⟨w, C⟩
      ⟨o.world r, C.extend Hom.left (Development.primitives (totalSolutions o.arms.group))⟩ :=
  Development.step (.install w (o.primitives r) on) C _ rfl rfl

/-- The designated runtime witnesses consistency whenever the import
contract admits its predecessor. -/
theorem total_runtime (allowed : Development.runtime w ∈ C.admitted) :
    Development.runtime (o.world r) ∈
      (C.extend Hom.left (Development.primitives (totalSolutions o.arms.group))).admitted := by
  erw [Development.Contract.admitted_extend]
  exact ⟨allowed, ⟨o.arms.total _ r, (o.arms.valid_iff _).mpr (o.arms.equations _ r)⟩, fun _ h => h.elim⟩

/-- Exact range, including interpretations on different carriers. -/
theorem total_image :
    Interpretation.reduct Hom.left ''
      (C.extend Hom.left (Development.primitives (totalSolutions o.arms.group))).admitted =
      {M | M ∈ C.admitted ∧ ∀ δ, Nonempty (o.arms.Rank M.terms δ)} := by
  refine (Development.totalSolutions_image o.arms.group C).trans ?_
  exact Set.ext fun M => and_congr_right fun _ => forall_congr' (o.arms.total_iff_rank M.terms)

/-- Apply `Embedding.conservative` to the surjective half. Consistency
also needs an admitted old interpretation. -/
theorem total_bijective (on : w.rules.isSome)
    (rank : ∀ M ∈ C.admitted, ∀ δ, Nonempty (o.arms.Rank M.terms δ)) :
    Function.Bijective (o.totalEmbedding r C on).reduct :=
  (o.totalEmbedding r C on).bijective_of_unique fun M hm =>
    Development.primitives_unique C _ M hm (Development.totalSolutions_unique o.arms.group M
      (fun δ => (o.arms.total_iff_rank _ δ).mpr (rank M hm δ)))

theorem total_surjective_iff (on : w.rules.isSome) :
    Function.Surjective (o.totalEmbedding r C on).reduct ↔
    ∀ M ∈ C.admitted, ∀ δ, Nonempty (o.arms.Rank M.terms δ) := by
  refine ⟨fun covers M h => ?_, fun h => (o.total_bijective r C on h).2⟩
  obtain ⟨N, hn⟩ := covers ⟨M, h⟩
  exact ((Set.ext_iff.mp (o.total_image C) M).mp ⟨N.val, N.property, congrArg Subtype.val hn⟩).2

/-- Recover the least expansion and equations of the named installation
from any admitted continuation. Later jobs may further restrict the
image of the composite reduct. -/
theorem total_portable {v : Elaboration.World} (P : Development.InstallPolicy)
    (tail : Elaboration.Extension (o.world r) v)
    (A : (Development.Signature.mk v (Development.follow P tail
      (C.extend Hom.left (Development.primitives (totalSolutions o.arms.group))))).Model) :
    v.lookup (s.key (Source.name b)) = some (o.entry.map tail.hom) ∧
      letI := A.val.types
      let N := A.val.terms.reduct tail.hom
      ∃ tot : ∀ δ, o.arms.group.Total (N.reduct Hom.left) δ,
        N = o.arms.group.extend (N.reduct Hom.left) tot ∧ o.arms.Equations N ∧ Source.GroupTargets o.arms.group N :=
  Proofs.total_portable o r C P tail A

end Origin
end Silmaril.Logic.Lem.Recursion.Ranked
