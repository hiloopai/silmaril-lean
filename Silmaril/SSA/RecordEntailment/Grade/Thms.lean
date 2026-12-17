module

public import Silmaril.SSA.RecordEntailment.Grade.Defs
public import Silmaril.SSA.RecordSaturation.Defs
import Silmaril.Proofs.SSA.RecordEntailment.Grade.Slices

/-!
# Effect grades cannot separate a meet of base SSA label equations

New results for Neel Krishnaswami's *ssa-v2*, base §4.11 and theory §1.9.
See the [guide](README.md) for the precise scope and a public client.
-/

public section

namespace SSA.RecordEntailment.Grade

open SSA.Std BaseStructure BasePreservation.Escape RecordSaturation Ref

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {X : Site.J N → Prop} {L K J : LTyR (model N) Γ l} {M U V : LTyR (model N) Γ k}
  {t u : RTm (model N) Γ l (.lab k)} {m : Mode}

/-- Derivability itself respects every original rule. -/
theorem proven_closed : Closed (Proven (N := N)) :=
  Proofs.proven_closed

/-- Every syntactic derivation is valid in any such model. -/
theorem Closed.sound (h : Closed X) {j : Site.J N} (d : Proven j) : X j :=
  Proofs.sound h d

/-- If both endpoints partially type in the model at new exits, the equation also holds there. -/
theorem Closed.change_exits (h : Closed X) (dt : X (.lab .part L t (M.set .none)))
    (du : X (.lab .part L u (M.set .none))) (d : X (.eqLab K t u M)) : X (.eqLab L t u M) :=
  Proofs.change_exits h dt du d

/-- The two equations and both typings may be model truths only. Test any
entry promises on any domain covered up to frames, even at exits different
from those of either equation. Transfer the donor's grades while keeping
the receiver's independently established mode. -/
theorem Closed.meet_grades (h : Closed X) (d : X (.eqLab K t u U)) (e : X (.eqLab J t u V))
    (inc : ∀ γ x, M.at γ x ⊆ (close U).at γ x ∪ (close V).at γ x)
    (dt : X (.lab m L t (M.set .none))) (du : X (.lab .part L u M)) : X (.lab m L t M) :=
  Proofs.meet_grades h d e inc dt du

/-- Given syntactic premises at the same exits, no model can separate the
endpoints by a partial grade test on any subdomain of their union.
For the reverse direction apply this to the symmetric equations. -/
theorem Closed.meet_partial (h : Closed X) (d : Proven (.eqLab L t u U)) (e : Proven (.eqLab L t u V))
    (inc : ∀ γ x, M.at γ x ⊆ U.at γ x ∪ V.at γ x) (b : X (.lab .part L u M)) : X (.lab .part L t M) :=
  Proofs.meet_partial h d e inc b

variable {Y : sig.Ty} {R : LTyR (model N) (Y :: Γ) k} {D : LTyR (model N) (Y :: Γ) l}

/-- The corresponding transfer for hiding. The tested partial typings must
hold in the witness context. Only the donor must retain the tested grades there. -/
theorem Closed.ex_grades (h : Closed X) (d : X (.eqLab D t.wk u.wk R))
    (inc : ∀ γ x, M.at γ x ⊆ (close R).ex.at γ x)
    (dt : X (.lab m L t (M.set .none)))
    (a : X (.lab .part L.wk t.wk ((M.wk (A := Y)).set .none)))
    (b : X (.lab .part L.wk u.wk (M.wk (A := Y)))) : X (.lab m L t M) :=
  Proofs.ex_grades h d inc dt a b

/-- For a name-free witness, the two syntactic tests lift. No restriction
on the derivations, including replacement and loop rules. -/
theorem ex_nameFree (free : ∀ a : (model N).ty Y, Nom.supp (𝔸 := N) a = ∅)
    (d : Proven (.eqLab D t.wk u.wk R)) (inc : ∀ γ x, M.at γ x ⊆ (close R).ex.at γ x)
    (dt : Proven (.lab m L t (M.set .none))) (du : Proven (.lab .part L u M)) : Proven (.lab m L t M) :=
  Proofs.ex_nameFree free d inc dt du

end SSA.RecordEntailment.Grade
