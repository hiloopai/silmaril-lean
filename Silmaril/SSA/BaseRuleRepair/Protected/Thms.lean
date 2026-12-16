module

public import Silmaril.SSA.BaseRuleRepair.StandardRecords.Thms
public import Silmaril.SSA.BasePreservation.IsolatedCell.Thms

/-!
# From base weakening to the two record equations

Silmaril corollaries for Neel Krishnaswami's *ssa-v2*, base §4.11 and
theory §1.9 (see `NOTICES/KrishnaswamiSSA`). Use the five contracts of
`Std.specs`, its empty region equation table and `HeapTypicality.effects`.
One route checks individual derivations. The other assumes the open
fresh-address comparison for a fixed type of names.
-/

public section

namespace SSA.BaseRuleRepair

open Ref SSA.Std BaseStructure BasePreservation BasePreservation.Escape
open BasePreservation.ProtectedNames (Supported trial)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k : sig.LTy}
  {L : LTyR (model 𝔸) Γ l} {M N : LTyR (model 𝔸) Γ k} {t u : RTm (model 𝔸) Γ l (.lab k)}
  {A : sig.Ty} {B : LTyR (model 𝔸) (A :: Γ) k}

/-- The two proofs can check different replacements, at any depth. -/
theorem meet_supported (d : Supported (.eqLab L t u M)) (e : Supported (.eqLab L t u N)) :
    Proven (.eqLab L t u (M.meet N)) :=
  meet_at_arguments d.der e.der (fun C _ => d.weaken C) (fun C _ => e.weaken C)

/-- Only the derivation in the witness context needs the certificate. -/
theorem ex_supported (d : Supported (.eqLab L.wk t.wk u.wk B)) :
    Proven (.eqLab L t u B.ex) :=
  ex_at_arguments d.der (fun C _ => d.weaken C)

variable (compare : ∀ Δ (p : Parameters.Code 𝔸 Δ), ProducerTest.Escaping p →
  IsolatedCell.Remaining p → Proven (trial p) → Proven (ProducerTest.fresh p))

include compare

/-- Solving the residual S2 comparison suffices for meet of arbitrary label equations. -/
theorem meet_of_fresh (d : Proven (.eqLab L t u M)) (e : Proven (.eqLab L t u N)) :
    Proven (.eqLab L t u (M.meet N)) :=
  let weaken := IsolatedCell.residual_iff.mpr compare
  meet_at_arguments d e (fun C _ => weaken _ C d) (fun C _ => weaken _ C e)

/-- The same comparison suffices for hiding an arbitrary witness. -/
theorem ex_of_fresh (d : Proven (.eqLab L.wk t.wk u.wk B)) :
    Proven (.eqLab L t u B.ex) :=
  ex_at_arguments d (fun C _ => IsolatedCell.residual_iff.mpr compare _ C d)

end SSA.BaseRuleRepair
