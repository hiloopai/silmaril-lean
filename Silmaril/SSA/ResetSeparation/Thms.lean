module

public import Silmaril.SSA.ResetSeparation.Defs
public import Silmaril.SSA.ResetReflection.Thms
import Silmaril.Proofs.SSA.ResetSeparation.Invariant

/-!
# Defined M9 is not uniformly admissible in Neel Krishnaswami's base rules

This is a new syntactic separation for base §4.9 and theory §5.5.
The premise uses one valid loop-free signature equation. The endpoint typings
work even without it. See NOTICES/KrishnaswamiSSA for the source pin.
-/

public section

namespace SSA.ResetSeparation
open Ref Nom Silmaril.SSA.FixIgnores

variable {Γ : Ctx sig}

/-- The visible heap and scheduler satisfy the nominal soundness hypotheses. -/
theorem machine_laws : I.mach.Equivariant ∧ I.mach.NoInvent ∧
    NomSepAlg.W1 ℕ Token ∧ NomSepAlg.W2 ℕ Token :=
  ⟨Proofs.equivariant, Proofs.noInvent, Proofs.w1, Proofs.w2⟩

/-- No primitive call is given a nonempty domain. The loop uses only ghost instructions. -/
theorem action_valid (f : sig.EOp) : (sg.sp f).Valid (sg.fresh f) :=
  fun _ _ _ h => False.elim h

/-- Every registered equation holds in the original semantics, including both typings. -/
theorem schema_valid {l : sig.LTy} {J : LTyR I Γ l} {r s : RTm I Γ l .reg} {P : Assn I Γ}
    (h : sg.ax J r s P) : EqReg J r s P :=
  Proofs.schema_valid h

/-- The assertion is precise even though refilling allows either color. -/
theorem precise : Silmaril.SSA.FixIgnores.Precise (Q (Γ := Γ)) := Proofs.precise

/-- Both round typings are independent of the choice of signature equations. -/
theorem rounds (Sg : Specs I) : Der Sg E (.lab .part (R (Γ := Γ)) t M) ∧
    Der Sg E (.lab .part (R (Γ := Γ)) (onBack Q t) M) :=
  ⟨Proofs.typed_round Sg, Proofs.typed_back Sg⟩

/-- The right-hand side of the premise also type-checks without any signature equations. -/
theorem prefixed (Sg : Specs I) : Der Sg E (.lab .part (R (Γ := Γ)) (hv Q (onBack Q t)) M) :=
  ResourceLaws.hv_of_typed substEff precise Std.supp_punit (rounds Sg).2

/-- Both loop endpoints have the same partial contract, even in the bare signature. -/
theorem defined (Sg : Specs I) : Der Sg E (.lab .part (M (Γ := Γ)) loop M) ∧
    Der Sg E (.lab .part (M (Γ := Γ)) (hv Q loop) M) :=
  Proofs.defined Sg

/-- Lambda congruence applied to the single region equation gives the exact M9 premise. -/
theorem premise : Der sg E (.eqLab (R (Γ := [])) (onBack Q t) (hv Q (onBack Q t)) M) :=
  Proofs.premise

/-- Every base derivation passes the auxiliary test, including both arms of fix-sim. -/
theorem respects {j : Judg I E} (h : Der sg E j) : Test j :=
  Proofs.to_test h (Proofs.invariant h)

/-- Only the raw loop admits an infinite execution from this auxiliary state. -/
theorem divergence_gap :
    aux.Diverges ((loop (Γ := [])).den .unit .unit) (.at .red none) ∧
    ¬ aux.Diverges ((hv Q (loop (Γ := []))).den .unit .unit) (.at .red none) :=
  ⟨Proofs.infinite, Proofs.loses⟩

/-- An infinite execution is impossible from any finite budget. -/
theorem bounded (n : ℕ) (w : Token) :
    ¬ aux.Diverges ((loop (Γ := [])).den .unit .unit) (.at w (some n)) :=
  Proofs.bounded n w

/-- No derivation of the conclusion exists, even allowing arbitrary intermediate terms. -/
theorem not_derivable : ¬ Der sg E (.eqLab (M (Γ := [])) loop (hv Q loop) M) :=
  fun h => Proofs.fails_test (respects h)

/-- The same equation holds in the original semantics by precise reset reflection. -/
theorem conclusion_valid : EqLab (M (Γ := [])) loop (hv Q loop) M :=
  ResetReflection.of_der machine_laws.1 machine_laws.2.1 machine_laws.2.2.1 machine_laws.2.2.2
    precise action_valid (fun _ _ _ _ h => schema_valid h) premise (defined sg).1

/-- Counterinstance to uniform admissibility, with the printed premise and both endpoint typings. -/
theorem counterexample :
    Silmaril.SSA.FixIgnores.Precise (Q (Γ := [U])) ∧
    Der sg E (.eqLab (R (Γ := [])) (onBack Q t) (hv Q (onBack Q t)) M) ∧
    Der sg E (.lab .part (M (Γ := [])) loop M) ∧
    Der sg E (.lab .part (M (Γ := [])) (hv Q loop) M) ∧
    EqLab (M (Γ := [])) loop (hv Q loop) M ∧
    ¬ Der sg E (.eqLab (M (Γ := [])) loop (hv Q loop) M) :=
  ⟨precise, premise, (defined sg).1, (defined sg).2, conclusion_valid, not_derivable⟩

end SSA.ResetSeparation
