module

public import Silmaril.SSA.PowersetComparison.Guarded.Defs

/-! Framed extension of the guarded comparison in Neel Krishnaswami's
powerset note §§5.3, 7.4. -/

public section

namespace Silmaril.SSA.PowersetComparison.Guarded.Proofs

open _root_.SSA AssertionPowerset AssertionIdeas

variable {H : Type} [SepAlg H] {S : Sig} {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
  (C : Spec H S) (t s : LTm S Γ L P) (U : C.Refine Γ P)

/-- With both endpoint triples, this guard on the direct translations
is equivalent to the framed equation on the original terms. -/
theorem equivalent_iff (Q : C.Refine Γ (.lab L)) :
    C.Equivalent t s U Q ↔ C.Correct t U Q ∧ C.Correct s U Q ∧
      State.act id (atInput C P U) (C.impl.interp t.D) =
        State.act id (atInput C P U) (C.impl.interp s.D) := by
  have e : (∀ γ x, Agree (U γ x) (C.run t γ x) (C.run s γ x)) ↔
      State.act id (atInput C P U) (C.impl.interp t.D) =
        State.act id (atInput C P U) (C.impl.interp s.D) := by
    refine Iff.trans ?_ (State.act_eq id (p := atInput C P U) (f := C.impl.interp t.D)
      (g := C.impl.interp s.D)).symm
    simp only [Spec.run_eq_erased, Spec.erased, AssertionPowerset.agree_iff]
    cases P with
    | reg =>
      rw [C.impl.interp_D_reg, C.impl.interp_D_reg]
      constructor
      · intro h γ w hw
        simpa only [Spec.applyImpl, Spec.forget_restore] using h (C.restore γ) .unit w hw
      · rintro h γ ⟨⟩ w hw
        apply h (C.forget γ) w
        change w ∈ up (U (C.restore (C.forget γ)) .unit)
        rwa [Spec.restore_forget]
    | lab M =>
      rw [C.impl.interp_D_lbl, C.impl.interp_D_lbl]
      constructor
      · rintro h ⟨γ, x⟩ w hw
        simpa only [Spec.applyImpl, Spec.forget_restore] using h (C.restore γ) x w hw
      · intro h γ x w hw
        apply h (C.forget γ, x) w
        change w ∈ up (U (C.restore (C.forget γ)) x)
        rwa [Spec.restore_forget]
  rw [← e]
  exact ⟨fun d => ⟨fun γ x => (d γ x).1, fun γ x => (d γ x).2.1, fun γ x => (d γ x).2.2⟩,
    fun ⟨a, b, h⟩ γ x => ⟨a γ x, b γ x, h γ x⟩⟩

variable {T : Abstract.Theory (State.tests H) (Ops H S)}

/-- C1 for the presentation by guarded indexed combinators. This class
fixes the assertion and pure interpretations. The guarded deduction rules
use pure uniformity. -/
theorem abstract_complete :
    Abstract.Der T (.gate (test C P U) ((symbols C).label t))
      (.gate (test C P U) ((symbols C).label s)) ↔
    ∀ M : Abstract.Model.{1,0,0,1} (State.tests H) (Ops H S), Abstract.Models M T →
      M.gate (Abstract.ctx_eq (symbols C) M (P.ext Γ) ▸ test C P U) (((symbols C).interpret M).interp t.D) =
      M.gate (Abstract.ctx_eq (symbols C) M (P.ext Γ) ▸ test C P U) (((symbols C).interpret M).interp s.D) := by
  exact Abstract.targetA_at (symbols C) (test C P U) t s

/-- Instantiate the guarded deduction on the original powerset specification.
Agreement is tested on the precondition extended by every frame. -/
theorem sound (h : Abstract.Models (concrete H S) T)
    (d : Abstract.Der T (.gate (test C P U) ((symbols C).label t))
      (.gate (test C P U) ((symbols C).label s)))
    {Q : C.Refine Γ (.lab L)} (ht : C.Correct t U Q) (hs : C.Correct s U Q) :
    C.Equivalent t s U Q := by
  refine (equivalent_iff C t s U Q).mpr ⟨ht, hs, ?_⟩
  have e := Abstract.sound (concrete H S) h d
  have ht' := Abstract.eval_direct (symbols C) (concrete H S) t.D
  have hs' := Abstract.eval_direct (symbols C) (concrete H S) s.D
  change State.act id (test C P U) _ = State.act id (test C P U) _ at e
  have aux {D E A : Type} (eq : D = E) (p : (State.tests H).Pred E)
      {u v : D → Beh H A} {u' v' : E → Beh H A} (hu : HEq u u') (hv : HEq v v')
      (a : State.act id (eq.symm ▸ p) u = State.act id (eq.symm ▸ p) v) :
      State.act id p u' = State.act id p v' := by
    cases eq
    cases hu
    cases hv
    exact a
  exact aux (Abstract.ctx_eq (symbols C) (concrete H S) _) (atInput C P U) ht' hs' e

end Silmaril.SSA.PowersetComparison.Guarded.Proofs
