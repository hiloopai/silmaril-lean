module

public import Silmaril.SSA.Krishnaswami9BA.Std.UnitPred.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Std.UnitPred

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/UnitPred.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}

/-- **(T5), `ro`, at the standard model.**  A region typed in the partial mode without `eq-effect`,
with an effect that has `ro`: from each such state the `out` of the scheduler on the region is that
of the scheduler on one `ret x`, or on `⊥`; it is not a fault, and it is not empty. -/
theorem CDerOn9BA.out_ro_std {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff9BA 𝔸).E Γ}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax R (.reg .part L r P ε)) (hro : ((eff9BA 𝔸).fx ε).has .ro)
    {γ : (modelD16 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (((∃ x : (modelD16 𝔸).lab k,
          (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
            (modelD16 𝔸).Mt.withSched.out
              (run (St.init (Tree.forget (Tree.ret x : (thrD16 𝔸).Tr ((modelD16 𝔸).lab k))))) w) ∨
        (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
          (modelD16 𝔸).Mt.withSched.out
            (run (St.init (Tree.forget (⊥ : (thrD16 𝔸).Tr ((modelD16 𝔸).lab k))))) w) ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w) ∧
      ∃ O, (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
        O.Nonempty :=
  CDerOn9BA.proof_out_ro_std hR hR' h hro hp hj

/-- **(T5), `ro`, one outcome, at the standard model.**  A region typed in the partial mode
without `eq-effect`, with an effect that has `ro`: from each such state the `out` of the scheduler
on the region has one element: the exit at one `x` in the same state, with no new name, or the
divergence. -/
theorem CDerOn9BA.out_ro_one_std {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff9BA 𝔸).E Γ}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax R (.reg .part L r P ε)) (hro : ((eff9BA 𝔸).fx ε).has .ro)
    {γ : (modelD16 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∃ x : (modelD16 𝔸).lab k,
        (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
          some {some (Res.mk ∅ (x, w))}) ∨
      (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some {none} :=
  CUnitReg.out_ro_one equivariantD16 noInventD16 Heap.w1 (CDerOn9BA.unit_std hR hR' h hro) hp hj

/-- **(T5), `nb`, at the standard model.**  A region typed in the partial mode without `eq-effect`,
with an effect that has `nb`: from each state `h · g` where `(h, ∅)` with a token is a part of the
precondition, the `out` of the scheduler on the region is not a fault and is not empty: some run
exits, or some run diverges.  The region may fork, detach, and make, release and destroy locks. -/
theorem CDerOn9BA.out_nb_std {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff9BA 𝔸).E Γ}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax R (.reg .part L r P ε)) (hnb : ((eff9BA 𝔸).fx ε).has .nb)
    {γ : (modelD16 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ O, (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
      O.Nonempty :=
  CUnitReg.out_nb equivariantD16 noInventD16 Heap.w1
    (Ref.CDerOn9BA.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 hR hR' h).1
    (CDerOn9BA.unit_std hR hR' h hnb) hp hj

/-! ## (e) -/

/-- **`let a = fork[P, Q] c; join a; r` has the predicates of the unit of `c ; r`**, for two valid
sides. -/
theorem unit_forkJoin_std {P₀ : CAssnD16 (thrD16 𝔸) Γ} (P Q : FmlInD16 (thrD16 𝔸) Γ)
    (c : CTm9BA (thrD16 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg)
    (hv : CValidReg9BA L (.fork P Q c (.join (.var .z) r.wk)) P₀)
    (hv' : CValidReg9BA L (.slet (.lam r.wk) c) P₀) (π : Pred) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ ↔ CUnitReg π (.slet (.lam r.wk) c) P₀ :=
  proof_unit_forkJoin_std P Q c r hv hv' π

/-- **The example.**  Let `let a = fork[P, Q] c; join a; r` and `c ; r` be typed in the partial
mode, without `eq-effect`.  Where the effect of `c ; r` has `ro`, `det` or `nb`, the unit of
`let a = fork[P, Q] c; join a; r` has it: the thread is hidden.  (The effect of the first has none
of the three: it has a `fork`, so neither `ro` nor `det`, and a `join`, so not `nb`.) -/
theorem unit_forkJoin_of_der {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {P₀ : CAssnD16 (thrD16 𝔸) Γ}
    (P Q : FmlInD16 (thrD16 𝔸) Γ) (c : CTm9BA (thrD16 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg)
    {ε ε' : (eff9BA 𝔸).E Γ}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀ ε))
    (h' : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε'))
    {π : Pred} (hπ : ((eff9BA 𝔸).fx ε').has π) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ :=
  proof_unit_forkJoin_of_der hR hR' P Q c r h h' hπ

/-- `let ℓ = newlock[R]; destroy ℓ; r` has the predicates of the unit of `r`, for two valid sides.
-/
theorem unit_newlockDestroy_std {P₀ : CAssnD16 (thrD16 𝔸) Γ} (R : FmlInD16 (thrD16 𝔸) Γ)
    (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg)
    (hv : CValidReg9BA L (.newlock R (.destroy (.var .z) r.wk)) P₀) (hv' : CValidReg9BA L r P₀)
    (π : Pred) :
    CUnitReg π (.newlock R (.destroy (.var .z) r.wk)) P₀ ↔ CUnitReg π r P₀ :=
  CLaw9BA.unit_iff equivariantD16 noInventD16 Heap.w1 localActD16 (sat_poolEq_proved9BA (𝔸 := 𝔸))
    (.newlockDestroy R r) hv hv' π

/-- At the whole lock, `acquire v; release v; r` has the predicates of the unit of `r`, for two
valid sides. -/
theorem unit_acquireRelease_std {F : CAssnD16 (thrD16 𝔸) Γ} {m : WithTop ℕ} {O : Finset ℕ}
    (R : FmlInD16 (thrD16 𝔸) Γ) (v : Tm sigD16 .pure ξ.ctx (.base (thrD16 𝔸).lck))
    (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg)
    (hv : CValidReg9BA L (.acquire v (.release v r))
      (((Ref.obsAD16 (thrD16 𝔸) Γ m O).star (lockAD16 1 one_pos (le_refl 1) v.lg R)).star F))
    (hv' : CValidReg9BA L r
      (((Ref.obsAD16 (thrD16 𝔸) Γ m O).star (lockAD16 1 one_pos (le_refl 1) v.lg R)).star F)) (π : Pred) :
    CUnitReg π (.acquire v (.release v r))
        (((Ref.obsAD16 (thrD16 𝔸) Γ m O).star (lockAD16 1 one_pos (le_refl 1) v.lg R)).star F) ↔
      CUnitReg π r (((Ref.obsAD16 (thrD16 𝔸) Γ m O).star (lockAD16 1 one_pos (le_refl 1) v.lg R)).star F) :=
  unit_acquireRelease equivariantD16 Heap.w1 R v r hv hv' π

/-! ## `acquire; release; r ≤ r` at any share, and (N1) -/

/-- **`acquire v; release v; r ≤ r` in the equality of pools of the standard model**, at any share
of
the lock, for two valid sides: `(acquire v; release v; r) ⊕ r = r`. -/
theorem ceqReg_acquire_release_le_std (v : Tm sigD16 .pure ξ.ctx (.base (thrD16 𝔸).lck))
    (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg) (hv : CValidReg9BA L (.acquire v (.release v r)) P)
    (hv' : CValidReg9BA L r P) :
    CEqReg9BA (poolEqD16 𝔸) L (CTm9BA.choice (.acquire v (.release v r)) r) r P :=
  proof_ceqReg_acquire_release_le_std v r hv hv'

/-- `acquire ℓ; release ℓ; exit ()` is typed at the half of the lock, in each mode. -/
theorem n1L_der {Ax : CAx9BA (thrD16 𝔸)} (μ : Mode) :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoEqEffect)
      (.reg μ n1Ty n1L n1Pre (Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one))) :=
  proof_n1L_der μ

/-- `exit ()` is typed at the same precondition, with every predicate, in each mode. -/
theorem n1R_der {Ax : CAx9BA (thrD16 𝔸)} (μ : Mode) :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ n1Ty n1R n1Pre Fx.one) :=
  proof_n1R_der μ

/-- `acquire ℓ; release ℓ; exit ()` is valid at the half of the lock. -/
theorem n1L_valid : CValidReg9BA (n1Ty (𝔸 := 𝔸)) n1L n1Pre :=
  proof_n1L_valid

/-- `exit ()` is valid at the half of the lock. -/
theorem n1R_valid : CValidReg9BA (n1Ty (𝔸 := 𝔸)) n1R n1Pre :=
  proof_n1R_valid

/-- The precondition has a part at each environment: the half of the cell of `ℓ`, not held, and the
token. -/
theorem n1Pre_sat (γ : (modelD16 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc]) :
    ((n1Pre (𝔸 := 𝔸)).sat γ).Nonempty :=
  proof_n1Pre_sat γ

/-- **(N1), the equation.**  At the half of a lock,
`(acquire ℓ; release ℓ; exit ()) ⊕ exit () = exit ()` holds of the equality of pools: this is
`acquire ℓ; release ℓ; exit () ≤ exit ()`. -/
theorem n1_le : CEqReg9BA (poolEqD16 𝔸) n1Ty (CTm9BA.choice n1L n1R) n1R n1Pre :=
  proof_n1_le

/-- **(N1), the right side.**  `exit ()` has the effect clause of today at each predicate. -/
theorem n1_eff : CEffReg9BA (effSemD16 𝔸) (n1Ty (𝔸 := 𝔸)) n1R n1Pre Fx.one :=
  proof_n1_eff

/-- **(N1), the unit.**  The choice has each predicate of the unit: those of `exit ()`. -/
theorem n1_unit (π : Pred) : CUnitReg π (CTm9BA.choice (n1L (𝔸 := 𝔸)) n1R) n1Pre :=
  proof_n1_unit π

/-- **(N1), the cut.**  The choice has the effect clause of today at no predicate, with no part: its
first segment has an end at `acquire`.  So the effect clause, read at the thread nodes that a region
reaches, is not kept by an equation that holds of the equality of pools at a share less than `1`. -/
theorem n1_not_effAt (π : Pred)
    (γ : (modelD16 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc]) (D : Finset 𝔸)
    (q : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) :
    ¬ EffAtD16 (effSemD16 𝔸) π n1Ty γ D ((CTm9BA.choice (n1L (𝔸 := 𝔸)) n1R).den γ) q :=
  proof_n1_not_effAt π γ D q

/-- **(N1).**  The choice has the effect clause of today at no effect that has a predicate: the
equation `n1_le` of the equality of pools has a right side with every predicate, and a left side
with none. -/
theorem n1_not_eff {δ : Fx} {π : Pred} (hπ : δ.has π) :
    ¬ CEffReg9BA (effSemD16 𝔸) (n1Ty (𝔸 := 𝔸)) (CTm9BA.choice n1L n1R) n1Pre δ :=
  proof_n1_not_eff hπ

end

end Std

end SSA
