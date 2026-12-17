module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.UnitPredR.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolThr.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Std.UnitPred

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitPred.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

/-- **(c1), for a derivation.**  A region typed in the partial mode without `eq-effect`: where its
effect has `ro`, `det` or `nb`, its unit has it.  For `nb` the region may fork, detach, and make,
release and destroy locks. -/
theorem CDerOn.unit_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) {π : Pred}
    (hπ : ((eff 𝔸).fx ε).has π) : CUnitReg π r P :=
  CDerOn.proof_unit_std hA1 hR hR' h hπ

/-- **(c1), `nb`, for a derivation whose effect has `ro`.** -/
theorem CDerOn.unit_nb_of_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε))
    (hro : ((eff 𝔸).fx ε).has .ro) : CUnitReg .nb r P :=
  CDerOn.proof_unit_nb_of_ro_std hA1 hR hR' h hro

/-- **(d), for a derived equation.**  An equation between regions derived with the laws of threads
and locks keeps the predicates of the unit. -/
theorem CEq.unit_iff_std {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) (π : Pred) :
    CUnitReg π r P ↔ CUnitReg π r' P := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAtS_std_seg hA1 hDet hU h
  exact Designated.SC.PoolEqAt.unit_iff hv hv' hp π

theorem CDerOn.out_det_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) (hdet : ((eff 𝔸).fx ε).has .det)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ c₀ : Tree (model 𝔸).sig.R ((model 𝔸).lab k),
      Supports (↑(supp (𝔸 := 𝔸) γ ∪ supp h₀ ∪ supp g) : Set 𝔸) c₀ ∧
      (model 𝔸).Mt.psiDet ((model 𝔸).lab k) (supp γ ∪ supp h₀ ∪ supp g) c₀ h₀ ∧
      (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        (model 𝔸).Mt.withSched.out
          (run (St.init (Tree.forget (Tree.thrF c₀ : (thr 𝔸).Tr ((model 𝔸).lab k))))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  CUnitReg.out_det SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    (CDerOn.unit_std hA1 hR hR' h hdet) hp hj

/-- **(T5), `ro`, at the standard model.**  A region typed in the partial mode without `eq-effect`,
with an effect that has `ro`: from each such state the `out` of the scheduler on the region is that
of the scheduler on one `ret x`, or on `⊥`; it is not a fault, and it is not empty. -/
theorem CDerOn.out_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) (hro : ((eff 𝔸).fx ε).has .ro)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (((∃ x : (model 𝔸).lab k,
          (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
            (model 𝔸).Mt.withSched.out
              (run (St.init (Tree.forget (Tree.ret x : (thr 𝔸).Tr ((model 𝔸).lab k))))) w) ∨
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
          (model 𝔸).Mt.withSched.out
            (run (St.init (Tree.forget (⊥ : (thr 𝔸).Tr ((model 𝔸).lab k))))) w) ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w) ∧
      ∃ O, (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
        O.Nonempty :=
  CDerOn.proof_out_ro_std hA1 hR hR' h hro hp hj

/-- **(T5), `ro`, one outcome, at the standard model.**  A region typed in the partial mode
without `eq-effect`, with an effect that has `ro`: from each such state the `out` of the scheduler
on the region has one element: the exit at one `x` in the same state, with no new name, or the
divergence. -/
theorem CDerOn.out_ro_one_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) (hro : ((eff 𝔸).fx ε).has .ro)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∃ x : (model 𝔸).lab k,
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
          some {some (Res.mk ∅ (x, w))}) ∨
      (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some {none} :=
  CUnitReg.out_ro_one SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 (CDerOn.unit_std hA1 hR hR' h hro) hp hj

theorem CDerOn.out_nb_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) (hnb : ((eff 𝔸).fx ε).has .nb)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ O, (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
      O.Nonempty :=
  CDerOn.proof_out_nb_std hA1 hR hR' h hnb hp hj

/-- **`let a = fork[P, Q] c; join a; r` has the predicates of the unit of `c ; r`**, for two valid
sides. -/
theorem unit_forkJoin_std {P₀ : CAssn (thr 𝔸) Γ} (P Q : FmlIn (thr 𝔸) Γ)
    (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    (hv : CValidReg L (.fork P Q c (.join (.var .z) r.wk)) P₀)
    (hv' : CValidReg L (.slet (.lam r.wk) c) P₀) (π : Pred) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ ↔ CUnitReg π (.slet (.lam r.wk) c) P₀ :=
  proof_unit_forkJoin_std P Q c r hv hv' π

theorem unit_forkJoin_of_der {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀
        ε))
    (h' : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε'))
    {π : Pred} (hπ : ((eff 𝔸).fx ε').has π) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ :=
  proof_unit_forkJoin_of_der hA1 hR hR' P Q c r h h' hπ

/-- `let ℓ = newlock[R]; destroy ℓ; r` has the predicates of the unit of `r`, for two valid sides.
-/
theorem unit_newlockDestroy_std {P₀ : CAssn (thr 𝔸) Γ} (R : FmlIn (thr 𝔸) Γ)
    (r : CTm (thr 𝔸) Γ ξ k .reg)
    (hv : CValidReg L (.newlock R (.destroy (.var .z) r.wk)) P₀) (hv' : CValidReg L r P₀)
    (π : Pred) :
    CUnitReg π (.newlock R (.destroy (.var .z) r.wk)) P₀ ↔ CUnitReg π r P₀ :=
  CLaw.unit_iff SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 (sat_poolEq_proved (𝔸 := 𝔸))
    (.newlockDestroy R r) hv hv' π

local macro "ok" : term => `(by decide)

/-- `acquire ℓ; release ℓ; exit ()` is typed at the half of the lock, in each mode. -/
theorem n1L_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Ref.CRule.NoEqEffectA1)
      (.reg μ n1Ty n1L n1Pre (Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one))) :=
  proof_n1L_der μ

/-- `exit ()` is typed at the same precondition, with every predicate, in each mode. -/
theorem n1R_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Ref.CRule.NoEqEffectA1)
      (.reg μ n1Ty n1R n1Pre Fx.one) :=
  proof_n1R_der μ

/-- `acquire ℓ; release ℓ; exit ()` is valid at the half of the lock. -/
theorem n1L_valid : CValidReg (n1Ty (𝔸 := 𝔸)) n1L n1Pre :=
  proof_n1L_valid

/-- `exit ()` is valid at the half of the lock. -/
theorem n1R_valid : CValidReg (n1Ty (𝔸 := 𝔸)) n1R n1Pre :=
  proof_n1R_valid

theorem n1_le :
    CEqReg (Designated.SC.EqSem.pool (thr 𝔸) SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16) n1Ty (CTm.choice n1L n1R)
      n1R n1Pre :=
  proof_n1_le

/-- **(N1), the right side.**  `exit ()` has the effect clause of today at each predicate. -/
theorem n1_eff : CEffReg (effSem 𝔸) (n1Ty (𝔸 := 𝔸)) n1R n1Pre Fx.one :=
  proof_n1_eff

/-- **(N1), the unit.**  The choice has each predicate of the unit: those of `exit ()`. -/
theorem n1_unit (π : Pred) : CUnitReg π (CTm.choice (n1L (𝔸 := 𝔸)) n1R) n1Pre :=
  proof_n1_unit π

end

end SC.Std

end SSA.Vff77e904
