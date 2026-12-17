module

public import Silmaril.SSA.KrishnaswamiStageOps.Std.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.UnitPredR.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.LePool.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.ExampleLock.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Std.UnitPred

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitPred.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.RunOrder.Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (equivariantD16 localActD16 noInventD16 sigD16)
open _root_.SSA.Designated.SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

/-! ## (c1) and (d) -/

/-- **(c1), for a derivation.**  A region typed in the partial mode without `eq-effect`: where its
effect has `ro`, `det` or `nb`, its unit has it.  For `nb` the region may fork, detach, and make,
release and destroy locks. -/
theorem CDerOn.unit_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) {π : Pred}
    (hπ : ((eff 𝔸).fx ε).has π) : CUnitReg π r P :=
  CDerOn.proof_unit_std hR hR' h hπ

/-- **(c1), `nb`, for a derivation whose effect has `ro`.** -/
theorem CDerOn.unit_nb_of_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε))
    (hro : ((eff 𝔸).fx ε).has .ro) : CUnitReg .nb r P :=
  CDerOn.proof_unit_nb_of_ro_std hR hR' h hro

/-- **(d), for a derived equation.**  An equation between regions derived with the laws of threads
and locks keeps the predicates of the unit. -/
theorem CEq.unit_iff_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) (π : Pred) :
    CUnitReg π r P ↔ CUnitReg π r' P := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAt_std hDet hU h
  exact PoolEqAt.unit_iff hv hv' hp π

/-! ## (T5), for a typed region -/

/-- **(T5), `det`, at the standard model.**  A region typed in the partial mode without `eq-effect`,
with an effect that has `det`: from each state `h · g` where `(h, ∅)` with a token is a part of the
precondition, the `out` of the scheduler on the region is the `out` of the scheduler on a tree of
the model, with no thread node, that has `Ψ_det` at `h`; and it is not a fault.  For a closed
program
the environment is that of the empty context. -/
theorem CDerOn.out_det_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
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
  CUnitReg.out_det equivariantD16 noInventD16 Heap.w1
    (CDerOn.unit_std hR hR' h hdet) hp hj

/-- **(T5), `ro`, at the standard model.**  A region typed in the partial mode without `eq-effect`,
with an effect that has `ro`: from each such state the `out` of the scheduler on the region is that
of the scheduler on one `ret x`, or on `⊥`; it is not a fault, and it is not empty. -/
theorem CDerOn.out_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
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
  CDerOn.proof_out_ro_std hR hR' h hro hp hj

/-- **(T5), `ro`, one outcome, at the standard model.**  A region typed in the partial mode
without `eq-effect`, with an effect that has `ro`: from each such state the `out` of the scheduler
on the region has one element: the exit at one `x` in the same state, with no new name, or the
divergence. -/
theorem CDerOn.out_ro_one_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) (hro : ((eff 𝔸).fx ε).has .ro)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∃ x : (model 𝔸).lab k,
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
          some {some (Res.mk ∅ (x, w))}) ∨
      (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some {none} :=
  CUnitReg.out_ro_one equivariantD16 noInventD16 Heap.w1 (CDerOn.unit_std hR hR' h hro) hp hj

/-- **(T5), `nb`, at the standard model.**  A region typed in the partial mode without `eq-effect`,
with an effect that has `nb`: from each state `h · g` where `(h, ∅)` with a token is a part of the
precondition, the `out` of the scheduler on the region is not a fault and is not empty: some run
exits, or some run diverges.  The region may fork, detach, and make, release and destroy locks. -/
theorem CDerOn.out_nb_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) (hnb : ((eff 𝔸).fx ε).has .nb)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ O, (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
      O.Nonempty :=
  CDerOn.proof_out_nb_std hR hR' h hnb hp hj

/-! ## (e) -/

/-- **`let a = fork[P, Q] c; join a; r` has the predicates of the unit of `c ; r`**, for two valid
sides. -/
theorem unit_forkJoin_std {P₀ : CAssn (thr 𝔸) Γ} (P Q : FmlIn (thr 𝔸) Γ)
    (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    (hv : CValidReg L (.fork P Q c (.join (.var .z) r.wk)) P₀)
    (hv' : CValidReg L (.slet (.lam r.wk) c) P₀) (π : Pred) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ ↔ CUnitReg π (.slet (.lam r.wk) c) P₀ :=
  proof_unit_forkJoin_std P Q c r hv hv' π

/-- **The example.**  Let `let a = fork[P, Q] c; join a; r` and `c ; r` be typed in the partial
mode, without `eq-effect`.  Where the effect of `c ; r` has `ro`, `det` or `nb`, the unit of
`let a = fork[P, Q] c; join a; r` has it: the thread is hidden.  (The effect of the first has none
of the three: it has a `fork`, so neither `ro` nor `det`, and a `join`, so not `nb`.) -/
theorem unit_forkJoin_of_der {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀
        ε))
    (h' : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε'))
    {π : Pred} (hπ : ((eff 𝔸).fx ε').has π) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ :=
  proof_unit_forkJoin_of_der hR hR' P Q c r h h' hπ

/-- `let ℓ = newlock[R]; destroy ℓ; r` has the predicates of the unit of `r`, for two valid sides.
-/
theorem unit_newlockDestroy_std {P₀ : CAssn (thr 𝔸) Γ} (R : FmlIn (thr 𝔸) Γ)
    (r : CTm (thr 𝔸) Γ ξ k .reg)
    (hv : CValidReg L (.newlock R (.destroy (.var .z) r.wk)) P₀) (hv' : CValidReg L r P₀)
    (π : Pred) :
    CUnitReg π (.newlock R (.destroy (.var .z) r.wk)) P₀ ↔ CUnitReg π r P₀ :=
  RunOrder.Ref.CLaw.unit_iffR equivariantD16 noInventD16 Heap.w1 localActD16 (sat_poolEq_proved (𝔸 := 𝔸))
    (.newlockDestroy R r) hv hv' π

/-! ## `acquire; release; r ≤ r` at any share, and (N1) -/

/-- `acquire ℓ; release ℓ; exit ()` is typed at the half of the lock, in each mode. -/
theorem n1L_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect)
      (.reg μ n1Ty n1L n1Pre (Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one))) :=
  proof_n1L_der μ

/-- `exit ()` is typed at the same precondition, with every predicate, in each mode. -/
theorem n1R_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ n1Ty n1R n1Pre Fx.one) :=
  CDerOn.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun _ _ hq => hq

/-- **(N1), the equation.**  At the half of a lock,
`(acquire ℓ; release ℓ; exit ()) ⊕ exit () = exit ()` holds of the order of four clauses: this is
`acquire ℓ; release ℓ; exit () ≤ exit ()`.  Of the order of four clauses; false on runs, so of the
equality of pools of the standard model: see `SC/Std/Stuck.lean` (`n1_not_leR`). -/
theorem n1_le :
    CEqReg (EqSem.pool (thr 𝔸) equivariantD16 noInventD16 Heap.w1 localActD16) n1Ty (CTm.choice n1L n1R)
      n1R n1Pre :=
  ceqReg_acquire_release_le equivariantD16 noInventD16 Heap.w1 localActD16 _ _ n1L_valid n1R_valid

end

end SC.Std

end SSA.RunOrder
