module

public import Silmaril.SSA.KrishnaswamiValidity.Std.UnitPred.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Std.UnitPred

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitPred.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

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
theorem Graded.CDerOn.out_ro_std {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (Graded.eff 𝔸).E Γ}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax R (.reg .part L r P ε)) (hro : ((Graded.eff 𝔸).fx ε).has .ro)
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
  Graded.CDerOn.proof_out_ro_std hR hR' h hro hp hj

/-- **(T5), `ro`, one outcome, at the standard model.**  A region typed in the partial mode
without `eq-effect`, with an effect that has `ro`: from each such state the `out` of the scheduler
on the region has one element: the exit at one `x` in the same state, with no new name, or the
divergence. -/
theorem Graded.CDerOn.out_ro_one_std {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (Graded.eff 𝔸).E Γ}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax R (.reg .part L r P ε)) (hro : ((Graded.eff 𝔸).fx ε).has .ro)
    {γ : (modelD16 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∃ x : (modelD16 𝔸).lab k,
        (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
          some {some (Res.mk ∅ (x, w))}) ∨
      (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some {none} :=
  CUnitReg.out_ro_one equivariantD16 noInventD16 Heap.w1 (Graded.CDerOn.unit_std hR hR' h hro) hp hj

/-- **(T5), `nb`, at the standard model.**  A region typed in the partial mode without `eq-effect`,
with an effect that has `nb`: from each state `h · g` where `(h, ∅)` with a token is a part of the
precondition, the `out` of the scheduler on the region is not a fault and is not empty: some run
exits, or some run diverges.  The region may fork, detach, and make, release and destroy locks. -/
theorem Graded.CDerOn.out_nb_std {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (Graded.eff 𝔸).E Γ}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax R (.reg .part L r P ε)) (hnb : ((Graded.eff 𝔸).fx ε).has .nb)
    {γ : (modelD16 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ O, (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
      O.Nonempty :=
  CUnitReg.out_nb equivariantD16 noInventD16 Heap.w1
    (Ref.Graded.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸) hR hR' h).1
    (Graded.CDerOn.unit_std hR hR' h hnb) hp hj

/-- **The example.**  Let `let a = fork[P, Q] c; join a; r` and `c ; r` be typed in the partial
mode, without `eq-effect`.  Where the effect of `c ; r` has `ro`, `det` or `nb`, the unit of
`let a = fork[P, Q] c; join a; r` has it: the thread is hidden.  (The effect of the first has none
of the three: it has a `fork`, so neither `ro` nor `det`, and a `join`, so not `nb`.) -/
theorem Graded.unit_forkJoin_of_der {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {P₀ : CAssnD16 (thrD16 𝔸) Γ}
    (P Q : FmlInD16 (thrD16 𝔸) Γ) (c : CTm9BA (thrD16 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg)
    {ε ε' : (Graded.eff 𝔸).E Γ}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀ ε))
    (h' : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε'))
    {π : Pred} (hπ : ((Graded.eff 𝔸).fx ε').has π) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ :=
  Graded.proof_unit_forkJoin_of_der hR hR' P Q c r h h' hπ

/-- `acquire ℓ; release ℓ; exit ()` is typed at the half of the lock, in each mode. -/
theorem Graded.n1L_der {Ax : CAx9BA (thrD16 𝔸)} (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect)
      (.reg μ n1Ty n1L n1Pre (Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one))) :=
  Graded.proof_n1L_der μ

/-- `exit ()` is typed at the same precondition, with every predicate, in each mode. -/
theorem Graded.n1R_der {Ax : CAx9BA (thrD16 𝔸)} (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ n1Ty n1R n1Pre Fx.one) :=
  Graded.proof_n1R_der μ

/-- `acquire ℓ; release ℓ; exit ()` is valid at the half of the lock. -/
theorem Graded.n1L_valid : CValidReg9BA (n1Ty (𝔸 := 𝔸)) n1L n1Pre :=
  Graded.proof_n1L_valid

/-- `exit ()` is valid at the half of the lock. -/
theorem Graded.n1R_valid : CValidReg9BA (n1Ty (𝔸 := 𝔸)) n1R n1Pre :=
  Graded.proof_n1R_valid

/-- **(N1), the right side.**  `exit ()` has the effect clause of today at each predicate. -/
theorem Graded.n1_eff : CEffReg9BA (effSemD16 𝔸) (n1Ty (𝔸 := 𝔸)) n1R n1Pre Fx.one :=
  Graded.proof_n1_eff

end

end Std

end SSA
