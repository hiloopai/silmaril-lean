module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive

/-! # The cofactor compiler decodes natively -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.BoolProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm TypedSubst)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
  {Δ : BoundCtx (Ty α) n} {A : Ty α}
set_option backward.isDefEq.respectTransparency false

omit [HasEff Φ ε] in
theorem litSubst_typed : ∀ {h : Nat} (σ : Fin h → Bool),
    TypedSubst (Φ := Φ) (Γ := Γ₀) (boolCtx Δ h) Δ (litSubst σ)
  | 0, _ => fun _ => .bv
  | _ + 1, σ => Fin.cases (lit_typed (σ 0)) (litSubst_typed (fun j => σ j.succ))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem inst_up_lit {h : Nat} (σ : Fin h → Bool) (b : Bool) (w : Tm Empty Φ (n + h + 1)) :
    Tm.instantiate (w.bsubst (Tm.upSub (litSubst σ))) (lit b) =
      w.bsubst (litSubst (Fin.cons b σ)) := by
  rw [Tm.instantiate, Tm.bsubst_comp]
  apply Tm.bsubst_congr
  intro i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [Fin.cases_succ, Tm.upSub_succ, Tm.lift, Tm.bsubst_rename]
  exact (Tm.bsubst_congr (fun _ => rfl) _).trans (Tm.bsubst_id _)

omit [HasEff Φ ε] in
theorem aexpr_typed {h : Nat} : (a : AExpr Δ h A) →
    HasType Φ Γ₀ (boolCtx Δ h) (a.term (Φ := Φ)) A
  | .sym v => (symbol_typed v).rename ⟨fun j => ⟨j + h, by omega⟩, fun j => boolCtx_skip Δ h j⟩
  | .sel j l r =>
    have hv : HasType Φ Γ₀ (boolCtx Δ h) (.bv (keySlot j)) boolTy :=
      boolCtx_keySlot Δ j ▸ HasType.bv
    .case hv (aexpr_typed l).lift (aexpr_typed r).lift

/-- An argument expression grounds natively under a literal history. -/
theorem aexpr_ground {h : Nat} (σ : Fin h → Bool) : (a : AExpr Δ h A) →
    Equiv pe Γ₀ Δ ((a.term (Φ := Φ)).bsubst (litSubst σ)) (a.ground σ).term A
  | .sym v => by
    change Equiv pe Γ₀ Δ ((liftK h v.term).bsubst (litSubst σ)) v.term A
    rw [liftK_bsubst _ _ (litSubst_skip σ)]
    exact .refl (symbol_typed v)
  | .sel j l r => by
    have hl := aexpr_ground σ l
    have hr := aexpr_ground σ r
    change Equiv pe Γ₀ Δ (.case ((Tm.bv (keySlot j)).bsubst (litSubst σ))
      ((l.term (Φ := Φ)).lift.bsubst (Tm.upSub (litSubst σ)))
      ((r.term (Φ := Φ)).lift.bsubst (Tm.upSub (litSubst σ)))) _ A
    rw [Tm.bsubst_lift, Tm.bsubst_lift, Tm.bsubst_bv, litSubst_keySlot]
    refine (Equiv.case (.refl (lit_typed (σ j))) (Equiv.lift hl) (Equiv.lift hr)).trans ?_
    refine (case_lit (σ j) hl.hasType.2 hr.hasType.2).trans ?_
    simp only [AExpr.ground]
    split <;> exact .refl (symbol_typed _)

omit [HasEff Φ ε] in
theorem aprog_typed [HasEff Φ ε] : {h : Nat} → (P : AProg Φ pe Δ A h) →
    HasType Φ Γ₀ (boolCtx Δ h) P.term A
  | h, .leaf v => v.derivation.toHasType.rename
      ⟨fun j => ⟨j + h, by omega⟩, fun j => boolCtx_skip Δ h j⟩
  | _, .query f _ htrg arg c =>
    .let₁ (htrg ▸ HasType.op (f := f) (aexpr_typed arg)) (aprog_typed c)
  | _, .branch j l r =>
    have hv : HasType Φ Γ₀ (boolCtx Δ _) (.bv (keySlot j)) boolTy :=
      boolCtx_keySlot Δ j ▸ HasType.bv
    .case hv (aprog_typed l).lift (aprog_typed r).lift

/-- The decode equation: a program under a literal history natively equals
the fixed-key tree it compiles to. -/
theorem decode {k : Nat} (ops : Fin k → Φ)
    (args : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (ops i)))
    (idx : (f : Φ) → Symbol Δ (instrSrc (τ := Ty α) f) → Fin k) :
    {h : Nat} → (σ : Fin h → Bool) → (P : AProg Φ pe Δ A h) → P.Covered ops args idx σ →
      AbortEquiv pe Γ₀ Δ (P.term.bsubst (litSubst σ)) (leafRaw ops args (P.compile idx σ)) A
  | h, σ, .leaf v, _ => by
    change AbortEquiv pe Γ₀ Δ ((liftK h v.term).bsubst (litSubst σ)) v.term A
    rw [liftK_bsubst _ _ (litSubst_skip σ)]
    exact Refinement.refl v.derivation.toHasType
  | h, σ, .query f hf htrg arg c, cov => by
    have hv := symbol_typed (Φ := Φ) (arg.ground σ)
    have hq : HasType Φ Γ₀ Δ (.op f (arg.ground σ).term) boolTy := htrg ▸ HasType.op hv
    have pq : Pure pe (.op f (arg.ground σ).term : Tm Empty Φ n) := .op hf (symbol_pure _)
    have hC : HasType Φ Γ₀ (Δ.snoc boolTy) (c.term.bsubst (Tm.upSub (litSubst σ))) A :=
      (aprog_typed c).bsubst ((litSubst_typed σ).up boolTy)
    have harg : Equiv pe Γ₀ Δ ((arg.term (Φ := Φ)).bsubst (litSubst σ)) (arg.ground σ).term _ :=
      aexpr_ground σ arg
    have hC' : HasType Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) f))
        (c.term.bsubst (Tm.upSub (litSubst σ))) A := htrg ▸ hC
    have step := (Refinement.let₁ (Refinement.op (.equiv harg)) (Refinement.refl hC')).trans
      (let_expand hq pq hC)
    rw [inst_up_lit, inst_up_lit] at step
    have left := decode ops args idx (Fin.cons true σ) c (cov.2 true)
    have right := decode ops args idx (Fin.cons false σ) c (cov.2 false)
    refine step.trans ?_
    change AbortEquiv pe Γ₀ Δ _ (.case (queryTerm ops args (idx f (arg.ground σ)))
      (leafRaw ops args (c.compile idx (Fin.cons true σ))).lift
      (leafRaw ops args (c.compile idx (Fin.cons false σ))).lift) A
    rw [cov.1]
    exact .case (Refinement.refl hq) (MixedProofs.abortEquiv_lift_at left)
      (MixedProofs.abortEquiv_lift_at right)
  | h, σ, .branch j l r, cov => by
    have hl := (aprog_typed l).bsubst (litSubst_typed σ)
    have hr := (aprog_typed r).bsubst (litSubst_typed σ)
    change AbortEquiv pe Γ₀ Δ (.case ((Tm.bv (keySlot j)).bsubst (litSubst σ))
      (l.term.lift.bsubst (Tm.upSub (litSubst σ))) (r.term.lift.bsubst (Tm.upSub (litSubst σ))))
      (leafRaw ops args (if σ j then l.compile idx σ else r.compile idx σ)) A
    rw [Tm.bsubst_lift, Tm.bsubst_lift, Tm.bsubst_bv, litSubst_keySlot]
    refine (Refinement.equiv (case_lit (σ j) hl hr)).trans ?_
    simp only [AProg.Covered] at cov
    split
    · next hj => simp only [hj, ite_true] at cov ⊢; exact decode ops args idx σ l cov
    · next hj => simp only [hj] at cov ⊢; exact decode ops args idx σ r cov

/-- At the empty history, a covered program natively replays to its
compiled fixed-key tree. -/
theorem replay {k : Nat} (ops : Fin k → Φ)
    (args : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (ops i)))
    (idx : (f : Φ) → Symbol Δ (instrSrc (τ := Ty α) f) → Fin k) (P : AProg Φ pe Δ A 0)
    (cov : P.Covered ops args idx Fin.elim0) :
    AbortEquiv pe Γ₀ Δ P.term (leafRaw ops args (P.compile idx Fin.elim0)) A := by
  have := decode ops args idx Fin.elim0 P cov
  rwa [show (litSubst (n := n) (Φ := Φ) (k := 0) Fin.elim0) = Tm.bv from rfl, Tm.bsubst_id] at this

/-- End to end for the surface grammar. -/
theorem surface_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ) {k : Nat}
    (ops : Fin k → Φ) (hf : ∀ i, IsPure pe (ops i))
    (htrg : ∀ i, instrTrg (τ := Ty α) (ops i) = boolTy)
    (args : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (ops i)))
    (hkey : Function.Injective fun i =>
      (ops i, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (args i)).eval (codeEnv hΔ))))
    (idx : (f : Φ) → Symbol Δ (instrSrc (τ := Ty α) f) → Fin k) (P Q : AProg Φ pe Δ A 0)
    (hP : P.Covered ops args idx Fin.elim0) (hQ : Q.Covered ops args idx Fin.elim0)
    (d : Derivation Φ Γ₀ Δ P.term A) (e : Derivation Φ Γ₀ Δ Q.term A) :
    AbortEquiv pe Γ₀ Δ P.term Q.term A ↔ ValidAt pe d e :=
  replay_iff hps hΔ ops hf htrg args hkey _ _ d e (replay ops args idx P hP)
    (replay ops args idx Q hQ)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.BoolProofs
