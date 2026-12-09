module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFam.Valid

/-! # Proofs: two pure generators `f g : Three → Three`

In the family model `tt`, `fam j (v)` runs to `pure (val (tt j v))`, with the
tables of `f` and `g` chosen independently.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFamExample

open LocallyNameless (Refinement HasType)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open PreProd (PrSig)
open PreEnum (ETy)
open PreEnum.ETy
open PreFam (FSig FamTables famTheory famModel frun FEff)
open PreProdProofs (mem_oeval oeval_error)
open MixedProofs (mem_pending mem_pure)
open PreFamProofs (tag_eval_disc frun_lit toIdx_val)
open PreEnumExample (Three c₀ c₁ c₂ T3)
open PreGenExample (Lv N)

set_option backward.isDefEq.respectTransparency false

local notation "Q" => Ordered.caseTheory (famTheory (G := Empty) (gsrc := fun e => e.elim)
  (gtrg := fun e => e.elim) (K := Unit) (P := fun _ => Lv) (src := fun _ => N)
  (trg := fun _ => T3) (J := Two) (din := fun _ => Three) (dout := fun _ => Three))
local notation "Ref" => Refinement FEff.pure Γ₀ Q Δ₂

/-- `x ↦ input 0` and `y ↦ v`. -/
abbrev ρv (v : CVal Unit Sig T3) : BoundEnv (CVal Unit Sig) Δ₂ :=
  Isotope.Semantics.BoundEnv.snoc (Isotope.Semantics.BoundEnv.snoc
    (fun i => i.elim0 : BoundEnv (CVal Unit Sig) (BoundCtx.nil : BoundCtx (Ty Unit) 0))
    (show CVal Unit Sig N from (Code.input 0 : Code Sig))) v

theorem val_inj {p q : Three.Idx} (h : (val p : CVal Unit Sig T3) = val q) : p = q := by
  have := congrArg (Three.toIdx (D := fun _ : Unit => Code Sig)) h
  rwa [toIdx_val, toIdx_val] at this

theorem frun_fAt (tt : FamTables Two (fun _ => Three) (fun _ => Three)) (p : Three.Idx)
    (ρ : BoundEnv (CVal Unit Sig) Δ₂) : frun tt (dFAt p) ρ = pure (val (tt jf p)) := by
  change (frun tt (litDerivation p) ρ >>=
    Isotope.Semantics.InstructionModel.eval (famModel tt) fOp) = _
  rw [show frun tt (litDerivation (Φ := Sig) (Δ := Δ₂) p) ρ = pure (val p) from frun_lit tt ρ p,
    pure_bind, tag_eval_disc, toIdx_val]

theorem frun_gAt (tt : FamTables Two (fun _ => Three) (fun _ => Three)) (p : Three.Idx)
    (ρ : BoundEnv (CVal Unit Sig) Δ₂) : frun tt (dGAt p) ρ = pure (val (tt jg p)) := by
  change (frun tt (litDerivation p) ρ >>=
    Isotope.Semantics.InstructionModel.eval (famModel tt) gOp) = _
  rw [show frun tt (litDerivation (Φ := Sig) (Δ := Δ₂) p) ρ = pure (val p) from frun_lit tt ρ p,
    pure_bind, tag_eval_disc, toIdx_val]

/-- **The two generators may answer differently at the same literal.** -/
theorem fAt_gAt_sep_proof : ¬ Ref (fAt c₀) (gAt c₀) T3 ∧ ¬ Ref (gAt c₀) (fAt c₀) T3 := by
  constructor
  · intro h
    have hm := PreFam.frun_le_of_refinement ttSep (dFAt c₀) (dGAt c₀) h (ρv (val c₀))
    rw [frun_fAt, frun_gAt] at hm
    cases val_inj (Except.ok.inj (mem_pure.mp (hm (mem_pure.mpr ⟨rfl, rfl⟩))).1)
  · intro h
    have hm := PreFam.frun_le_of_refinement ttSep (dGAt c₀) (dFAt c₀) h (ρv (val c₀))
    rw [frun_fAt, frun_gAt] at hm
    cases val_inj (Except.ok.inj (mem_pure.mp (hm (mem_pure.mpr ⟨rfl, rfl⟩))).1)

theorem frun_fg (tt : FamTables Two (fun _ => Three) (fun _ => Three))
    (ρ : BoundEnv (CVal Unit Sig) Δ₂) :
    frun tt dFG ρ = pure (val (tt jf (tt jg (Three.toIdx (ρ 0))))) := by
  simp only [frun, LocallyNameless.Derivation.denote, pure_bind, tag_eval_disc, toIdx_val]

theorem frun_gf (tt : FamTables Two (fun _ => Three) (fun _ => Three))
    (ρ : BoundEnv (CVal Unit Sig) Δ₂) :
    frun tt dGF ρ = pure (val (tt jg (tt jf (Three.toIdx (ρ 0))))) := by
  simp only [frun, LocallyNameless.Derivation.denote, pure_bind, tag_eval_disc, toIdx_val]

/-- **Composition order matters**: `f(g(y))` and `g(f(y))` are separated. -/
theorem fg_gf_sep_proof : ¬ Ref fg gf T3 ∧ ¬ Ref gf fg T3 := by
  constructor
  · intro h
    have hm := PreFam.frun_le_of_refinement ttConst dFG dGF h (ρv (val c₀))
    rw [frun_fg, frun_gf] at hm
    cases val_inj (Except.ok.inj (mem_pure.mp (hm (mem_pure.mpr ⟨rfl, rfl⟩))).1)
  · intro h
    have hm := PreFam.frun_le_of_refinement ttConst dGF dFG h (ρv (val c₀))
    rw [frun_fg, frun_gf] at hm
    cases val_inj (Except.ok.inj (mem_pure.mp (hm (mem_pure.mpr ⟨rfl, rfl⟩))).1)

theorem frun_twiceFG (tt : FamTables Two (fun _ => Three) (fun _ => Three))
    (ρ : BoundEnv (CVal Unit Sig) Δ₂) :
    frun tt dTwiceFG ρ = pure (val (tt jf (tt jg (Three.toIdx (ρ 0)))),
      val (tt jf (tt jg (Three.toIdx (ρ 0))))) := by
  simp only [frun, LocallyNameless.Derivation.denote, pure_bind, tag_eval_disc, toIdx_val]
  rfl

theorem frun_dupFG (tt : FamTables Two (fun _ => Three) (fun _ => Three))
    (ρ : BoundEnv (CVal Unit Sig) Δ₂) :
    frun tt dDupFG ρ = pure (val (tt jf (tt jg (Three.toIdx (ρ 0)))),
      val (tt jf (tt jg (Three.toIdx (ρ 0))))) := by
  simp only [frun, LocallyNameless.Derivation.denote, pure_bind, tag_eval_disc, toIdx_val]
  rfl

theorem twiceFG_dupFG_proof :
    Ref twiceFG dupFG (.product T3 T3) ∧ Ref dupFG twiceFG (.product T3 T3) :=
  ⟨PreFam.refine_of_frun dTwiceFG dDupFG (fun tt ρ => by rw [frun_twiceFG, frun_dupFG]),
    PreFam.refine_of_frun dDupFG dTwiceFG (fun tt ρ => by rw [frun_twiceFG, frun_dupFG])⟩

theorem frun_call (tt : FamTables Two (fun _ => Three) (fun _ => Three)) (l : Lv)
    (v : CVal Unit Sig T3) :
    frun tt (dCallL l) (ρv v) = Isotope.Semantics.InstructionModel.eval
      (PreProd.ocodeModel (G := Empty) (gsrc := fun e => e.elim) (gtrg := fun e => e.elim)
        (K := Unit ⊕ Two.Idx) (P := PreFam.FP Two (fun _ => Lv))
        (src := PreFam.fsrc (fun _ => Three) (fun _ => N))
        (trg := PreFam.ftrg (fun _ => Three) (fun _ => T3))) (FSig.eprim () l : Sig)
        (Code.input 0 : Code Sig) := by
  change (pure _ >>= Isotope.Semantics.InstructionModel.eval (famModel tt)
    (FSig.eprim () l : Sig)) = _
  rw [pure_bind]
  rfl

/-- The pending request of `l(x)` survives `f(g(l(x)))`. -/
theorem fgEff_tag (tt : FamTables Two (fun _ => Three) (fun _ => Three)) (l : Lv)
    (v : CVal Unit Sig T3) :
    (Except.error ⟨(FSig.eprim () l : Sig), (Code.input 0 : Code Sig)⟩,
      (1 : FreeMonoid (CEvent Unit Sig))) ∈ Tagged.outcomes (frun tt (dFGEff l) (ρv v)) := by
  change _ ∈ Tagged.outcomes ((frun tt (dCallL l) (ρv v) >>=
    Isotope.Semantics.InstructionModel.eval (famModel tt) gOp) >>=
    Isotope.Semantics.InstructionModel.eval (famModel tt) fOp)
  refine Tagged.mem_bind.mpr (.inl ⟨_, rfl, Tagged.mem_bind.mpr (.inl ⟨_, rfl, ?_⟩)⟩)
  rw [frun_call]
  exact mem_oeval.mpr ⟨l, le_rfl, mem_pending.mpr (.inl ⟨rfl, rfl⟩)⟩

/-- **The effectful argument is not dropped**: `f(g(l(x)))` is not below `f(c₀)`. -/
theorem fgEff_not_fAt_proof (l : Lv) : ¬ Ref (fgEff l) (fAt c₀) T3 := by
  intro h
  have hm := PreFam.frun_le_of_refinement ttConst (dFGEff l) (dFAt c₀) h (ρv (val c₀))
    (fgEff_tag ttConst l (val c₀))
  rw [frun_fAt] at hm
  cases (mem_pure.mp hm).1

/-- Requests of the inner argument: an outcome at the empty log is a pending tag
of a primitive below `l'`. -/
theorem fgEff_one {tt : FamTables Two (fun _ => Three) (fun _ => Three)} {l' : Lv}
    {r : Except (CCall Unit Sig) (CVal Unit Sig T3)}
    (hm : (r, (1 : FreeMonoid (CEvent Unit Sig))) ∈
      Tagged.outcomes (frun tt (dFGEff l') (ρv (val c₀)))) :
    ∃ c, r = .error c ∧ ∃ p, Lv.leb p l' = true ∧
      c = ⟨(FSig.eprim () p : Sig), (Code.input 0 : Code Sig)⟩ := by
  change _ ∈ Tagged.outcomes ((frun tt (dCallL l') (ρv (val c₀)) >>=
    Isotope.Semantics.InstructionModel.eval (famModel tt) gOp) >>=
    Isotope.Semantics.InstructionModel.eval (famModel tt) fOp) at hm
  rw [Tagged.mem_bind] at hm
  rcases hm with ⟨c, rfl, hm⟩ | ⟨y, u, v, hy, hv, huv⟩
  · rw [Tagged.mem_bind, frun_call] at hm
    rcases hm with ⟨c', hc', hm⟩ | ⟨z, u', v', hz, hv', huv'⟩
    · obtain rfl := (Except.error.inj hc').symm
      obtain ⟨_, p, hp, hcall⟩ := oeval_error hm
      exact ⟨c', rfl, p, hp, hcall⟩
    · cases (mem_pure.mp hv').1
  · obtain ⟨-, rfl⟩ := mem_pure.mp hv
    rw [mul_one] at huv
    subst huv
    rw [Tagged.mem_bind, frun_call] at hy
    rcases hy with ⟨c, hc, _⟩ | ⟨z, u', v', hz, hv', huv'⟩
    · cases hc
    · obtain ⟨-, rfl⟩ := mem_pure.mp hv'
      rw [mul_one] at huv'
      subst huv'
      obtain ⟨p, _, hp⟩ := mem_oeval.mp hz
      rcases mem_pending.mp hp with ⟨hc, _⟩ | ⟨_, _, h1⟩
      · cases hc
      · have := congrArg FreeMonoid.toList h1
        simp at this

/-- Nor is `f(c₀)` below `f(g(l(x)))`. -/
theorem fAt_not_fgEff_proof (l : Lv) : ¬ Ref (fAt c₀) (fgEff l) T3 := by
  intro h
  have hm := PreFam.frun_le_of_refinement ttConst (dFAt c₀) (dFGEff l) h (ρv (val c₀))
    (by rw [frun_fAt]; exact mem_pure.mpr ⟨rfl, rfl⟩)
  obtain ⟨c, hc, -⟩ := fgEff_one hm
  cases hc

/-- `f(g(l(x))) ⊑ f(g(l'(x)))` forces `l ≤ l'`. -/
theorem fgEff_le_proof {l l' : Lv} (h : Ref (fgEff l) (fgEff l') T3) : Lv.leb l l' = true := by
  have hm := PreFam.frun_le_of_refinement ttConst (dFGEff l) (dFGEff l') h (ρv (val c₀))
    (fgEff_tag ttConst l (val c₀))
  obtain ⟨c, hc, p, hp, rfl⟩ := fgEff_one hm
  obtain ⟨hf, -⟩ := CCall.mk.inj (Except.error.inj hc)
  obtain ⟨-, hlp⟩ := PrSig.prim.inj hf
  obtain rfl := eq_of_heq hlp
  exact hp

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFamExample
