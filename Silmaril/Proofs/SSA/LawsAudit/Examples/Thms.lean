module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-!
# Examples of concurrent typing

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
before §1 and in §1.5. The fork proof follows his `Std.prog1_der`. See
`NOTICES/KrishnaswamiSSA`. These proofs avoid equality-based effects.
-/

public section

namespace SSA.LawsAudit.Examples.Proofs

open Ref Nom SepAlg SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Ax : CAx (thr 𝔸)} {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "D" => CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect
local notation "V" => Ty.base SBase.val

/-- The exit receives the unknown contents together with the same cell. -/
theorem read (μ : Mode) (l : Var Γ (.base .loc)) :
    D (.reg μ (.arr V (liftA T (pt (.var (.s l)) (.var .z))) Fx.one)
      (.op SEOp.read (.var l) (.app .stoup (.var .z))) (liftA T (ptAny (.var l))) Fx.one) := by
  rw [ptAny_eq_ex, liftA_ex]
  refine CDerOn.exReg (by decide) μ ?_
  refine CDerOn.subEffectReg (by decide) μ (ε := Fx.one.both Fx.one) ?_ ?_
  · refine CDerOn.conseq (by decide) μ
      (CDerOn.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) (by decide) μ (f := SEOp.read) (Γ := V :: Γ)
        (.var (.s l)) (.var .z : Tm sig .pure (V :: Γ) V)
        (F := .emp) (ε := Fx.one) ?_) (entails_of_eq (by rw [read_preAt, star_emp]))
    rw [wk_emp, star_emp, read_postAt]
    refine CDerOn.exit (fun _ h => h) μ (.var .z) (Fx.le_refl _) ?_
    rintro ⟨⟨γ, v⟩, x⟩ _ ⟨⟨he, hp⟩, ht, ho⟩
    change x = (model 𝔸).val (.var .z : Tm sig .pure (V :: Γ) V) (γ, v) at he
    rw [Ref.val_var_z] at he
    subst x
    rw [Ref.val_var_z]
    exact ⟨hp, ht, ho⟩
  · exact Fx.le_iff.mpr fun π hπ => Fx.has_both.mpr ⟨hπ, hπ⟩

/-- A level-zero child writes an arbitrary value into the transferred
cell. The parent's exit recovers the cell and the initial obligations. -/
theorem fork_write_join (μ : Mode) (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ V) :
    let P := (BodyIn.ptAny (𝔸 := 𝔸) l).fml 0
    let Q := (BodyIn.pt (𝔸 := 𝔸) l w).fml 0
    let o := Ref.obsA T Γ ⊤ ∅
    ∃ ε, D (.reg μ (.arr .unit (o.star (liftA T (pt l w))).wk Fx.one)
      (.fork P Q (.op SEOp.write (.pair l w) (.app .stoup .unit))
        (.join (.var .z) (.app .stoup .unit))) (o.star (liftA T (ptAny l))) ε) := by
  intro P Q o
  rw [← fml_ptAny_assn l 0, ← fml_pt_assn l w 0, star_comm o P.assn]
  refine ⟨_, CDerOn.forkObs (fun _ h => h) μ (φ := Fx.one)
    (εc := Fx.detNb.both Fx.one) (ε := Fx.none.both Fx.one)
    (fun _ => thr_precise _) (fun _ => thr_noHeld _) ?_ ?_⟩
  · refine CDerOn.conseq (by decide) μ
      (CDerOn.op (𝓔 := eff 𝔸) (Sg := specs 𝔸) (by decide) μ (f := SEOp.write)
        (.pair l w) .unit (ε := Fx.one)
        (F := Ref.obsA T Γ 0 ∅) ?_)
      (entails_of_eq (by rw [write_preAt, fml_ptAny_assn]; exact star_comm _ _))
    rw [write_postAt, star_comm, ← liftA_wk, ← fml_pt_assn l w 0]
    exact CDerOn.exit (fun _ h => h) μ .unit (Fx.le_refl _) (fun _ _ h => h)
  · refine CDerOn.conseq (by decide) μ
      (CDerOn.joinObs (𝓔 := eff 𝔸) (fun _ h => h) μ (Q := Q.wk) (F := .emp) (m := ⊤) (O := ∅) (ε := Fx.one)
        ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
      (entails_of_eq (by rw [star_emp]; exact star_comm _ _))
    rw [star_emp]
    exact CDerOn.exit (fun _ h => h) μ .unit (Fx.le_refl _) (fun _ _ h => h)

/-- Read-only and deterministic grades exclude reachable thread nodes.
The other arm of a known injection may contain *any* thread syntax,
even under total typing at the inhabited empty-part assertion. -/
theorem dead_arm (μ : Mode) (s : CTm T (.unit :: Γ) (.arr .unit) .reg) :
    D (.reg μ (.arr .unit .emp Fx.one)
      (.case (.inl .unit) (.app .stoup .unit) s) .emp Fx.one) := by
  refine CDerOn.subEffectReg (by decide) μ (ε := Fx.one.both Fx.one) ?_
    (Fx.le_iff.mpr fun π hπ => Fx.has_both.mpr ⟨hπ, hπ⟩)
  refine CDerOn.case (𝓔 := eff 𝔸) (by decide) μ (ε := Fx.one) (ε' := Fx.one) ?_ ?_
  · exact CDerOn.exit (fun _ h => h) μ .unit (Fx.le_refl _) (fun _ _ h => h.1)
  · refine CDerOn.conseq (by decide) μ (CDerOn.bot (by decide) μ) ?_
    rintro ⟨γ, x⟩ z ⟨_, h⟩
    change (thr 𝔸).parts.val (.inl .unit : Tm sig .pure Γ (.sum .unit .unit)) γ = .inr x at h
    rw [Model.val] at h
    cases h

end SSA.LawsAudit.Examples.Proofs
