module

public import Silmaril.SSA.IndexedConcurrent.Thms

/-!
# Checks on repeated types, independent stoups and contract interpretation

The third switch arm forks a child and joins it. The other arms just
return. Equality of the two trees here does not assert fork safety.
The projection examples prove full source equations at a given stoup.
-/

@[expose] public section

namespace SSA.Indexed.AnnotatedExamples

open Ref Silmaril.SSA.SeparationInstitution
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

abbrev form {n : Nat} : Form .indexed n := .indexed (.inl rfl)

abbrev units : Fin 3 → S.Ty := fun _ => .unit

def returnUnit (T : ThrModel I) (Γ : Ctx S) : CControl .indexed T Γ (.arr .unit) .reg :=
  .app .stoup (.tuple form Fin.elim0 (fun i => i.elim0))

def forkJoin (P Q : FmlIn T Γ) : CControl .indexed T Γ (.arr .unit) .reg :=
  .fork P Q (returnUnit T Γ) (.join (.var .z) (returnUnit T _))

def forkArm (P Q : FmlIn T (.unit :: Γ)) (i : Fin 3) :
    CControl .indexed T (units i :: Γ) (.arr .unit) .reg :=
  if i = 2 then forkJoin P Q else returnUnit T _

theorem third_forks (P Q : FmlIn T (.unit :: Γ)) (v : Expr .indexed S .pure Γ .unit) (γ : I.env Γ) :
    (CControl.cases form units (.tag form units 2 v) (forkArm P Q)).den γ =
      (forkJoin P Q).den (γ, I.val v.expand γ) :=
  CControl.den_cases form units _ (forkArm P Q) 2 γ _ (val_tag form units 2 v γ)

theorem first_returns (P Q : FmlIn T (.unit :: Γ)) (v : Expr .indexed S .pure Γ .unit) (γ : I.env Γ) :
    (CControl.cases form units (.tag form units 0 v) (forkArm P Q)).den γ =
      (returnUnit T (.unit :: Γ)).den (γ, I.val v.expand γ) :=
  CControl.den_cases form units _ (forkArm P Q) 0 γ _ (val_tag form units 0 v γ)

example (P Q : FmlIn T Γ) (θ : CControl .indexed T Γ l (.lab (.arr .unit))) :
    (forkJoin P Q).ssubst θ =
      .fork P Q (returnUnit T Γ) (.join (.var .z) ((returnUnit T _).ssubst θ.wk)) := rfl

example {a b : S.Ty} (x : RControl .indexed I Γ (.arr a) .reg) (y : RControl .indexed I Γ (.arr b) .reg)
    (r : RControl .indexed I (b :: a :: Γ) l .reg) (θ : RControl .indexed I Γ .top (.lab l)) :
    (RControl.par x y r).ssubst θ = .par x y (r.ssubst θ.wk.wk) := rfl

/-- Projection from three labels with equal types, for either equation flag. -/
theorem concurrent_projection (E : CEffAlg T) (eqs : Bool → EqSem T) (Es : EffSem I) (b : Bool)
    (he : I.mach.Equivariant) (hw : NomSepAlg.W1 𝔸 W) (L : LTyR T.parts Γ l) :
    (CJudgment.eqLab (𝓔 := E) b L .stoup
      (.get form (fun _ : Fin 3 => l) 2 (.tuple form (fun _ => l) (fun _ => .stoup))) L).Sem eqs Es :=
  (CJudgment.eqLab_iff_of_den E he hw eqs Es b L _ _ L
    (CControl.get_tuple form (fun _ : Fin 3 => l) (fun _ => .stoup) 2).symm).mpr (CValidLab.stoup L)

theorem refined_projection (E : EffAlg I) (P : Assn I (.unit :: Γ)) :
    (RJudgment.eqLab (𝓔 := E) (.arr .unit P Fx.none) .stoup
      (.get form (fun _ : Fin 3 => .arr .unit) 1 (.tuple form (fun _ => .arr .unit) (fun _ => .stoup)))
      (.arr .unit P Fx.none)).Holds :=
  (RJudgment.eqLab_iff_of_den E _ _ _ _
    (RControl.get_tuple form (fun _ : Fin 3 => .arr .unit) (fun _ => .stoup) 1).symm).mpr
      (ValidLab.stoup .part (.arr .unit P Fx.none))

/-- Only the listed binary rules are used in this source derivation. -/
example (E : CEffAlg T) (Sg : Specs I) (Ax : CAx T) (R : CRule → Prop) (m : Mode) (L : LTyR T.parts Γ l)
    (ht : R .top) (hp : R .pair) (hs : R .stoup) (hl : R .fst) (hr : R .snd) :
    CDerOn Sg E Ax R (CJudgment.lab m L
      (.get form (fun _ : Fin 3 => l) 2 (.tuple form (fun _ => l) (fun _ => .stoup))) L).expand :=
  CJudgment.der_get hl hr form (fun _ : Fin 3 => l) _ (fun _ => L)
    (CJudgment.der_tuple ht hp form _ _ _ (fun _ => CDerOn.stoup hs m)) 2

/-- Raw singleton wrappers remain distinguishable even at an atomic label. -/
example : let t : RControl .indexed I Γ l (.lab l) := .stoup
    let u := RControl.tuple form (fun _ : Fin 1 => l) (fun _ => t)
    t ≠ u ∧ t.expand = u.expand :=
  ⟨(fun h => by cases h), rfl⟩

end SSA.Indexed.AnnotatedExamples
