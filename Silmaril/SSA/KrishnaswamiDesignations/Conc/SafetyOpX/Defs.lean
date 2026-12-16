module

public import Silmaril.SSA.KrishnaswamiGuarded.Conc.SafetyOpX.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.AssnLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetyOpX.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

/-- **The specification of an operation**, in the form `op-x`.  The assertions are sets of parts
of the calculus.  `take` and `put` are what the step takes from the world and puts into it, at
each result. -/
structure OpSpec (T : ThrModel I 𝒩) (f : S.EOp) where
  /-- the ghost parameters -/
  G : S.Ty
  /-- the annotations -/
  Ann : Type
  [nomAnn : Nominal 𝔸 Ann]
  /-- the side condition on an annotation -/
  side : Ann → Prop
  /-- what the thread has before -/
  pre : Ann → I.ty (S.esrc f) → I.ty G → Set (LPart 𝔸 W T.Fml)
  /-- what the thread has after, at a result -/
  post : Ann → I.ty (S.esrc f) → I.ty G → I.ty (S.etrg f) → Set (LPart 𝔸 W T.Fml)
  /-- what the step takes from the world, at a result -/
  take : Ann → I.ty (S.esrc f) → I.ty G → I.ty (S.etrg f) → Set (LPart 𝔸 W T.Fml)
  /-- what the step puts into the world, at a result -/
  put : Ann → I.ty (S.esrc f) → I.ty G → I.ty (S.etrg f) → Set (LPart 𝔸 W T.Fml)
  side_smul : ∀ (π : FinPerm 𝔸) a, side a → side (π • a)
  pre_smul : ∀ (π : FinPerm 𝔸) a v g p, p ∈ pre a v g → π • p ∈ pre (π • a) (π • v) (π • g)
  post_smul : ∀ (π : FinPerm 𝔸) a v g x p, p ∈ post a v g x →
    π • p ∈ post (π • a) (π • v) (π • g) (π • x)
  take_smul : ∀ (π : FinPerm 𝔸) a v g x p, p ∈ take a v g x →
    π • p ∈ take (π • a) (π • v) (π • g) (π • x)
  put_smul : ∀ (π : FinPerm 𝔸) a v g x p, p ∈ put a v g x →
    π • p ∈ put (π • a) (π • v) (π • g) (π • x)

namespace OpSpec

variable {T : ThrModel I 𝒩} {f : S.EOp} (sp : OpSpec T f) {Γ : Ctx S}

instance : Nominal 𝔸 sp.Ann := sp.nomAnn

/-- An annotation over `Γ`: an annotation for each environment, equivariantly.  So its names
are names of the environment. -/
structure AnnIn (Γ : Ctx S) where
  /-- the annotation at an environment -/
  «at» : I.env Γ → sp.Ann
  at_smul : ∀ (π : FinPerm 𝔸) (γ : I.env Γ), «at» (π • γ) = π • «at» γ

variable {sp}

/-- `pre[Φ, v, e]` -/
def preAt (a : sp.AnnIn Γ) (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) : CAssn T Γ :=
  ⟨fun γ => sp.pre (a.at γ) (I.val v γ) (I.val e γ), fun π γ p hp => by
    show π • p ∈ sp.pre (a.at (π • γ)) (I.val v (π • γ)) (I.val e (π • γ))
    rw [a.at_smul, I.val_smul, I.val_smul]
    exact sp.pre_smul π _ _ _ p hp⟩

/-- `post[Φ, v, e, x]`, over the context extended by the result. -/
def postAt (a : sp.AnnIn Γ) (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) :
    CAssn T (S.etrg f :: Γ) :=
  ⟨fun γ => sp.post (a.at γ.1) (I.val v γ.1) (I.val e γ.1) γ.2, fun π γ p hp => by
    show π • p ∈ sp.post (a.at (π • γ.1)) (I.val v (π • γ.1)) (I.val e (π • γ.1)) (π • γ.2)
    rw [a.at_smul, I.val_smul, I.val_smul]
    exact sp.post_smul π _ _ _ _ p hp⟩

/-- `take[Φ, v, e, x]`, over the context extended by the result. -/
def takeAt (a : sp.AnnIn Γ) (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) :
    CAssn T (S.etrg f :: Γ) :=
  ⟨fun γ => sp.take (a.at γ.1) (I.val v γ.1) (I.val e γ.1) γ.2, fun π γ p hp => by
    show π • p ∈ sp.take (a.at (π • γ.1)) (I.val v (π • γ.1)) (I.val e (π • γ.1)) (π • γ.2)
    rw [a.at_smul, I.val_smul, I.val_smul]
    exact sp.take_smul π _ _ _ _ p hp⟩

/-- `put[Φ, v, e, x]`, over the context extended by the result. -/
def putAt (a : sp.AnnIn Γ) (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) :
    CAssn T (S.etrg f :: Γ) :=
  ⟨fun γ => sp.put (a.at γ.1) (I.val v γ.1) (I.val e γ.1) γ.2, fun π γ p hp => by
    show π • p ∈ sp.put (a.at (π • γ.1)) (I.val v (π • γ.1)) (I.val e (π • γ.1)) (π • γ.2)
    rw [a.at_smul, I.val_smul, I.val_smul]
    exact sp.put_smul π _ _ _ _ p hp⟩

end OpSpec

/-- An action of today, as an operation: one annotation, the specification lifted to parts with
no token, and nothing taken from the world or put into it. -/
def Spec.lift (T : ThrModel I 𝒩) {f : S.EOp} (sp : Spec I f) : OpSpec T f where
  G := sp.G
  Ann := PUnit
  nomAnn := Nominal.discrete 𝔸 PUnit
  side _ := True
  pre _ v g := liftS (sp.pre v g)
  post _ v g x := liftS (sp.post v g x)
  take _ _ _ _ := {SepAlg.emp}
  put _ _ _ _ := {SepAlg.emp}
  side_smul _ _ _ := trivial
  pre_smul π _ v g q hq := by
    obtain ⟨h1, h2, h3⟩ := hq
    refine ⟨sp.pre_smul π v g _ h1, ?_, h3⟩
    show π • q.1.2 = emp
    rw [h2]
    exact NomSepAlg.smul_emp π
  post_smul π _ v g x q hq := by
    obtain ⟨h1, h2, h3⟩ := hq
    refine ⟨sp.post_smul π v g x _ h1, ?_, h3⟩
    show π • q.1.2 = emp
    rw [h2]
    exact NomSepAlg.smul_emp π
  take_smul π _ _ _ _ p hp := by
    rw [Set.mem_singleton_iff] at hp ⊢
    rw [hp, NomSepAlg.smul_emp (𝔸 := 𝔸)]
  put_smul π _ _ _ _ p hp := by
    rw [Set.mem_singleton_iff] at hp ⊢
    rw [hp, NomSepAlg.smul_emp (𝔸 := 𝔸)]

namespace Spec

variable {T : ThrModel I 𝒩} {f : S.EOp} (sp : Spec I f) {Γ : Ctx S}

/-- The one annotation of an action of today, over any context. -/
def liftAnn : (sp.lift T).AnnIn Γ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

theorem lift_preAt (a : (sp.lift T).AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) : OpSpec.preAt a v e = liftA T (sp.preAt v e) := rfl

theorem lift_postAt (a : (sp.lift T).AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) : OpSpec.postAt a v e = liftA T (sp.postAt v e) := rfl

theorem lift_takeAt (a : (sp.lift T).AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) : OpSpec.takeAt a v e = Assn.emp := rfl

theorem lift_putAt (a : (sp.lift T).AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) : OpSpec.putAt a v e = Assn.emp := rfl

end Spec

namespace SafeRel

variable {T : ThrModel I 𝒩} (R : SafeRel T)

variable {R} in
/-- Validity from a set of parts gives validity from a subset. -/
theorem ValidAt.mono {l : S.LTy} {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A B : Set (LPart 𝔸 W T.Fml)} (h : A ⊆ B) (hv : R.ValidAt Post s c B) :
    R.ValidAt Post s c A :=
  fun ρ hρ => hv ρ (h hρ)

/-- **(op-x)**, for one operation and a specification of it.  For an annotation that has the
side condition, a frame `F` and a rest `F'` over the result: if `F` with what the step takes
gives what it puts and `F'`, and the tree after the operation is valid from `post ∗ F'`, then
the operation is valid from `pre ∗ F`.  The tree after it learns that the result is new, if
`fr`. -/
def OpXAt {f : S.EOp} (sp : OpSpec T f) (fr : Prop) : Prop := ∀ {Γ : Ctx S} {l : S.LTy}
  {Post : PostL T l} (a : sp.AnnIn Γ) (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G)
  {F : CAssn T Γ} {F' : CAssn T (S.etrg f :: Γ)}
  {γ : I.env Γ} {d : I.ty (S.etrg f) → T.Tr (I.lab l)},
  sp.side (a.at γ) →
  FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d →
  (∀ x : I.ty (S.etrg f), (F.wk.star (OpSpec.takeAt a v e)).sat (γ, x) ⊆
    ((OpSpec.putAt a v e).star F').sat (γ, x)) →
  (∀ x : I.ty (S.etrg f), (fr → Disjoint (supp (𝔸 := 𝔸) x) (supp γ)) →
    R.ValidAt Post (supp ((γ, x) : I.env (S.etrg f :: Γ))) (d x)
      (((OpSpec.postAt a v e).star F').sat (γ, x))) →
  R.ValidAt Post (supp γ)
    (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v γ))) d)
    (((OpSpec.preAt a v e).star F).sat γ)

end SafeRel

end Ref

end SSA.Designated
