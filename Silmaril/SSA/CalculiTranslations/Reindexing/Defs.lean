module

public import Silmaril.SSA.Krishnaswami.Cat.FreydToIndexed.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Denot.Thms
public import Silmaril.SSA.Krishnaswami.Trans.DSubst.Thms

/-!
# C and D with reindexable iteration

Neel Krishnaswami, `ssa-v2`, `notes/proofs.md` §§3.1 and 5.4.
See `NOTICES/KrishnaswamiSSA`. We adapt his two computation
interpreters to an arbitrary indexed Freyd category with (F5).
His pure interpreter and both translations are unchanged.
-/

@[expose] public section

namespace SSA.CalculiTranslations.Reindexing

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u v w w'

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {S : Sig} {J : IndexedElgotFreyd.{w'} V}

/-- Auxiliary background for using the port's pure interpreter without
assuming an Elgot structure on the computations being interpreted. -/
def valueBackground (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V]
    [Distributive V] : IndexedElgotFreyd.{0} V where
  Hom _ _ := Unit
  reidx _ _ := ()
  pure _ := ()
  bind _ _ := ()
  case _ _ := ()
  abort := ()
  iter _ := ()
  reidx_id _ := rfl
  reidx_comp _ _ _ := rfl
  reidx_pure _ _ := rfl
  pure_bind _ _ := rfl
  bind_pure _ := rfl
  bind_assoc _ _ _ := rfl
  reidx_bind _ _ _ := rfl
  inl_case _ _ := rfl
  inr_case _ _ := rfl
  case_ext _ _ := rfl
  abort_ext _ _ := rfl
  reidx_iter _ _ := rfl
  iter_fix _ := rfl
  iter_bind _ _ := rfl
  iter_codiag _ := rfl
  iter_unif _ _ _ _ := rfl

/-- Supply any base sorts and value maps. Computation symbols are
interpreted separately by `Operations.op`. -/
def values (base : S.Base → V)
    (pop : ∀ p, (S.psrc p).interp base ⟶ (S.ptrg p).interp base) : Interp S (valueBackground V) :=
  ⟨base, pop, fun _ => ()⟩

/-- Use the pure part of `I` for types, variables and pure primitives.
The effectful instructions and feedback live in the independent `K`.
No operation of `J` is used. -/
structure Operations (I : Interp S J) (K : IndexedFreyd.{w} V) where
  op (f : S.EOp) : K.Hom (I.ty (S.esrc f)) (I.ty (S.etrg f))
  loop {Δ A B : V} : K.Hom (Δ ⊗ A) (B ⊕ₒ A) → K.Hom (Δ ⊗ A) B
  /-- (F5) is the only condition on feedback. -/
  pull_loop {Δ' Δ A B : V} (u : Δ' ⟶ Δ) (g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    loop (K.reidx (u ▷ A) g) = K.reidx (u ▷ A) (loop g)

/-- Specialize to the original pair of interpreters. -/
def original (I : Interp S J) : Operations I J.toIndexedFreyd :=
  ⟨I.eop, J.iter, fun u g => (J.reidx_iter u g).symm⟩

/-- Krishnaswami's `hat` on the underlying Freyd category. Preserve
the ambient parameter when taking a feedback edge. -/
def carry (H : Freyd.{w} V) {Δ A B : V} (g : H.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    H.Hom (Δ ⊗ A) (B ⊕ₒ (Δ ⊗ A)) :=
  H.bind g (H.J (Distributive.case (snd (Δ ⊗ A) B ≫ Distributive.inl B (Δ ⊗ A))
    (fst Δ A ▷ A ≫ Distributive.inr B (Δ ⊗ A))))

theorem carry_eq_hat (H : ElgotFreyd.{w} V) {Δ A B : V} (g : H.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    carry H.toFreyd g = H.hat g := rfl

namespace Operations

variable {I : Interp S J} {K : IndexedFreyd.{w} V} (F : Operations I K)

/-- Strict λ_iter semantics. -/
def direct : {ε : Eff} → {Γ : Ctx S} → {A : S.Ty} → Tm S ε Γ A → K.Hom (I.ctx Γ) (I.ty A)
  | _, _, _, .var x => K.pure (I.var x)
  | _, _, _, .pop p a => K.bind (direct a) (K.pure (snd _ _ ≫ I.pop p))
  | _, _, _, .eop f a => K.bind (direct a) (K.reidx (snd _ _) (F.op f))
  | _, _, _, .let_ a b => K.bind (direct a) (direct b)
  | _, _, _, .unit => K.pure (toUnit _)
  | _, _, _, .pair a b =>
      K.bind (direct a) (K.bind (K.reidx (fst _ _) (direct b))
        (K.pure (lift (fst _ _ ≫ snd _ _) (snd _ _))))
  | _, _, _, .letpair a c => K.bind (direct a) (K.reidx (Interp.unpair _ _ _) (direct c))
  | _, _, _, .inl a => K.bind (direct a) (K.pure (snd _ _ ≫ Distributive.inl _ _))
  | _, _, _, .inr a => K.bind (direct a) (K.pure (snd _ _ ≫ Distributive.inr _ _))
  | _, _, _, .case a b c => K.bind (direct a) (K.case (direct b) (direct c))
  | _, _, _, .abort a => K.bind (direct a) K.abort
  | _, _, _, .iter a b => K.bind (direct a) (F.loop (direct b))

/-- Independent λ_lab semantics. Label terms receive one more argument. -/
def control : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P →
    K.Hom (I.ctx (P.ext Γ)) (I.lty L)
  | _, _, _, .stoup => K.pure (snd _ _)
  | _, _, _, .fst t => K.reidx (_ ◁ Distributive.inl _ _) (control t)
  | _, _, _, .snd t => K.reidx (_ ◁ Distributive.inr _ _) (control t)
  | _, _, _, .pair t s => K.case (control t) (control s)
  | _, _, _, .top => K.abort
  | Γ, _, _, .lam (A := A) r => control (Γ := A :: Γ) (P := .reg) r
  | _, _, _, .fix s t => K.bind (F.loop (control t)) (K.reidx (fst _ _ ▷ _) (control s))
  | _, _, _, .app t v => K.reidx (lift (𝟙 _) (I.interpP v)) (control t)
  | _, _, _, .let_ v r => K.reidx (lift (𝟙 _) (I.interpP v)) (control r)
  | _, _, _, .op f v r => K.bind (K.reidx (I.interpP v) (F.op f)) (control r)
  | _, _, _, .letpair v r => K.reidx (lift (𝟙 _) (I.interpP v) ≫ Interp.unpair _ _ _) (control r)
  | _, _, _, .case v r₁ r₂ =>
      K.reidx (lift (𝟙 _) (I.interpP v)) (K.case (control r₁) (control r₂))
  | _, _, _, .abort v => K.reidx (lift (𝟙 _) (I.interpP v)) K.abort
  | _, _, .reg, .slet t u => K.bind (control u) (control t)
  | _, _, .lab M, .slet t u => K.bind (control u) (K.reidx (fst _ (I.lty M) ▷ _) (control t))

end Operations
end SSA.CalculiTranslations.Reindexing
