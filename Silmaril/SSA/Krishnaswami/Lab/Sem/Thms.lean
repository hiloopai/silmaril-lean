module

public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Syntax.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Sem.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# λ_lab: interpretation in an indexed Elgot Freyd category (proofs.md §3.1)

A label term `Γ | k : L ⊢ t : M` denotes a computation in `K(Γ × |M|; |L|)`, and a region
`Γ | k : L ⊢ r : R` denotes one in `K(Γ; |L|)`.  Note the reversal: the stoup type is the
*result*, and the type of the label term is an *argument*.
-/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Interp

variable {S : Sig} {K : IndexedElgotFreyd.{w} V} (I : Interp S K)

/-- The object denoted by the erasure of a label type. -/
abbrev lty (L : S.LTy) : V := I.ty L.erase

/-- Where a term of computation type `P` in context `X` with stoup object `l` takes its
denotation: `K(X × |M|; l)` for a label type `M`, and `K(X; l)` for `R`. -/
@[reducible]
def LSem (X l : V) : S.CTy → Type w
  | .lab M => K.Hom (X ⊗ I.lty M) l
  | .reg => K.Hom X l

/-- Reindex a denotation along a map of contexts. -/
@[reducible]
def lreidx {X' X l : V} (u : X' ⟶ X) : (P : S.CTy) → I.LSem X l P → I.LSem X' l P
  | .lab M, t => K.reidx (u ▷ I.lty M) t
  | .reg, r => K.reidx u r

/-- Sequencing with a label term: the denotation of a stoup let, and of a substitution for the
stoup.  `u` runs first, and its result selects a block of `t`. -/
@[reducible]
def sbind {X m l : V} : (P : S.CTy) → I.LSem X m P → K.Hom (X ⊗ m) l → I.LSem X l P
  | .lab M, s, t => K.bind s (K.reidx (fst X (I.lty M) ▷ m) t)
  | .reg, r, t => K.bind r t

/-- `⟦t⟧` and `⟦r⟧`: the denotation of a label term or region. -/
def interpL : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → LTm S Γ L P →
    I.LSem (I.ctx Γ) (I.lty L) P
  | _, _, _, .stoup => K.pure (snd _ _)
  | _, _, _, .fst t => K.reidx (_ ◁ Distributive.inl _ _) (interpL t)
  | _, _, _, .snd t => K.reidx (_ ◁ Distributive.inr _ _) (interpL t)
  | _, _, _, .pair t s => K.case (interpL t) (interpL s)
  | _, _, _, .top => K.abort
  | Γ, _, _, .lam (A := A) r => interpL (Γ := A :: Γ) (P := .reg) r
  | _, _, _, .fix s t => K.bind (K.iter (interpL t)) (K.reidx (fst _ _ ▷ _) (interpL s))
  | _, _, _, .app t v => K.reidx (lift (𝟙 _) (I.interpP v)) (interpL t)
  | _, _, _, .let_ v r => K.reidx (lift (𝟙 _) (I.interpP v)) (interpL r)
  | _, _, _, .op f v r => K.bind (K.reidx (I.interpP v) (I.eop f)) (interpL r)
  | _, _, _, .letpair v r => K.reidx (lift (𝟙 _) (I.interpP v) ≫ unpair _ _ _) (interpL r)
  | _, _, _, .case v r₁ r₂ =>
      K.reidx (lift (𝟙 _) (I.interpP v)) (K.case (interpL r₁) (interpL r₂))
  | _, _, _, .abort v => K.reidx (lift (𝟙 _) (I.interpP v)) K.abort
  | _, _, P, .slet t u => I.sbind P (interpL u) (interpL t)

end Interp

end SSA
