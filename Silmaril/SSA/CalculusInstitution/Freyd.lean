module

public import Silmaril.SSA.CalculusInstitution.Syntax
public import Silmaril.SSA.CalculusInstitution.Interpretation
public import Silmaril.SSA.Krishnaswami.Lab.Sem.Thms

/-! # Institutions for λ_iter computations, pure values and λ_lab -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution

open CategoryTheory Opposite _root_.SSA Silmaril.Logic.Institution

universe w v u i d

/-- A semantic background shared by the interpretations of different signatures. -/
structure World where
  V : Type u
  [cat : Category.{v} V]
  [cart : CartesianMonoidalCategory V]
  [dist : Distributive V]
  K : IndexedElgotFreyd.{w} V

attribute [instance] World.cat World.cart World.dist

namespace Freyd

/-- A calculus interpreted in each indexed Elgot Freyd category. -/
structure Fragment (L : Language.{1, 0, 0} Sig) where
  Den : (W : World.{w, v, u}) → {S : Sig} → Interp S W.K → L.Judgment S → Type d
  eval : (W : World.{w, v, u}) → {S : Sig} → (I : Interp S W.K) → {j : L.Judgment S} →
    L.Term j → Den W I j

variable {H H' : Type i} (b : H → World.{w, v, u})

/-- A class of backgrounds, with *all* primitive interpretations in each. -/
def interpretations : Sigᵒᵖ ⥤ Type (max i u v w) where
  obj S := (h : H) × Interp S.unop (b h).K
  map f := ↾fun I => ⟨I.1, restrict f.unop I.2⟩
  map_id _ := rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro I
    exact congrArg (Sigma.mk I.1) (restrict_comp g.unop f.unop I.2)

/-- Reindex a family, keeping each instruction and sort interpretation. -/
def inclusion (k : H' → H) : interpretations (b ∘ k) ⟶ interpretations b where
  app _ := ↾fun I => ⟨k I.1, I.2⟩
  naturality _ _ _ := rfl

variable {L : Language.{1, 0, 0} Sig} (F : Fragment.{w, v, u, d} L)

/-- Use discrete categories of actual interpretations. Signature maps act on
base types and both kinds of instructions. -/
def Fragment.inFamily : Semantics L where
  models := interpretations b ⋙ typeToCat
  Den M j := F.Den (b M.as.1) M.as.2 j
  eval M _ a := F.eval (b M.as.1) M.as.2 a

def Fragment.categorical : Semantics L := F.inFamily id

/-- Restriction to a subfamily translates equations identically. -/
def Fragment.reindex (k : H' → H) :
    Inst.CoHom (F.inFamily b).inst (F.inFamily (b ∘ k)).inst :=
  Semantics.comorphism _ _ (fun _ => id)
    (Functor.whiskerRight (inclusion b k) typeToCat) (fun _ _ _ => Iff.rfl)

/-- Computation equality, including iteration at effect `imp`. -/
def iter (ε : Eff) : Fragment.{w, v, u, w} (direct ε) where
  Den W _ I j := W.K.Hom (I.ctx j.1) (I.ty j.2)
  eval _ _ I _ a := I.interp a

/-- Equality in the value category, before applying the pure embedding. -/
def pure : Fragment.{w, v, u, v} (direct .pure) where
  Den _ _ I j := I.ctx j.1 ⟶ I.ty j.2
  eval _ _ I _ a := I.interpP a

/-- For labels the stoup is the result and the label argument extends the input. -/
def lab : Fragment.{w, v, u, w} labels where
  Den _ _ I j := I.LSem (I.ctx j.1) (I.lty j.2.1) j.2.2
  eval _ _ I _ t := I.interpL t

end Freyd

end Silmaril.SSA.CalculusInstitution
