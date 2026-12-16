module

public import Silmaril.SSA.HeapTypicality.Blocks.Thms

/-!
# Terms with fixed preconditions and refined exits

Use Neel Krishnaswami's derivations, including their entailment oracle,
to construct the quotient. Its equality makes no reference to outcomes.
-/

@[expose] public section

namespace SSA.HeapTypicality.Terms

open Nom SepAlg Ref SSA.Std Silmaril.SSA.AssertionCompleteness

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  (L : LTyR (model N) Γ l) (P : Assn (model N) Γ)

/-- A boundary at which the term is derivably equal to itself. In particular
every derivably partially typed real region is admitted by `Der.reflReg`. -/
structure Region where
  term : Reg sig Γ l
  cert : Der (specs N) (effects N) (.eqReg L (realize (model N) term) (realize (model N) term) P)

instance regionEq : Setoid (Region L P) where
  r a b := Der (specs N) (effects N)
    (.eqReg L (realize (model N) a.term) (realize (model N) b.term) P)
  iseqv := ⟨Region.cert, Der.symmReg, Der.transReg⟩

abbrev Regions := Quotient (regionEq L P)

variable (M : LTyR (model N) Γ k)

structure Label where
  term : LTm sig Γ l (.lab k)
  cert : Der (specs N) (effects N) (.eqLab L (realize (model N) term) (realize (model N) term) M)

instance labelEq : Setoid (Label L M) where
  r a b := Der (specs N) (effects N)
    (.eqLab L (realize (model N) a.term) (realize (model N) b.term) M)
  iseqv := ⟨Label.cert, Der.symmLab, Der.transLab⟩

abbrev Labels := Quotient (labelEq L M)

variable {L P M}

/-- Bind a region's exits to a label. Independent of both representatives. -/
def bind : Labels L M → Regions M P → Regions L P :=
  Quotient.map₂ (fun t r => ⟨.slet t.term r.term, .congSletReg t.cert r.cert⟩)
    (fun _ _ h _ _ h' => Der.congSletReg h h')

/-- Restrict a class to a stronger precondition. -/
def restrict {Q : Assn (model N) Γ} (h : Q.Entails P) : Regions L P → Regions L Q :=
  Quotient.map (fun r => ⟨r.term, .conseqEq r.cert h⟩) (fun _ _ e => Der.conseqEq e h)

/-- Frame both the input and all the refined exits. -/
noncomputable def frame (F : Assn (model N) Γ) : Regions L P → Regions (L.star F) (P.star F) :=
  Quotient.map (fun r => ⟨r.term, .frameEq r.cert F⟩) (fun _ _ e => Der.frameEq e F)

/-- Full outcome observations, including divergence and the final framed
heap, at the allowed inputs. -/
abbrev Observation (l : sig.LTy) (P : Assn (model N) Γ) :=
  (γ : (model N).env Γ) → (h : Heap N) → h ∈ P.sat γ →
    (g w : Heap N) → Join h g w → Option (Set (Option (Res N ((model N).lab l × Heap N))))

noncomputable def observe (I : Class N) (r : Region L P) : Observation l P :=
  fun γ _ _ _ w _ => I.val.model.M.out ((realize I.val.model r.term).den γ) w

end SSA.HeapTypicality.Terms
