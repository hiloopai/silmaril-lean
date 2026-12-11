module

public import Silmaril.Logic.Isabelle.Logics.HOLCF.Signature

@[expose] public section

/-! # Realizing a domain inside the full HOL model -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF

open HOLLight OmegaCompletePartialOrder

universe u

namespace Expansion

def types (D C : Carrier.{u}) : TypeModel.{u} :=
  ⟨fun n _ => if n = 0 then D else if n = 1 then C else Carrier.unit⟩

/-- An assignment to the declared symbols, in their signature order. -/
abbrev Values (T : TypeModel.{u}) (ρ : TypeValuation.{u}) (ds : List Ty) :=
  (i : ℕ) → (s : Scheme) → (ds.map (Scheme.mk 0))[i]? = some s → s.body.denote T ρ

def Values.nil {T : TypeModel.{u}} {ρ : TypeValuation.{u}} : Values T ρ [] :=
  fun _ _ h => nomatch h

def Values.cons {T : TypeModel.{u}} {ρ : TypeValuation.{u}} {A ds}
    (v : A.denote T ρ) (vs : Values T ρ ds) : Values T ρ (A :: ds)
  | 0, s, h => (show Scheme.mk 0 A = s from Option.some.inj h) ▸ v
  | n + 1, s, h => vs n s h

end Expansion

open Expansion

/-- Assign all eleven symbols. This also permits testing incorrect operations. -/
def write (D C : Carrier.{u}) (R : Operations Carrier.ind.{u} D C) :
    HOLLight.Model.{u} signature.sig where
  toTypeModel := types D C
  constant n s h args :=
    let vs : Values (types D C) (Carrier.assignment args) Syntax.declarations :=
      .cons R.zero <| .cons R.suc <| .cons R.below <| .cons R.bottom <|
      .cons R.lub <| .cons R.cont <| .cons R.adm <| .cons R.rep <|
      .cons R.abs <| .cons R.iterate <| .cons R.fix .nil
    vs n s h

theorem read_write (D C : Carrier.{u}) (R : Operations Carrier.ind.{u} D C) :
    read (write D C R) = R := rfl

/-- Every native pointed ω-cpo, of arbitrary cardinality, gives a HOL model. -/
noncomputable def domainModel (D : Type u) [OmegaCompletePartialOrder D] [OrderBot D] :
    HOLLight.Model.{u} signature.sig :=
  write ⟨D, ⟨⊥⟩⟩ ⟨D →𝒄 D, ⟨⊥⟩⟩ (standard D)

end Silmaril.Logic.Isabelle.Logics.HOLCF
