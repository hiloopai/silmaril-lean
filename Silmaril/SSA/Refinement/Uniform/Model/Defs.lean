module

public import Silmaril.SSA.Refinement.Uniform.Clock.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Mach.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Model.Thms
public import Silmaril.SSA.PoolTraces.Uniformity.Defs

/-!
# A designated SC model with a local history update

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

open _root_.SSA.Ref

/-- One base type of names, the designated flip and an allocation action. -/
abbrev language : Sig where
  Base := Unit
  POp := Empty
  EOp := Bool
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc | false => .unit | true => .sum .unit (.base ())
  etrg | false => .sum .unit .unit | true => .base ()

abbrev designation : language.BaseDes := ⟨⟨false, rfl, rfl⟩, ()⟩
abbrev threads : language.ThrDes := ⟨(), ()⟩
abbrev plain := actSigOf language (fun _ => ℤ)

/-- The predecessor argument additionally allows a link to that name. -/
abbrev allowed := PoolTraces.Uniformity.allowed

def outcomes (x : Unit ⊕ ℤ) (w : World) : Set (Res ℤ (ℤ × World)) :=
  {o | ∃ i k v z, allowed x v ∧ k ∉ supp (𝔸 := ℤ) x ∧ k ∉ supp (𝔸 := ℤ) w ∧
    Writes w k i v z ∧ o = Res.mk {k} (k, z)}

/-- Missing the writer is a fault. With the writer any fresh key
and any rank is available independently of the surrounding frame. -/
noncomputable def baseMachine : Machine ℤ plain World where
  step
    | ⟨false, _⟩, w => some {o | o = Res.mk ∅ (Sum.inl (), w) ∨ o = Res.mk ∅ (Sum.inr (), w)}
    | ⟨true, x⟩, w => if w.val.2.1.n = 0 then none else some (outcomes x w)

@[reducible] noncomputable def model : Designated.Ref.Model ℤ designation World where
  base _ := ℤ
  pop p := p.elim
  pop_smul p := p.elim
  ofName := id
  ofName_smul _ _ := rfl
  mach := baseMachine
  flip_step _ _ := rfl

noncomputable abbrev sig := model.sig
noncomputable abbrev machine := model.Mt

noncomputable abbrev alloc (x : Unit ⊕ ℤ) : sig.Act := ⟨.inl true, x⟩
abbrev Code (X : Type) := Tree (thrSigF ℤ Formula sig).R X

end SSA.Refinement.Uniform
