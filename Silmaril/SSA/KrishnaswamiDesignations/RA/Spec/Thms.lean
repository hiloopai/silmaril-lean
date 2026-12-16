module

public import Silmaril.SSA.Krishnaswami9BA.RA.Spec.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffGen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Specs.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Spec.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise

/-! ## The specifications of a model -/

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem] {f : S.EOp}

namespace Spec

/-- The postcondition of a specification is kept by the permutations that fix the names of the
argument and of the ghost. -/
theorem post_fix (sp : Spec I.toInterpretation f) (a : I.ty (S.esrc f)) (b : I.ty sp.G)
    (π : FinPerm 𝔸)
    (hπ : ∀ c ∈ supp (𝔸 := 𝔸) a ∪ supp b, π c = c) (x : I.ty (S.etrg f)) (h : W)
    (hh : h ∈ sp.post a b x) : π • h ∈ sp.post a b (π • x) := by
  have := sp.post_smul π a b x h hh
  rwa [smul_eq_of_fixes_supp fun c hc => hπ c (Finset.mem_union_left _ hc),
    smul_eq_of_fixes_supp fun c hc => hπ c (Finset.mem_union_right _ hc)] at this

/-- A valid specification, at one argument and one ghost, as `Machine.SpecAt` of the machine of the
model. -/
theorem Valid.specAt {sp : Spec I.toInterpretation f} {fr : Prop} (h : sp.Valid fr)
    (a : I.ty (S.esrc f))
    (b : I.ty sp.G) :
    I.mach.SpecAt f a (supp a ∪ supp b) (sp.pre a b) (sp.post a b) fr :=
  h a b

/-- The same of the machine of threads. -/
theorem Valid.specAt_mt {sp : Spec I.toInterpretation f} {fr : Prop} (h : sp.Valid fr)
    (a : I.ty (S.esrc f))
    (b : I.ty sp.G) :
    I.Mt.SpecAt (.inl f) a (supp a ∪ supp b) (sp.pre a b) (sp.post a b) fr :=
  fun h₀ hh g w hj => by
    obtain ⟨O, hO, hrest⟩ := h a b h₀ hh g w hj
    exact ⟨O, (mt_step_act f a w).trans hO, hrest⟩

/-- The specification `sp` in an RA machine over the machine of threads of the model: (RA-H). -/
def RValid (R : RAV.Over I.Mt Mem) (sp : Spec I.toInterpretation f) (fr : Prop) : Prop :=
  ∀ (a : I.ty (S.esrc f)) (b : I.ty sp.G),
    R.RSpecAt (.inl f) a (supp a ∪ supp b) (sp.pre a b) (sp.post a b) fr

/-- The specification `sp` in an RA machine over the machine of the model. -/
def RValid₀ (R : RAV.Over I.mach Mem) (sp : Spec I.toInterpretation f) (fr : Prop) : Prop :=
  ∀ (a : I.ty (S.esrc f)) (b : I.ty sp.G),
    R.RSpecAt f a (supp a ∪ supp b) (sp.pre a b) (sp.post a b) fr

/-- **(RA-H)**: a valid specification is valid in every RA machine over the machine of threads. -/
theorem Valid.rValid (R : RAV.Over I.Mt Mem) {sp : Spec I.toInterpretation f} {fr : Prop}
    (h : sp.Valid fr) :
    sp.RValid R fr := fun a b =>
  RAV.Over.spec_ra (R := R) (k := .inl f) (a := a) Finset.subset_union_left (sp.post_fix a b)
    (h.specAt_mt a b)

/-- **(RA-H)**: a valid specification is valid in every RA machine over the machine of the
model. -/
theorem Valid.rValid₀ (R : RAV.Over I.mach Mem) {sp : Spec I.toInterpretation f} {fr : Prop}
    (h : sp.Valid fr) :
    sp.RValid₀ R fr := fun a b =>
  RAV.Over.spec_ra (R := R) (k := f) (a := a) Finset.subset_union_left (sp.post_fix a b)
    (h.specAt a b)

end Spec

end Ref

/-! ## The standard model -/

namespace RAV

open _root_.SSA.RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(RA-H) at the standard model**: `read`, `write`, `alloc`, `free` and `flip` have their
specifications in the RA machine with the ghost step. -/
theorem specs_rValid (f : SEOpD16) :
    ((SC.Std.specs 𝔸).sp f).RValid (overT 𝔸) ((SC.Std.specs 𝔸).fresh f) :=
  (SC.Std.specs_valid f).rValid (overT 𝔸)

/-- **(RA-H) at the standard model**, in the RA machine of `RA/Act.lean`. -/
theorem specs_rValid₀ (f : SEOpD16) :
    ((SC.Std.specs 𝔸).sp f).RValid₀ (over 𝔸) ((SC.Std.specs 𝔸).fresh f) :=
  (SC.Std.specs_valid f).rValid₀ (over 𝔸)

end RAV

end SSA.Designated
