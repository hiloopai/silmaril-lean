module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Example.Thms

/-! # Proofs: an equational certificate for the nested regression -/

public section

namespace Silmaril.Isotope.Morphism.SSAIter.Example

open LetIter.LocallyNameless (HasType Pure)
open LetIter.LocallyNameless renaming Equiv → IEquiv, Tm → ITm

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε)

local notation "G0" => (Ctx.nil : Ctx Empty (Ty α))
local notation "U" => (Silmaril.unit : Ty α)
local notation "E0" => (Silmaril.empty : Ty α)
local notation "T" => (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.unit)
local notation "X0" => (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.empty)
local notation "S" => (Silmaril.coprod (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.unit) Silmaril.empty)
local notation "O" => (Silmaril.coprod (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.empty)
  (Silmaril.coprod (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.unit) Silmaril.empty))
local notation "Y" => (Silmaril.coprod (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.unit)
  (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.empty))
local notation "Si" => (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.empty)
local notation "Oi" => (Silmaril.coprod (Silmaril.coprod (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.unit)
  (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.empty)) (Silmaril.coprod (Silmaril.unit : Ty α) Silmaril.empty))

namespace Cert

theorem bvT {m : Nat} {β : BoundCtx (Ty α) m} {A : Ty α} :
    HasType Φ G0 (β.snoc A) (.bv 0 : ITm Empty Φ (m + 1)) A := .bv

/-- The inner entry, casing on the outer block parameter. -/
abbrev innerEntry (m : Nat) : ITm Empty Φ (m + 1) :=
  .case (.bv 0) (.inr (.inl .unit)) (.inl (.inr (.inl .unit)))

/-- The inner loop body: the inner block jumps back to the outer block. -/
abbrev bdIn (m : Nat) : ITm Empty Φ (m + 1) :=
  .case (.bv 0) (.inl (.inl (.inr .unit))) (.abort (.bv 0))

/-- The inner CFG's compiled dispatcher. -/
abbrev innerLoop (m : Nat) : ITm Empty Φ (m + 1) :=
  .case (innerEntry m) (.bv 0) (.iter (.bv 0) (bdIn (m + 2)))

/-- The outer block's compiled code: the inner CFG, with its exits re-emitted. -/
abbrev blk (m : Nat) : ITm Empty Φ (m + 1) :=
  .case (innerLoop m) (.inr (.inl (.bv 0))) (.case (.bv 0) (.inl (.inl (.bv 0))) (.abort (.bv 0)))

/-- The outer loop body. -/
abbrev bdOut (m : Nat) : ITm Empty Φ (m + 1) :=
  .case (.bv 0) (blk (m + 1)) (.abort (.bv 0))

omit [HasTy Φ (Ty α)] in
theorem encode_eq [HasTy Φ (Ty α)] :
    encodeRegion (nested Φ) nested_scoped =
      .case (.case (.inr (.inl (.inl .unit))) (.bv 0) (.iter (.bv 0) (bdOut (Φ := Φ) 1)))
        (.inl (.bv 0)) (.abort (.bv 0)) := rfl

theorem bdInT {m : Nat} {β : BoundCtx (Ty α) m} : HasType Φ G0 (β.snoc Si) (bdIn (Φ := Φ) m) Oi :=
  .case bvT (.inl (.inl (.inr .unit))) (.abort bvT)

theorem iterInT {m : Nat} {β : BoundCtx (Ty α) m} :
    HasType Φ G0 (β.snoc Si) (.iter (.bv 0) (bdIn (Φ := Φ) (m + 1))) Y :=
  .iter bvT bdInT

theorem innerLoopT {m : Nat} {β : BoundCtx (Ty α) m} : HasType Φ G0 (β.snoc T) (innerLoop (Φ := Φ) m) Y :=
  .case (.case bvT (.inr (.inl .unit)) (.inl (.inr (.inl .unit)))) bvT iterInT

theorem blkT {m : Nat} {β : BoundCtx (Ty α) m} : HasType Φ G0 (β.snoc T) (blk (Φ := Φ) m) O :=
  .case innerLoopT (.inr (.inl bvT)) (.case bvT (.inl (.inl bvT)) (.abort bvT))

theorem bdOutT {m : Nat} {β : BoundCtx (Ty α) m} : HasType Φ G0 (β.snoc S) (bdOut (Φ := Φ) m) O :=
  .case bvT blkT (.abort bvT)

theorem iterOutT : HasType Φ G0 ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc S)
    (.iter (.bv 0) (bdOut (Φ := Φ) 1)) X0 :=
  .iter bvT bdOutT

/-- One outer fixpoint unfolding at a known pure state. -/
theorem stepOut (v : ITm Empty Φ 0) (hv : HasType Φ G0 .nil v S) (pv : Pure pe v) :
    IEquiv pe G0 .nil (.iter v (bdOut (Φ := Φ) 0))
      (.case (.case v (blk 0) (.abort (.bv 0))) (.bv 0) (.iter (.bv 0) (bdOut 1))) X0 :=
  (IEquiv.fixpoint hv bdOutT).trans
    (IEquiv.letBeta pv hv (.case bdOutT bvT (.iter bvT bdOutT.underBinder.underBinder)))

/-- Entering the outer loop from a tagged outer state. -/
theorem enterOut (v : ITm Empty Φ 0) (hv : HasType Φ G0 .nil v S) (pv : Pure pe v) :
    IEquiv pe G0 .nil (.case (.inr v) (.bv 0) (.iter (.bv 0) (bdOut (Φ := Φ) 1)))
      (.iter v (bdOut 0)) X0 :=
  (IEquiv.caseBetaR (A := X0) hv bvT iterOutT).trans (IEquiv.letBeta pv hv iterOutT)

/-- First visit of the outer block, with `inl ()`: the inner CFG jumps back. -/
theorem blk_inl :
    IEquiv pe G0 .nil (.case (.inl (.inl .unit)) (blk (Φ := Φ) 0) (.abort (.bv 0)))
      (.inr (.inl (.inr .unit))) O := by
  have cE : IEquiv pe G0 .nil
      (.case (.inl .unit) (.inr (.inl .unit)) (.inl (.inr (.inl .unit))) : ITm Empty Φ 0)
      (.inr (.inl .unit)) Oi :=
    (IEquiv.caseBetaL (B := U) .unit (.inr (.inl .unit)) (.inl (.inr (.inl .unit)))).trans
      (IEquiv.letBeta .unit .unit (.inr (.inl .unit)))
  have cB : IEquiv pe G0 .nil (.case (.inl .unit) (.inl (.inl (.inr .unit))) (.abort (.bv 0)) : ITm Empty Φ 0)
      (.inl (.inl (.inr .unit))) Oi :=
    (IEquiv.caseBetaL (B := E0) .unit (.inl (.inl (.inr .unit))) (.abort bvT)).trans
      (IEquiv.letBeta .unit .unit (.inl (.inl (.inr .unit))))
  have iL : IEquiv pe G0 .nil
      (.case (.case (.inl .unit) (.inr (.inl .unit)) (.inl (.inr (.inl .unit)))) (.bv 0)
        (.iter (.bv 0) (bdIn (Φ := Φ) 1))) (.inl (.inr .unit)) Y :=
    (IEquiv.case cE (.refl bvT) (.refl iterInT)).trans
      ((IEquiv.caseBetaR (A := Y) (.inl .unit) bvT iterInT).trans
        ((IEquiv.letBeta (.inl .unit) (.inl .unit) iterInT).trans
          ((IEquiv.fixpoint (.inl .unit) bdInT).trans
            ((IEquiv.letBeta (.inl .unit) (.inl .unit)
                (.case bdInT bvT (.iter bvT bdInT.underBinder.underBinder))).trans
              ((IEquiv.case cB (.refl bvT) (.refl iterInT)).trans
                ((IEquiv.caseBetaL (B := Si) (.inl (.inr .unit)) bvT iterInT).trans
                  (IEquiv.letEta (.inl (.inr .unit)))))))))
  exact (IEquiv.caseBetaL (B := E0) (.inl .unit) blkT (.abort bvT)).trans
    ((IEquiv.letBeta (.inl .unit) (.inl .unit) blkT).trans
      ((IEquiv.case iL (.refl (.inr (.inl bvT))) (.refl (.case bvT (.inl (.inl bvT)) (.abort bvT)))).trans
        ((IEquiv.caseBetaL (B := Si) (.inr .unit) (.inr (.inl bvT)) (.case bvT (.inl (.inl bvT)) (.abort bvT))).trans
          (IEquiv.letBeta (.inr .unit) (.inr .unit) (.inr (.inl bvT))))))

/-- Second visit of the outer block, with `inr ()`: the inner CFG exits outward. -/
theorem blk_inr :
    IEquiv pe G0 .nil (.case (.inl (.inr .unit)) (blk (Φ := Φ) 0) (.abort (.bv 0)))
      (.inl (.inl .unit)) O := by
  have cE : IEquiv pe G0 .nil
      (.case (.inr .unit) (.inr (.inl .unit)) (.inl (.inr (.inl .unit))) : ITm Empty Φ 0)
      (.inl (.inr (.inl .unit))) Oi :=
    (IEquiv.caseBetaR (A := U) .unit (.inr (.inl .unit)) (.inl (.inr (.inl .unit)))).trans
      (IEquiv.letBeta .unit .unit (.inl (.inr (.inl .unit))))
  have iL : IEquiv pe G0 .nil
      (.case (.case (.inr .unit) (.inr (.inl .unit)) (.inl (.inr (.inl .unit)))) (.bv 0)
        (.iter (.bv 0) (bdIn (Φ := Φ) 1))) (.inr (.inl .unit)) Y :=
    (IEquiv.case cE (.refl bvT) (.refl iterInT)).trans
      ((IEquiv.caseBetaL (B := Si) (.inr (.inl .unit)) bvT iterInT).trans
        (IEquiv.letEta (.inr (.inl .unit))))
  exact (IEquiv.caseBetaL (B := E0) (.inr .unit) blkT (.abort bvT)).trans
    ((IEquiv.letBeta (.inr .unit) (.inr .unit) blkT).trans
      ((IEquiv.case iL (.refl (.inr (.inl bvT))) (.refl (.case bvT (.inl (.inl bvT)) (.abort bvT)))).trans
        ((IEquiv.caseBetaR (A := T) (.inl .unit) (.inr (.inl bvT)) (.case bvT (.inl (.inl bvT)) (.abort bvT))).trans
          ((IEquiv.letBeta (.inl .unit) (.inl .unit) (.case bvT (.inl (.inl bvT)) (.abort bvT))).trans
            ((IEquiv.caseBetaL (B := E0) .unit (.inl (.inl bvT)) (.abort bvT)).trans
              (IEquiv.letBeta .unit .unit (.inl (.inl bvT))))))))

/-- **Certificate**: the compiled nested region is the packed exit `inl ()`. -/
theorem cert :
    IEquiv pe G0 .nil (encodeRegion (nested Φ) nested_scoped) (.inl .unit) X0 := by
  rw [encode_eq (α := α)]
  have loop : IEquiv pe G0 .nil (.case (.inr (.inl (.inl .unit))) (.bv 0) (.iter (.bv 0) (bdOut (Φ := Φ) 1)))
      (.inl .unit) X0 :=
    (enterOut pe _ (.inl (.inl .unit)) (.inl (.inl .unit))).trans
      ((stepOut pe _ (.inl (.inl .unit)) (.inl (.inl .unit))).trans
        ((IEquiv.case (blk_inl pe) (.refl bvT) (.refl iterOutT)).trans
          ((enterOut pe _ (.inl (.inr .unit)) (.inl (.inr .unit))).trans
            ((stepOut pe _ (.inl (.inr .unit)) (.inl (.inr .unit))).trans
              ((IEquiv.case (blk_inr pe) (.refl bvT) (.refl iterOutT)).trans
                ((IEquiv.caseBetaL (B := S) (.inl .unit) bvT iterOutT).trans
                  (IEquiv.letEta (.inl .unit))))))))
  exact (IEquiv.case loop (.refl (.inl bvT)) (.refl (.abort bvT))).trans
    ((IEquiv.caseBetaL (B := E0) .unit (.inl bvT) (.abort bvT)).trans
      (IEquiv.letBeta .unit .unit (.inl bvT)))

end Cert

end Silmaril.Isotope.Morphism.SSAIter.Example
