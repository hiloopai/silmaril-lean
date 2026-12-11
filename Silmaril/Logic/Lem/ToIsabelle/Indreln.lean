module

public import Silmaril.Logic.Lem.ToIsabelle.Thms
public import Silmaril.Logic.Lem.Indreln.Compile.Thms

public section

/-! # Lower positive inductive relations via their generated Core bodies -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Core Indreln

variable {T : TypeModel} {n m d : Nat} {F : Fragment} {σ : Indreln.Signature n m}
  (B : Block F σ) (M : Model F) (δ : TyEnv n)

/-- The only additional primitives in the body model are the data
operations and full universal quantification. No slot supplies the
relation being defined. -/
theorem predicate_value (i : Fin m) :
    value (encodeTable (Compile.model M)) (Compile.declaration B i) δ =
      nativeEquiv T δ _ (characteristic (B.denotes M δ) i) := by
  rw [value_eq, decodeTable_encodeTable, Compile.value_eq]

/-- Pointwise truth of the inlined predicate, at any related environment. -/
theorem query_iff {Γ : Ctx n d} (a : Atom F σ Γ) {L : Frame (Compile.language F) n}
    {k : Nat} (h : L.Fits k (Compile.query B a)) (ρ : HOLLight.TypeValuation.{0})
    (ν : HOLLight.FreeEnv (L.model (Compile.model M) δ) ρ) (π : Nat → Prop)
    {η : HOLLight.BoundEnv (L.model (Compile.model M) δ) ρ (ctx L.types Γ)}
    {xs : Env δ Γ} (he : L.Related (Compile.model M) δ ρ η xs) :
    Isabelle.Pure.Holds (Isabelle.HOL.expand (L.model (Compile.model M) δ)) ρ ν π η
      (.trueprop h.checked.term) ↔ (a.fact M δ xs).holds (B.denotes M δ) :=
  (h.trueprop_iff ν π he).trans (Compile.eval_query M δ B a xs)

end Silmaril.Logic.Lem.ToIsabelle
