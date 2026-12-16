module

public import Silmaril.SSA.BaseStructure.Defs

/-!
# Restricting the rules of the base judgment

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/-- Enlarge the set of available rules. -/
theorem mono {R R' : Rule → Prop} {j : Judg I 𝓔}
    (h : On Sg 𝓔 R j) (hR : ∀ c, R c → R' c) : On Sg 𝓔 R' j := by
  induction h <;> (rule_by_tag SSA.BaseStructure.On <;> first | assumption | exact hR _ ‹_›)

/-- Forget the rule restriction. -/
theorem toDer {R : Rule → Prop} {j : Judg I 𝓔} (h : On Sg 𝓔 R j) : Der Sg 𝓔 j := by
  induction h <;> (rule_by_tag SSA.Ref.Der <;> assumption)

/-- Lift any base derivation, including equations and axiom instances. -/
theorem toOn {j : Judg I 𝓔} (h : Der Sg 𝓔 j) : On Sg 𝓔 (fun _ => True) j := by
  induction h <;> (rule_by_tag SSA.BaseStructure.On <;> first | assumption | exact trivial)

/-- A step with derivable premises makes a derivation. -/
theorem stepOn {R : Rule → Prop} {c : Rule} {j : Judg I 𝓔} (hc : R c)
    (h : Step Sg 𝓔 (On Sg 𝓔 R) c j) : On Sg 𝓔 R j := by
  cases h <;> (rule_by_tag SSA.BaseStructure.On <;> assumption)

end SSA.BaseStructure.Proofs
