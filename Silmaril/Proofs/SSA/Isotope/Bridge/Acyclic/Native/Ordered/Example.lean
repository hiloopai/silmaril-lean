module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.NormExample.Thms

/-! # Proofs: a written acyclic λSSA endpoint with a nested reply -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.OrderedExample

open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (rtrg)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample (t tA t_iff t_tA_not)

set_option backward.isDefEq.respectTransparency false

local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))
local notation "Valid" => Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => N)

theorem codeT_region_proof (l m : Lv) :
    ∃ (e : Region Sig) (b : Fin 1 → Region Sig), (codeT l m).endpoint.region = .cfg e 1 b :=
  ⟨_, _, rfl⟩

theorem codeT_compile_proof (l m : Lv) : (codeT l m).toLetCase.1 = t l m := rfl

theorem codeTA_compile_proof (l m : Lv) : (codeTA l m).toLetCase.1 = tA l m := rfl

theorem endpoint_iff_proof (l l' m m' : Lv) :
    Valid (codeT l m).endpoint.typed (codeT l' m').endpoint.typed ↔ l ≤ l' ∧ m ≤ m' := by
  rw [Code.endpoint_orderedRegionValidity_iff_refine]
  exact t_iff l l' m m'

theorem endpoint_swap_not_proof (l m l' m' : Lv) :
    ¬ Valid (codeT l m).endpoint.typed (codeTA l' m').endpoint.typed := by
  rw [Code.endpoint_orderedRegionValidity_iff_refine]
  exact t_tA_not l l' m m'

theorem endpoint_strict_proof (m : Lv) :
    Valid (codeT .lo m).endpoint.typed (codeT .hi m).endpoint.typed ∧
      ¬ Valid (codeT .hi m).endpoint.typed (codeT .lo m).endpoint.typed := by
  rw [endpoint_iff_proof, endpoint_iff_proof]
  exact ⟨⟨rfl, le_rfl⟩, fun h => Bool.false_ne_true h.1⟩

/-! ## Native ordered replay on the written code -/

/-- Raising both request labels is a native derivation: two operand steps at
their written positions, every other position by reflexivity. -/
theorem codeT_codeLe_of_le {l l' m m' : Lv} (hl : l ≤ l') (hm : m ≤ m') :
    CodeLe (codeT l m) (codeT l' m') :=
  CodeLe.join (.refl _) (CodeLe.case (OpLe.refl _)
    (CodeLe.join (CodeLe.br (OpLe.label _ hl))
      (CodeLe.case (OpLe.refl _)
        (CodeLe.let₂ (OpLe.refl _)
          (CodeLe.case (OpLe.refl _) (CodeLe.join (CodeLe.br (OpLe.label _ hm)) (.refl _)) (.refl _)))
        (.refl _)))
    (.refl _))

theorem codeT_codeLe_iff_proof (l l' m m' : Lv) :
    CodeLe (codeT l m) (codeT l' m') ↔ l ≤ l' ∧ m ≤ m' :=
  ⟨fun h => (endpoint_iff_proof l l' m m').mp h.sound, fun h => codeT_codeLe_of_le h.1 h.2⟩

theorem codeT_codeLe_strict_proof (m : Lv) :
    CodeLe (codeT .lo m) (codeT .hi m) ∧ ¬ CodeLe (codeT .hi m) (codeT .lo m) :=
  ⟨codeT_codeLe_of_le rfl le_rfl, fun h => (endpoint_strict_proof m).2 h.sound⟩

theorem codeT_codeLe_swap_not_proof (l m l' m' : Lv) : ¬ CodeLe (codeT l m) (codeTA l' m') :=
  fun h => endpoint_swap_not_proof l m l' m' h.sound

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.OrderedExample
