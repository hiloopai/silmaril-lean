module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Relational.Institution
public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Structural
public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Case

/-! # Returning a selected LetCase operand to a single exit -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.SingleExit

open CategoryTheory Silmaril.Isotope Semantics
open Isotope.Institution (InstrSig)
open Isotope.Institution.Acyclic
open Isotope.Institution.Relational.LetCase (Program)

universe v

variable {τ ε : Type} [TypeFormers τ] {P Q : InstrSig τ ε} {i : Theory.TypingIndex τ}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

abbrev index (i : Theory.TypingIndex τ) : Native.NativeIndex τ :=
  ⟨i.depth, i.bound, 1, fun _ => i.result⟩

/-- A jump carrying the given exact positional term. -/
def ret (x : Program P Γ₀ i) : Endpoint P (index i) :=
  Binary.br (0 : Fin 1) ((Argument.positional P i.bound i.result).symm x)

def sentence (e : Isotope.Institution.Relational.LetCase.Sentence P Γ₀) : Sentence P :=
  ⟨index e.1, ret e.2.1, ret e.2.2⟩

theorem ret_map (g : P ⟶ Q) (x : Program P Γ₀ i) :
    ret (Program.translate g x) = Binary.map g (ret x) := by
  change _ = Binary.br (L := (index i).exits) (0 : Fin 1)
    (Argument.map g ((Argument.positional P i.bound i.result).symm x))
  rw [ret, Argument.map, Equiv.apply_symm_apply]

theorem sentence_map (g : P ⟶ Q) (e : Isotope.Institution.Relational.LetCase.Sentence P Γ₀) :
    sentence (Isotope.Institution.Relational.LetCase.Sentence.translate g e) = (sentence e).map g :=
  congrArg₂ (fun x y => (⟨index e.1, x, y⟩ : Sentence Q)) (ret_map g e.2.1) (ret_map g e.2.2)

theorem observe_ret (M : Structural.Model P) (x : Program P Γ₀ i) :
    Structural.observe M (ret x) =
      Structural.Tree.br (L := (index i).exits) (0 : Fin 1)
        (((LetCase.LocallyNameless.Models.syntaxIsInitial P.Instr Γ₀).to M).map x) := by
  change Structural.Tree.br (L := (index i).exits) (0 : Fin 1)
    (Structural.operand M ((Argument.positional P i.bound i.result).symm x)) = _
  rw [Structural.operand, Equiv.apply_symm_apply]

variable {D : τ → Type v} [ProductModel D] [UnitModel D] [CoproductModel D]

theorem returns_ret (M : Isotope.Institution.Relational.Model D P) (x : Program P Γ₀ i) :
    Relational.returns M (ret x) =
      Relational.jump (L := (index i).exits) (0 : Fin 1) (x.2.denoteRelation D M (fun v => nomatch v)) := by
  unfold ret
  rw [Relational.returns_br, Relational.operand, Equiv.apply_symm_apply]
  rfl

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.SingleExit
