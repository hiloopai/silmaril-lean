module

public import Silmaril.Cerberus.Bmc.CoreCopySmt.Defs
public import Silmaril.Cerberus.Bmc.CoreVariadic.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CoreCopySmt

open Silmaril.Cerberus.Bmc.CoreCopySmt
open Silmaril.Cerberus.Bmc.CoreVariadic
open Silmaril.Logic.Smt

private theorem eval_integer (Γ : List (String × Ty)) (ρ : Model) (z : Int) :
    (integer z).eval Γ ρ = some (.int z) := by
  cases z <;> rfl

theorem literals_agree {n : Nat} (Γ : List (String × Ty)) (ρ : Model)
    (active : Fin n → Bool) (values : ScalarValues n) :
    (Inputs.literals active values).Agrees Γ ρ active values := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro i
    cases h : values.readResult i <;> simp [Inputs.literals, Decodes, eval_integer, Term.eval, h]
  · intro i
    cases h : values.storePayload i <;> simp [Inputs.literals, Decodes, eval_integer, Term.eval, h]

theorem eval_copy {n : Nat} {x : Inputs n} {Γ : List (String × Ty)} {ρ : Model}
    {active : Fin n → Bool} {values : ScalarValues n} (h : x.Agrees Γ ρ active values) (l r : Fin n) :
    (copyTerm x l r).eval Γ ρ = some (.bool (values.checkCopy active (l, r))) := by
  obtain ⟨bl, vl, hl, hvl, hvsl⟩ := h.read l
  obtain ⟨br, vr, hr, hvr, hvsr⟩ := h.store r
  cases bl <;> cases br <;> cases ha : active r <;>
    simp [copyTerm, Args.ofList, Term.eval, Args.eval, h.activeEval, hl, hvl, hr, hvr,
      Op.apply, bools, ints, sameSort, Val.sort, chain, ScalarValues.checkCopy, ha, hvsl, hvsr]
  rw [Bool.eq_iff_iff]
  simp

theorem holds_copy_terms {n : Nat} {x : Inputs n} {Γ : List (String × Ty)} {ρ : Model}
    {active : Fin n → Bool} {values : ScalarValues n} (h : x.Agrees Γ ρ active values)
    (pairs : List (Fin n × Fin n)) : Holds Γ ρ (copyTerms x pairs) ↔ values.Copies active pairs := by
  rw [← values.checkCopies_iff]
  constructor
  · intro hs
    apply List.all_eq_true.mpr
    intro p hp
    rcases p with ⟨l, r⟩
    have he := hs (copyTerm x l r) (List.mem_map.mpr ⟨(l, r), hp, rfl⟩)
    rw [eval_copy h] at he
    simpa using he
  · intro hs t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    rw [eval_copy h]
    exact congrArg (some ∘ Val.bool) (List.all_eq_true.mp hs _ hp)

end Silmaril.Proofs.Cerberus.Bmc.CoreCopySmt
