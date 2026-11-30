module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Leaf.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Formula.Thms
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Leaf.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.SetTheory.Inductive
open Silmaril.Logic.Halting.ZFC.Certificates
open Silmaril.Logic.Halting.ZFC.Certificates.Godel

theorem checkHypothesis_prim :
    Primrec (fun input : Nat × List Nat × Nat => checkHypothesis input.1 input.2.1 input.2.2) := by
  have membership : PrimrecRel (fun (xs : List Nat) (x : Nat) => x ∈ xs) :=
    (PrimrecRel.exists_mem_list Primrec.eq).of_eq fun xs x => by simp
  exact Primrec₂.comp Primrec.and
    (formulaWellScoped_prim.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
    (membership.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).decide

theorem checkReflexivity_prim :
    Primrec (fun input : Nat × Nat × Nat => checkReflexivity input.1 input.2.1 input.2.2) := by
  have index : Primrec (fun input : Nat × Nat × Nat => input.2.1) :=
    Primrec.fst.comp Primrec.snd
  have atom := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 32) (Primrec₂.natPair.comp index index)) (Primrec.const 2)
  exact (PrimrecPred.and (Primrec.nat_lt.comp index Primrec.fst)
    (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) atom)).decide

private theorem encodeFormula_injective (n : Nat) : Function.Injective (@encodeFormula n) := by
  intro p q same
  have decoded := congrArg (decodeFormula n) same
  simpa only [decodeFormula_encode, Option.some.injEq] using decoded

theorem checkHypothesis_eq {n : Nat} (context : List (Formula n)) (goal : Formula n) :
    checkHypothesis n (context.map encodeFormula) (encodeFormula goal) =
      (check .hyp context goal).isSome := by
  have mem : encodeFormula goal ∈ context.map encodeFormula ↔ goal ∈ context := by
    rw [List.mem_map]
    exact ⟨fun ⟨p, hp, same⟩ => encodeFormula_injective n same ▸ hp,
      fun h => ⟨goal, h, rfl⟩⟩
  by_cases h : goal ∈ context <;>
    simp [checkHypothesis, formulaWellScoped_eq, mem, check, h]

theorem checkReflexivity_eq {n : Nat} (context : List (Formula n)) (goal : Formula n)
    (index : Nat) :
    checkReflexivity n index (encodeFormula goal) =
      ((decodeName n index).bind fun t => check (.eqRefl t) context goal).isSome := by
  by_cases valid : index < n
  · let t : Fin n := ⟨index, valid⟩
    have atom : encodeFormula (.eq t t) = 32 * Nat.pair index index + 2 := rfl
    have same : encodeFormula goal = 32 * Nat.pair index index + 2 ↔ .eq t t = goal := by
      rw [← atom, (encodeFormula_injective n).eq_iff, eq_comm]
    by_cases h : .eq t t = goal
    · subst goal
      simp [checkReflexivity, decodeName, valid, atom, t, check, checkConclusion]
    · simp [checkReflexivity, decodeName, valid, same, t, check, checkConclusion, h]
  · simp [checkReflexivity, decodeName, valid]

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
