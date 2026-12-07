module

public import Silmaril.Computability.Complexity.StackProduct
public import Silmaril.Computability.UniformHaltingClock.Defs

@[expose] public section

namespace Silmaril.Computability.Complexity

open Silmaril.Computability.UniformHaltingClock

structure ProductCodecs (p : Program) where
  stackCount : Nat
  labelCount : Nat
  stateCount : Nat
  stackKey : p.tm.K ≃ Fin stackCount
  labelCode : p.tm.Λ ≃ Fin labelCount
  stateCode : p.tm.σ ≃ Fin stateCount
  alphabetCount : p.tm.K → Nat
  alphabetCode : ∀ k, p.tm.Γ k ≃ Fin (alphabetCount k)

abbrev ProductConfig {p : Program} (c : ProductCodecs p) :=
  Option (Fin c.labelCount) × (Fin c.stateCount × StackProduct c.stackCount)

inductive EncodedStmt {p : Program} (c : ProductCodecs p) where
  | halt
  | load (table : Fin c.stateCount → Fin c.stateCount) (next : EncodedStmt c)
  | branch (table : Fin c.stateCount → Bool) (yes no : EncodedStmt c)
  | goto (table : Fin c.stateCount → Fin c.labelCount)
  | push (stack : Fin c.stackCount) (table : Fin c.stateCount → Nat)
      (next : EncodedStmt c)

def productSetState {p : Program} {c : ProductCodecs p}
    (config : ProductConfig c) (state : Fin c.stateCount) : ProductConfig c :=
  (config.1, (state, config.2.2))

def productSetLabel {p : Program} {c : ProductCodecs p}
    (config : ProductConfig c) (label : Option (Fin c.labelCount)) : ProductConfig c :=
  (label, config.2)

def productStep {p : Program} {c : ProductCodecs p} :
    EncodedStmt c → ProductConfig c → ProductConfig c
  | .halt, config => productSetLabel config none
  | .load table next, config =>
      productStep next (productSetState config (table config.2.1))
  | .branch table yes no, config =>
      bif table config.2.1 then productStep yes config else productStep no config
  | .goto table, config => productSetLabel config (some (table config.2.1))
  | .push stack table next, config =>
      productStep next (config.1, (config.2.1,
        stackUpdate config.2.2 stack
          (table config.2.1 :: stackLookup config.2.2 stack)))

theorem productStep_computable {p : Program} {c : ProductCodecs p} :
    ∀ stmt : EncodedStmt c, Computable (productStep stmt)
  | .halt => by
      exact Computable.pair (Computable.const none) (Computable.snd.comp Computable.id)
  | .load table next => by
      have ht : Computable (fun config : ProductConfig c => table config.2.1) :=
        Computable.fin_app.comp (Computable.const table)
          (Computable.fst.comp Computable.snd)
      have hs : Computable (fun config : ProductConfig c =>
          productSetState config (table config.2.1)) := by
        exact Computable.pair (Computable.fst.comp Computable.id)
          (Computable.pair ht (Computable.snd.comp Computable.snd))
      exact (productStep_computable next).comp hs
  | .branch table yes no => by
      have ht : Computable (fun config : ProductConfig c => table config.2.1) :=
        Computable.fin_app.comp (Computable.const table)
          (Computable.fst.comp Computable.snd)
      exact Computable.cond ht (productStep_computable yes) (productStep_computable no)
  | .goto table => by
      have ht : Computable (fun config : ProductConfig c => some (table config.2.1)) :=
        Computable.option_some.comp
          (Computable.fin_app.comp (Computable.const table)
            (Computable.fst.comp Computable.snd))
      exact Computable.pair ht (Computable.snd.comp Computable.id)
  | .push stack table next => by
      have ht : Computable (fun config : ProductConfig c => table config.2.1) :=
        Computable.fin_app.comp (Computable.const table)
          (Computable.fst.comp Computable.snd)
      have hu : Computable (fun config : ProductConfig c =>
          (config.1, (config.2.1,
            stackUpdate config.2.2 stack
              (table config.2.1 :: stackLookup config.2.2 stack)))) := by
        have hlookup : Computable (fun config : ProductConfig c =>
            stackLookup config.2.2 stack) :=
          stackLookup_computable.comp
            (Computable.pair (Computable.snd.comp Computable.snd)
              (Computable.const stack))
        have hcontents : Computable (fun config : ProductConfig c =>
            table config.2.1 :: stackLookup config.2.2 stack) := by
          exact Computable.list_cons.comp ht hlookup
        have hst : Computable (fun config : ProductConfig c =>
            stackUpdate config.2.2 stack
              (table config.2.1 :: stackLookup config.2.2 stack)) := by
          have hinput : Computable (fun config : ProductConfig c =>
              (config.2.2, (stack,
                table config.2.1 :: stackLookup config.2.2 stack))) := by
            exact Computable.pair (Computable.snd.comp Computable.snd)
              (Computable.pair (Computable.const stack) hcontents)
          exact stackUpdate_computable.comp hinput
        exact Computable.pair (Computable.fst.comp Computable.id)
          (Computable.pair (Computable.fst.comp Computable.snd) hst)
      exact (productStep_computable next).comp hu

theorem productStep_halt_agrees {p : Program} (c : ProductCodecs p)
    (config : ProductConfig c) :
    productStep (.halt : EncodedStmt c) config = productSetLabel config none := rfl

theorem productStep_push_agrees {p : Program} (c : ProductCodecs p)
    (stack : Fin c.stackCount) (table : Fin c.stateCount → Nat)
    (next : EncodedStmt c) (config : ProductConfig c) :
    productStep (.push stack table next) config =
      productStep next (config.1, (config.2.1,
        stackUpdate config.2.2 stack
          (table config.2.1 :: stackLookup config.2.2 stack))) := rfl

theorem productStep_push_halt_stack {p : Program} (c : ProductCodecs p)
    (stack : Fin c.stackCount) (table : Fin c.stateCount → Nat)
    (config : ProductConfig c) :
    stackLookup
        (productStep (.push stack table (.halt : EncodedStmt c)) config).2.2 stack =
      table config.2.1 :: stackLookup config.2.2 stack := by
  simp [productStep, productSetLabel, stackLookup, stackUpdate]

theorem productStep_push_halt_other {p : Program} (c : ProductCodecs p)
    (stack other : Fin c.stackCount) (table : Fin c.stateCount → Nat)
    (different : other ≠ stack) (config : ProductConfig c) :
    stackLookup
        (productStep (.push stack table (.halt : EncodedStmt c)) config).2.2 other =
      stackLookup config.2.2 other := by
  simp [productStep, productSetLabel, stackLookup, stackUpdate, different]

end Silmaril.Computability.Complexity
