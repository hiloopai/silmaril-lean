module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Model

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Example.ExampleProofs

open LocallyNameless (AbortEquiv Refinement)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open BoolProofs (tree_reflect realize not_realize_alias symRaw_run query_run typed_map
  symbol_pure)

public theorem pureSum : PureSum (α := Unit) (Φ := BoolOp) false := fun f _ => by
  cases f
  exact (⟨True.intro, True.intro⟩ : SumTy (boolTy : Ty Unit))

public theorem twoAtoms_atomic : Atomic twoAtoms := fun i => ⟨(), by fin_cases i <;> rfl⟩

private theorem key_code (i : Fin 2) :
    encode ((Free.ofSymbol (Φ := BoolOp) (pe := false) (args i)).eval (codeEnv twoAtoms_atomic)) =
      (Code.input i.val : Code BoolOp) :=
  PureAtomProofs.codeEnv_var twoAtoms_atomic i (a := ()) (by fin_cases i <;> rfl)

/-- The two query keys are distinct at the canonical inputs. -/
public theorem keys_injective : Function.Injective fun i : Fin 2 =>
    (ops i, encode ((Free.ofSymbol (Φ := BoolOp) (pe := false) (args i)).eval
      (codeEnv twoAtoms_atomic))) := by
  intro i j h
  have codes := congrArg Prod.snd h
  simp only [key_code] at codes
  exact Fin.ext (Code.input.inj codes)

/-- Testing the keys in either order, with a redundant test removed, is
natively the same tree. -/
public theorem swap_equiv :
    AbortEquiv false Γ₀ twoAtoms (symRaw ops args firstThenSecond) (symRaw ops args secondThenFirst)
      (.base ()) := by
  refine tree_reflect (qs := queryTerm ops args)
    (fun i => (queryDerivation ops (fun _ => rfl) args i).toHasType)
    (fun i => .op (show IsPure (false : Bool) (ops i) from rfl) (symbol_pure (args i)))
    (typed_map firstThenSecond)
    (typed_map secondThenFirst) (fun σ => ?_)
  simp only [firstThenSecond, secondThenFirst, QTree.map, QTree.select]
  cases σ 0 <;> cases σ 1 <;> exact Refinement.refl (symbol_typed _)

/-- Branching on key `0` differs from branching on key `1`: an oracle can
answer the two keys differently. -/
public theorem first_ne_second :
    ¬ ValidAt false (symRawDerivation ops (fun _ => rfl) args onFirst)
      (symRawDerivation ops (fun _ => rfl) args onSecond) := by
  intro h
  let σ : Fin 2 → Bool := fun i => i = 0
  obtain ⟨o, ho⟩ := realize _ keys_injective σ
  have hans : ∀ i, orun false o (queryDerivation ops (fun _ => rfl) args i)
      (codeEnv twoAtoms_atomic) = pure (BoolProofs.bval (σ i)) := fun i => by
    rw [query_run ops (fun i => show IsPure (false : Bool) (ops i) from rfl) (fun _ => rfl)
      args _ i]
    exact congrArg (fun b => pure (BoolProofs.bval b)) (ho i)
  have runs := SumProofs.orun_of_validAt pureSum o h (codeEnv twoAtoms_atomic)
  rw [symRaw_run ops (fun _ => rfl) args _ σ hans onFirst,
    symRaw_run ops (fun _ => rfl) args _ σ hans onSecond] at runs
  have mine := (MixedProofs.mem_pure (α := Unit) (Φ := BoolOp)
    (x := (Free.ofSymbol (Φ := BoolOp) (pe := false) (onFirst.select σ)).eval
      (codeEnv twoAtoms_atomic))).mpr ⟨rfl, rfl⟩
  rw [runs] at mine
  have values := Except.ok.inj (MixedProofs.mem_pure.mp mine).1
  have left : (Free.ofSymbol (Φ := BoolOp) (pe := false) (onFirst.select σ)).eval
      (codeEnv twoAtoms_atomic) = (Code.input 0 : Code BoolOp) :=
    PureAtomProofs.codeEnv_var twoAtoms_atomic 0 rfl
  have right : (Free.ofSymbol (Φ := BoolOp) (pe := false) (onSecond.select σ)).eval
      (codeEnv twoAtoms_atomic) = (Code.input 1 : Code BoolOp) :=
    PureAtomProofs.codeEnv_var twoAtoms_atomic 1 rfl
  rw [left, right] at values
  cases values

/-- Two keys that alias the same query cannot be answered differently. -/
public theorem alias_rejected :
    ¬ ∃ o : Oracle BoolOp, ∀ l : Fin 2,
      o (BoolOp.test, (Code.input 0 : Code BoolOp)).1 (BoolOp.test, Code.input 0).2 =
        (fun i : Fin 2 => decide (i = 0)) l :=
  not_realize_alias (fun _ : Fin 2 => (BoolOp.test, (Code.input 0 : Code BoolOp)))
    (i := 0) (j := 1) rfl (by decide)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Example.ExampleProofs
