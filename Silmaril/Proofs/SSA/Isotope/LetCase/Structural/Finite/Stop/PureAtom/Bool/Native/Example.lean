module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Example.ExampleProofs

open LocallyNameless (AbortEquiv Refinement)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Stop.Pure (ValidAt)
open BoolProofs (tree_reflect realize leafRaw_run query_run leaf_typed_map symbol_pure bval)

public theorem pureSum : PureSum (α := Unit) (Φ := LeafOp) false := by
  intro f hf
  cases f with
  | test => exact (⟨True.intro, True.intro⟩ : SumTy (boolTy : Ty Unit))
  | ask => cases hf
  | send => cases hf

public theorem twoAtoms_atomic : Atomic twoAtoms := fun i => ⟨(), by fin_cases i <;> rfl⟩

private theorem key_code (i : Fin 2) :
    encode ((Free.ofSymbol (Φ := LeafOp) (pe := false) (args i)).eval (codeEnv twoAtoms_atomic)) =
      (Code.input i.val : Code LeafOp) :=
  PureAtomProofs.codeEnv_var twoAtoms_atomic i (a := ()) (by fin_cases i <;> rfl)

public theorem keys_injective : Function.Injective fun i : Fin 2 =>
    (ops i, encode ((Free.ofSymbol (Φ := LeafOp) (pe := false) (args i)).eval
      (codeEnv twoAtoms_atomic))) := by
  intro i j h
  have codes := congrArg Prod.snd h
  simp only [key_code] at codes
  exact Fin.ext (Code.input.inj codes)

private theorem test_pure (i : Fin 2) : IsPure (false : Bool) (ops i) := rfl

/-- A redundant outer query with identical effectful subtrees is removed. -/
public theorem bothKeys_equiv :
    AbortEquiv false Γ₀ twoAtoms (leafRaw ops args bothKeys) (leafRaw ops args askWhenFirst)
      (.unit : Ty Unit) := by
  refine tree_reflect (qs := queryTerm ops args)
    (fun i => (queryDerivation ops (fun _ => rfl) args i).toHasType)
    (fun i => .op (test_pure i) (symbol_pure (args i))) (leaf_typed_map bothKeys)
    (leaf_typed_map askWhenFirst) (fun σ => ?_)
  simp only [bothKeys, askWhenFirst, QTree.map, QTree.select]
  cases σ 0 <;> cases σ 1 <;> exact Refinement.refl (NativeLeaf.derivation _).toHasType

private theorem let_request_first {n : Nat} {β : BoundCtx (Ty Unit) n} {B : Ty Unit}
    {o : Oracle LeafOp} {f : LeafOp} (hf : ¬ IsPure (false : Bool) f)
    {a : LocallyNameless.Tm Empty LeafOp n}
    {ha : LocallyNameless.Derivation LeafOp Γ₀ β a (instrSrc (τ := Ty Unit) f)}
    {b : LocallyNameless.Tm Empty LeafOp (n + 1)}
    (hb : LocallyNameless.Derivation LeafOp Γ₀ (β.snoc (instrTrg (τ := Ty Unit) f)) b B)
    {ρ : Isotope.Semantics.BoundEnv (CVal Unit LeafOp) β}
    {x : CVal Unit LeafOp (instrSrc (τ := Ty Unit) f)} (hx : orun false o ha ρ = pure x) :
    ((Except.error ⟨f, x⟩ : Except (CCall Unit LeafOp) _), (1 : FreeMonoid (CEvent Unit LeafOp))) ∈
      Tagged.outcomes (orun false o (.let₁ (.op ha) hb) ρ) := by
  rw [SumProofs.orun_let₁, SumProofs.orun_op_effectful hf hx]
  exact MixedProofs.request_log_one.mpr rfl

private theorem ask_first (ρ : Isotope.Semantics.BoundEnv (CVal Unit LeafOp) twoAtoms)
    (o : Oracle LeafOp) :
    ((Except.error ⟨LeafOp.ask, PUnit.unit⟩ : Except (CCall Unit LeafOp) _),
      (1 : FreeMonoid (CEvent Unit LeafOp))) ∈
      Tagged.outcomes (orun false o askLeaf.derivation ρ) :=
  let_request_first (f := LeafOp.ask) (fun h => by cases h)
    (ha := (.unit : LocallyNameless.Derivation LeafOp Γ₀ twoAtoms _ _))
    (.op (f := LeafOp.send) (varDerivation (Φ := LeafOp) 0 rfl)) rfl

private theorem send_run (ρ : Isotope.Semantics.BoundEnv (CVal Unit LeafOp) twoAtoms)
    (o : Oracle LeafOp) :
    orun false o sendLeaf.derivation ρ = pending LeafOp.send (ρ 0) :=
  SumProofs.orun_op_effectful (show ¬ IsPure (false : Bool) LeafOp.send from fun h => by cases h)
    (SumProofs.orun_var 0 rfl ρ)

/-- Swapping which branch makes the reply-dependent request is observed: the
first request differs under the assignment taking the left branch. -/
public theorem reply_ne_plain :
    ¬ ValidAt false (leafRawDerivation ops (fun _ => rfl) args askWhenFirst)
      (leafRawDerivation ops (fun _ => rfl) args sendWhenFirst) := by
  intro h
  let σ : Fin 2 → Bool := fun _ => true
  obtain ⟨o, ho⟩ := realize _ keys_injective σ
  have hans : ∀ i, orun false o (queryDerivation ops (fun _ => rfl) args i)
      (codeEnv twoAtoms_atomic) = pure (bval (σ i)) := fun i => by
    rw [query_run ops test_pure (fun _ => rfl) args _ i]
    exact congrArg (fun b => pure (bval b)) (ho i)
  have runs := SumProofs.orun_of_validAt pureSum o h (codeEnv twoAtoms_atomic)
  rw [leafRaw_run ops (fun _ => rfl) args _ σ hans askWhenFirst,
    leafRaw_run ops (fun _ => rfl) args _ σ hans sendWhenFirst] at runs
  have mine := ask_first (codeEnv twoAtoms_atomic) o
  change _ ∈ Tagged.outcomes (orun false o askLeaf.derivation (codeEnv twoAtoms_atomic)) at mine
  rw [show askWhenFirst.select σ = askLeaf from rfl,
    show sendWhenFirst.select σ = sendLeaf from rfl,
    send_run] at runs
  rw [runs] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · cases (CCall.mk.inj (Except.error.inj hc)).1
  · cases hc

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Example.ExampleProofs
