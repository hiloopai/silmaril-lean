module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Stop.Pure (ValidAt)
open _root_.Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool
  (boolTy QTree prodRaw prodRawDerivation queryDerivation queryTerm)

public theorem pureSum : PureSum (α := Unit) (Φ := MixOp) false := by
  intro f hf
  cases f with
  | test => exact (⟨True.intro, True.intro⟩ : SumTy (boolTy : Ty Unit))
  | split => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.product (.base ()) (.base ()) : Ty Unit))
  | send => cases hf

/-- The signature declares a pure sum result, so the product condition fails. -/
public theorem not_pureProduct : ¬ PureProduct (α := Unit) (Φ := MixOp) false :=
  fun h => (h MixOp.test rfl : False)

public theorem oneAtom_atomic : Atomic oneAtom := fun i => ⟨(), by fin_cases i; rfl⟩

public theorem keys_injective : Function.Injective fun i : Fin 1 =>
    (ops i, encode ((Free.ofSymbol (Φ := MixOp) (pe := false) (args i)).eval
      (codeEnv oneAtom_atomic))) :=
  fun i j _ => Subsingleton.elim i j

private theorem test_pure (i : Fin 1) : IsPure (false : Bool) (ops i) := rfl

/-- A query whose branches agree is redundant, with product-calling leaves. -/
public theorem constant_equiv :
    AbortEquiv false Γ₀ oneAtom (prodRaw ops args constant) sendFirst.term .unit :=
  Bool.BoolProofs.query_constant (qs := queryTerm ops args)
    (fun i => (queryDerivation ops (fun _ => rfl) args i).toHasType)
    (fun i => .op (test_pure i) (Bool.BoolProofs.symbol_pure (args i)))
    sendFirst.derivation.toHasType

private theorem orun_let₂ {n : Nat} {β : BoundCtx (Ty Unit) n} {o : Oracle MixOp}
    {a : Tm Empty MixOp n} {c : Tm Empty MixOp (n + 2)} {A B C : Ty Unit}
    (ha : Derivation MixOp Γ₀ β a (.product A B)) (hc : Derivation MixOp Γ₀ ((β.snoc A).snoc B) c C)
    (ρ : BoundEnv (CVal Unit MixOp) β) :
    orun false o (.let₂ ha hc) ρ =
      (orun false o ha ρ >>= fun ab => orun false o hc ((ρ.snoc ab.1).snoc ab.2)) :=
  rfl

/-- Splitting then continuing runs the continuation on the two codes of the
deterministic product answer. -/
private theorem split_run {n : Nat} {β : BoundCtx (Ty Unit) n} {o : Oracle MixOp}
    {a : Tm Empty MixOp n} (ha : Derivation MixOp Γ₀ β a (instrSrc (τ := Ty Unit) MixOp.split))
    {c : Tm Empty MixOp (n + 2)}
    (hc : Derivation MixOp Γ₀ ((β.snoc (.base ())).snoc (.base ())) c .unit)
    {ρ : BoundEnv (CVal Unit MixOp) β} {x : Code MixOp} (hx : orun false o ha ρ = pure x) :
    orun false o (.let₂ (A := .base ()) (B := .base ()) (.op (f := MixOp.split) ha) hc) ρ =
      orun false o hc ((ρ.snoc
        (show CVal Unit MixOp (.base ()) from Code.app MixOp.split (.inl x))).snoc
        (show CVal Unit MixOp (.base ()) from Code.app MixOp.split (.inr x))) := by
  have hop : orun false o (.op (f := MixOp.split) ha : Derivation MixOp Γ₀ β (.op MixOp.split a)
      (.product (.base ()) (.base ()))) ρ =
      pure ((show CVal Unit MixOp (.base ()) from Code.app MixOp.split (.inl x),
        show CVal Unit MixOp (.base ()) from Code.app MixOp.split (.inr x)) :
        CVal Unit MixOp (.product (.base ()) (.base ()))) :=
    SumProofs.orun_op_pure (show IsPure (false : Bool) MixOp.split from rfl) hx rfl
  refine (orun_let₂ _ _ ρ).trans ?_
  erw [hop, pure_bind]

private theorem send_slot (o : Oracle MixOp)
    (σ : BoundEnv (CVal Unit MixOp) ((oneAtom.snoc (.base ())).snoc (.base ())))
    (j : Fin 3) (hj : ((oneAtom.snoc (.base ())).snoc (.base ())).get j = .base ()) :
    orun false o (.op (f := MixOp.send) (varDerivation (Φ := MixOp) j hj)) σ =
      pending (α := Unit) MixOp.send (cast (congrArg (CVal Unit MixOp) hj) (σ j)) :=
  SumProofs.orun_op_effectful (show ¬ IsPure (false : Bool) MixOp.send from fun h => by cases h)
    (SumProofs.orun_var j hj σ)

private theorem pending_inj {f : MixOp} {x y : CVal Unit MixOp (instrSrc (τ := Ty Unit) f)}
    (h : pending (α := Unit) f x = pending f y) : x = y := by
  have mine := (MixedProofs.mem_pending (f := f) (x := x) (r := .error ⟨f, x⟩) (w := 1)).mpr
    (.inl ⟨rfl, rfl⟩)
  rw [h] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · exact eq_of_heq (CCall.mk.inj (Except.error.inj hc)).2
  · cases hc

/-- Exchanging the branches is observed: the two components of the pure
product answer are distinct codes. -/
public theorem swap_ne :
    ¬ ValidAt false (prodRawDerivation ops (fun _ => rfl) args firstWhen)
      (prodRawDerivation ops (fun _ => rfl) args secondWhen) := by
  intro h
  let σ : Fin 1 → _root_.Bool := fun _ => true
  obtain ⟨o, ho⟩ := Bool.BoolProofs.realize _ keys_injective σ
  have hans : ∀ i, orun false o (queryDerivation ops (fun _ => rfl) args i)
      (codeEnv oneAtom_atomic) = pure (Bool.BoolProofs.bval (σ i)) := fun i => by
    rw [Bool.BoolProofs.query_run ops test_pure (fun _ => rfl) args _ i]
    exact congrArg (fun b => pure (Bool.BoolProofs.bval b)) (ho i)
  have runs := SumProofs.orun_of_validAt pureSum o h (codeEnv oneAtom_atomic)
  rw [ProdCallsProofs.prodRaw_run ops (fun _ => rfl) args _ σ hans firstWhen,
    ProdCallsProofs.prodRaw_run ops (fun _ => rfl) args _ σ hans secondWhen] at runs
  have first := (split_run (varDerivation (Φ := MixOp) 0 rfl)
    (.op (f := MixOp.send) (varDerivation (Φ := MixOp) 1 rfl))
    (SumProofs.orun_var 0 rfl (codeEnv oneAtom_atomic))).trans (send_slot o _ 1 rfl)
  have second := (split_run (varDerivation (Φ := MixOp) 0 rfl)
    (.op (f := MixOp.send) (varDerivation (Φ := MixOp) 0 rfl))
    (SumProofs.orun_var 0 rfl (codeEnv oneAtom_atomic))).trans (send_slot o _ 0 rfl)
  have values := pending_inj (first.symm.trans (runs.trans second))
  have codes : Code.app MixOp.split (.inl (cast (congrArg (CVal Unit MixOp) rfl)
        (codeEnv oneAtom_atomic 0))) =
      Code.app MixOp.split (.inr (cast (congrArg (CVal Unit MixOp) rfl)
        (codeEnv oneAtom_atomic 0))) := values
  cases (Code.app.inj codes).2

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls.Example.ExampleProofs
