module

public import Silmaril.Calculi.PCF.Godel.Defs
import all Silmaril.Calculi.PCF.Godel.Defs
import Init.Omega

namespace Silmaril.Proofs.Calculi.PCF.Godel

open Silmaril.Calculi.PCF Silmaril.Calculi.PCF.Godel
open Silmaril.Calculi.TypedLambda Cslib.LambdaCalculus.LocallyNameless.Stlc

@[local simp] private theorem node_ne_zero (tag payload : Nat) : node tag payload ≠ 0 := by
  unfold node
  omega

@[local simp] private theorem tagOf_node {tag : Nat} (h : tag < 16) (payload : Nat) :
    tagOf (node tag payload) = tag := by
  unfold tagOf node
  omega

@[local simp] private theorem payloadOf_node {tag : Nat} (h : tag < 16) (payload : Nat) :
    payloadOf (node tag payload) = payload := by
  unfold payloadOf node
  omega

private theorem belowNode {tag payload fuel child : Nat} (h : node tag payload < fuel + 1)
    (hc : child ≤ payload) : child < fuel := by
  unfold node at h
  omega

private theorem decodeTyFuel_encode (τ : Ty) {fuel : Nat} (h : encodeTy τ < fuel) :
    decodeTyFuel fuel (encodeTy τ) = some τ := by
  induction τ generalizing fuel with
  | base b =>
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ fuel => cases b <;> simp [encodeTy, decodeTyFuel]
  | arrow σ τ ihσ ihτ =>
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ fuel =>
      have hσ := ihσ (belowNode h (Nat.left_le_pair (encodeTy σ) (encodeTy τ)))
      have hτ := ihτ (belowNode h (Nat.right_le_pair (encodeTy σ) (encodeTy τ)))
      simp [encodeTy, decodeTyFuel, hσ, hτ]

public theorem decodeTy_encode (τ : Ty) : decodeTy? (encodeTy τ) = some τ :=
  decodeTyFuel_encode τ (Nat.lt_succ_self _)

@[local simp] private theorem atType_self {p : Bool} {Γ : Ctx Base} {τ : Ty}
    (t : Term p Γ τ) : atType τ t = some t := by
  simp [atType]

@[local simp] private theorem decodeVar_toNat {p : Bool} {Γ : Ctx Base} {τ : Ty}
    (x : Var Γ τ) : decodeVar (p := p) Γ τ x.toNat = some (.var x) := by
  rw [decodeVar, dite_eq_left x.get_toNat]
  rw [show Var.ofGetElem? x.toNat x.get_toNat = x from Var.toNat_injective (Var.toNat_ofGetElem? ..)]

private theorem decodeTermFuel_encode {p : Bool} {Γ : Ctx Base} {τ : Ty}
    (t : Term p Γ τ) {fuel : Nat} (h : encodeTerm t < fuel) :
    decodeTermFuel fuel p Γ τ (encodeTerm t) = some t := by
  refine (Silmaril.Calculi.TypedLambda.Term.rec (S := sig p)
    (motive := fun Γ τ t => ∀ {fuel}, encodeTerm t < fuel →
      decodeTermFuel fuel p Γ τ (encodeTerm t) = some t)
    ?_ ?_ ?_ ?_ t) h
  · intro Γ τ x fuel h
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ fuel => simp [encodeTerm, decodeTermFuel]
  · intro Γ σ τ t ih fuel h
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ fuel =>
      have hb := ih (belowNode h (Nat.le_refl (encodeTerm t)))
      simp [encodeTerm, decodeTermFuel, hb]
  · intro Γ σ τ t u iht ihu fuel h
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ fuel =>
      have nested := Nat.right_le_pair (encodeTy σ) (Nat.pair (encodeTerm t) (encodeTerm u))
      have ht := iht (belowNode h ((Nat.left_le_pair _ _).trans nested))
      have hu := ihu (belowNode h ((Nat.right_le_pair _ _).trans nested))
      simp [encodeTerm, decodeTermFuel, decodeTy_encode, ht, hu]
  · intro Γ as τ o args ih fuel h
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ fuel =>
      cases o with
      | zero =>
        rw [Tuple.eq_nil args]
        simp [encodeTerm, encodeOp, decodeTermFuel]
      | succ =>
        have ha := ih _ Var.zero (belowNode h (Nat.le_refl (encodeTerm args.head)))
        simp [encodeTerm, encodeOp, decodeTermFuel, Tuple.head, ha]
        exact Tuple.single_head args
      | pred =>
        have ha := ih _ Var.zero (belowNode h (Nat.le_refl (encodeTerm args.head)))
        simp [encodeTerm, encodeOp, decodeTermFuel, Tuple.head, ha]
        exact Tuple.single_head args
      | tt =>
        rw [Tuple.eq_nil args]
        simp [encodeTerm, encodeOp, decodeTermFuel]
      | ff =>
        rw [Tuple.eq_nil args]
        simp [encodeTerm, encodeOp, decodeTermFuel]
      | isZero =>
        have ha := ih _ Var.zero (belowNode h (Nat.le_refl (encodeTerm args.head)))
        simp [encodeTerm, encodeOp, decodeTermFuel, Tuple.head, ha]
        exact Tuple.single_head args
      | ite τ =>
        let test := encodeTerm args.head
        let yes := encodeTerm args.tail.head
        let no := encodeTerm args.tail.tail.head
        have nested := Nat.right_le_pair test (Nat.pair yes no)
        have ht := ih _ Var.zero (belowNode h (Nat.left_le_pair test (Nat.pair yes no)))
        have hy := ih _ (.succ .zero) (belowNode h ((Nat.left_le_pair yes no).trans nested))
        have hn := ih _ (.succ (.succ .zero)) (belowNode h ((Nat.right_le_pair yes no).trans nested))
        simp [encodeTerm, encodeOp, decodeTermFuel, Tuple.head, Tuple.tail, ht, hy, hn]
        exact (congrArg (Tuple.cons args.head) (Tuple.eta₂ args.tail).symm).trans
          (Tuple.cons_head_tail args)
      | fix τ =>
        have ha := ih _ Var.zero (belowNode h (Nat.le_refl (encodeTerm args.head)))
        simp [encodeTerm, encodeOp, decodeTermFuel, Tuple.head, ha]
        exact Tuple.single_head args
      | por =>
        let left := encodeTerm args.head
        let right := encodeTerm args.tail.head
        have hl := ih _ Var.zero (belowNode h (Nat.left_le_pair left right))
        have hr := ih _ (.succ .zero) (belowNode h (Nat.right_le_pair left right))
        simp [encodeTerm, encodeOp, decodeTermFuel, Tuple.head, Tuple.tail, hl, hr]
        exact (Tuple.eta₂ args).symm

public theorem decodeTerm_encode {p : Bool} {Γ : Ctx Base} {τ : Ty} (t : Term p Γ τ) :
    decodeTerm? p Γ τ (encodeTerm t) = some t :=
  decodeTermFuel_encode t (Nat.lt_succ_self _)

end Silmaril.Proofs.Calculi.PCF.Godel
