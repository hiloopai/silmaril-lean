module

public import Silmaril.Calculi.PCF.BigStep
public import Silmaril.Prelude.Godel.Thms

/-! # Gödel codes for PCF and PCF+por

The context, expected type and parallel-or flag are supplied to the decoder.
Variables carry de Bruijn indices and applications carry the argument type.
A node uses `16 * payload + tag + 1`, with Mathlib's natural pairing for
multi-field payloads. Code zero is reserved. The byte representation is the
minimal little-endian expansion of the natural code. -/

open Silmaril.Godel (Codec)
open Silmaril.Calculi.TypedLambda Cslib.LambdaCalculus.LocallyNameless.Stlc

namespace Silmaril.Calculi.PCF.Godel

private def node (tag payload : Nat) : Nat := 16 * payload + tag + 1

private def tagOf (n : Nat) : Nat := (n - 1) % 16

private def payloadOf (n : Nat) : Nat := (n - 1) / 16

/-- Codes for ground and arrow types. -/
public def encodeTy : Ty → Nat
  | .base .nat => node 0 0
  | .base .bool => node 1 0
  | .arrow σ τ => node 2 (Nat.pair (encodeTy σ) (encodeTy τ))

private def decodeTyFuel : Nat → Nat → Option Ty
  | 0, _ => none
  | fuel + 1, n =>
    if n = 0 then none else
    match tagOf n, payloadOf n with
    | 0, 0 => some .nat
    | 1, 0 => some .bool
    | 2, children => do
      let (a, b) := Nat.unpair children
      return .arrow (← decodeTyFuel fuel a) (← decodeTyFuel fuel b)
    | _, _ => none

/-- Read a type code. The input code bounds recursive descent. -/
public def decodeTy? (n : Nat) : Option Ty := decodeTyFuel (n + 1) n

private def encodeOp {p : Bool} {as : List Ty} {τ : Ty} :
    Op p as τ → Tuple (fun _ => Nat) as → Nat
  | .zero, _ => node 3 0
  | .succ, args => node 4 args.head
  | .pred, args => node 5 args.head
  | .tt, _ => node 6 0
  | .ff, _ => node 7 0
  | .isZero, args => node 8 args.head
  | .ite _, args => node 9 (Nat.pair args.head (Nat.pair args.tail.head args.tail.tail.head))
  | .fix _, args => node 10 args.head
  | .por, args => node 11 (Nat.pair args.head args.tail.head)

/-- Codes for all constructors of intrinsically typed PCF terms. -/
public def encodeTerm {p : Bool} : {Γ : Ctx Base} → {τ : Ty} → Term p Γ τ → Nat
  | _, _, .var x => node 0 x.toNat
  | _, _, .lam t => node 1 (encodeTerm t)
  | _, _, .app (σ := σ) t u => node 2 (Nat.pair (encodeTy σ) (Nat.pair (encodeTerm t) (encodeTerm u)))
  | _, _, .op o args => encodeOp o (fun _ x => encodeTerm (args _ x))

private def atType {p : Bool} {Γ : Ctx Base} {σ : Ty} (τ : Ty) (t : Term p Γ σ) :
    Option (Term p Γ τ) :=
  if h : σ = τ then some (h ▸ t) else none

private def decodeVar {p : Bool} (Γ : Ctx Base) (τ : Ty) (n : Nat) : Option (Term p Γ τ) :=
  if h : Γ[n]? = some τ then some (.var (Var.ofGetElem? n h)) else none

private def decodeTermFuel : (fuel : Nat) → (p : Bool) → (Γ : Ctx Base) → (τ : Ty) →
    Nat → Option (Term p Γ τ)
  | 0, _, _, _, _ => none
  | fuel + 1, p, Γ, τ, n =>
    if n = 0 then none else
    let child := decodeTermFuel fuel p Γ
    match tagOf n, payloadOf n with
    | 0, index => decodeVar Γ τ index
    | 1, body =>
      match τ with
      | .base _ => none
      | .arrow σ ρ => (decodeTermFuel fuel p (σ :: Γ) ρ body).map TypedLambda.Term.lam
    | 2, fields => do
      let (argTy, terms) := Nat.unpair fields
      let σ ← decodeTy? argTy
      let (fn, arg) := Nat.unpair terms
      return .app (← child (.arrow σ τ) fn) (← child σ arg)
    | 3, 0 => atType τ Term.zero
    | 4, arg => do atType τ (Term.succ (← child .nat arg))
    | 5, arg => do atType τ (Term.pred (← child .nat arg))
    | 6, 0 => atType τ Term.tt
    | 7, 0 => atType τ Term.ff
    | 8, arg => do atType τ (Term.isZero (← child .nat arg))
    | 9, fields => do
      let (test, branches) := Nat.unpair fields
      let (yes, no) := Nat.unpair branches
      return Term.ite (← child .bool test) (← child τ yes) (← child τ no)
    | 10, arg => (child (.arrow τ τ) arg).map Term.fix
    | 11, fields =>
      match p with
      | false => none
      | true => do
        let (a, b) := Nat.unpair fields
        let t ← decodeTermFuel fuel true Γ .bool a
        let u ← decodeTermFuel fuel true Γ .bool b
        atType τ (Term.por t u)
    | _, _ => none

/-- Read a term at the supplied context, type and language flag. -/
public def decodeTerm? (p : Bool) (Γ : Ctx Base) (τ : Ty) (n : Nat) :
    Option (Term p Γ τ) := decodeTermFuel (n + 1) p Γ τ n

@[expose] public section

variable {Code : Type*} {p : Bool} {τ : Ty}

/-- Evaluation on codes, with both the program and the result required to decode. -/
def EncodedEval (codec : Codec (Closed p τ) Code) (program result : Code) : Prop :=
  ∃ t v, codec.decode? program = some t ∧ codec.decode? result = some v ∧ Eval t v

/-- A code halts if it has an encoded evaluation result. Malformed codes do not halt. -/
def EncodedHalts (codec : Codec (Closed p τ) Code) (program : Code) : Prop :=
  ∃ result, EncodedEval codec program result

end

end Silmaril.Calculi.PCF.Godel
