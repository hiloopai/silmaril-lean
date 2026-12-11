module

public import Silmaril.Logic.Lem.ToHOL.Model.Thms

/-! # Checking a standard HOL model against a linked Lem interpretation -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL

open Core

universe w

variable {F : Fragment} {tm : TypeModel} {n : Nat} {l : Layout n}

/-- Sufficient local checks. No term or sequent agreement is assumed.
The carriers of the model may live in a larger universe than the source. -/
structure Representation (b : Binding F l) (M : Model F) (δ : TyEnv n)
    (N : HOLLight.Model.{w} l.sig) where
  encode : ∀ (ρ : HOLLight.TypeValuation.{w}) {a}, Covers l.types a →
    Val δ a ≃ (HOLLight.Value N ρ (ty l.types a)).val
  bool : ∀ ρ (v : Bool), encode ρ (a := .bool) (List.nil_subset _) v = ULift.up v
  app : ∀ ρ {a c} (h : Covers l.types (.arr a c)) (f : Val δ (.arr a c)) (x : Val δ a),
    encode ρ h f (encode ρ (covers_arr.mp h).1 x) = encode ρ (covers_arr.mp h).2 (f x)
  slot : ∀ ρ {k : Nat} {r : Ref F n} (hr : b.refs[k]? = some r),
    HOLLight.ConstEval N ρ (.user k []) (ty l.types r.type)
      (encode ρ (b.covers (List.mem_of_getElem? hr)) (r.eval M δ))

/-- The canonical family supplies the certificate at every pointed assignment. -/
def Binding.representation (b : Binding F l) (M : Model F) (δ : TyEnv n) :
    Representation b M δ (b.model M δ) where
  encode ρ _ h := encode tm δ ρ h
  bool _ _ := rfl
  app ρ _ _ h := encode_apply tm δ ρ h
  slot ρ _ _ hr := b.eval_global M δ ρ hr

/-- Only the ground types in the operator table need custom conversions. -/
abbrev AtomEquiv (tm : TypeModel) (l : Layout n) (δ : TyEnv n) (N : HOLLight.Model.{w} l.sig) :=
  ∀ a ∈ l.types, Val δ a ≃ (N.typeOp (l.types.idxOf a) []).val

variable {δ : TyEnv n} {N : HOLLight.Model.{w} l.sig}

/-- Extend operator conversions contravariantly in function inputs. -/
def AtomEquiv.encode (A : AtomEquiv tm l δ N) (ρ : HOLLight.TypeValuation.{w}) :
    (a : Ty n) → Covers l.types a → Val δ a ≃ (HOLLight.Value N ρ (ty l.types a)).val
  | .bool, _ => Equiv.ulift.symm
  | .nat, _ => Equiv.ulift.symm
  | .arr a c, h => (A.encode ρ a (covers_arr.mp h).1).arrowCongr (A.encode ρ c (covers_arr.mp h).2)
  | .named _ _ _, h => A _ (h (List.mem_singleton_self _))
  | .param _, h => A _ (h (List.mem_singleton_self _))
  | .list _, h => A _ (h (List.mem_singleton_self _))
  | .prod _ _, h => A _ (h (List.mem_singleton_self _))

/-- For these structural conversions, the Boolean and application laws
are automatic. The remaining check concerns only ground constants. -/
def Representation.ofAtoms (b : Binding F l) (M : Model F) (A : AtomEquiv tm l δ N)
    (slots : ∀ ρ {k : Nat} {r : Ref F n} (hr : b.refs[k]? = some r),
      HOLLight.ConstEval N ρ (.user k []) (ty l.types r.type)
        (A.encode ρ r.type (b.covers (List.mem_of_getElem? hr)) (r.eval M δ))) :
    Representation b M δ N where
  encode ρ a h := A.encode ρ a h
  bool _ _ := rfl
  app ρ a c h f x := congrArg (fun y => A.encode ρ c (covers_arr.mp h).2 (f y))
    ((A.encode ρ a (covers_arr.mp h).1).symm_apply_apply x)
  slot := slots

end Silmaril.Logic.Lem.ToHOL
