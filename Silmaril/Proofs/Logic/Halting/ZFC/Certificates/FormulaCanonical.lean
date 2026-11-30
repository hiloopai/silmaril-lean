module

public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Defs
import Init.Omega

public section

namespace Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel

open Silmaril.Logic.Halting.ZFC.Certificates.Godel
open Silmaril.Logic.SetTheory.Inductive

private theorem reconstructed {code tag payload : Nat} (fields : unpack code = (tag, payload)) :
    node tag payload = code := by
  have tagEq : code % 32 = tag := congrArg Prod.fst fields
  have payloadEq : code / 32 = payload := congrArg Prod.snd fields
  unfold node
  omega

private theorem decodeName_value {n index : Nat} {x : Fin n}
    (h : decodeName n index = some x) : encodeName x = index := by
  unfold decodeName at h
  split at h
  · cases h
    rfl
  · contradiction

private theorem decodeFormulaFuel_canonical (fuel : Nat) {n code : Nat} {p : Formula n}
    (h : decodeFormulaFuel fuel n code = some p) : encodeFormula p = code := by
  induction fuel generalizing n code p with
  | zero => simp [decodeFormulaFuel] at h
  | succ fuel ih =>
    have atom {tag fields : Nat} {build : Term n → Term n → Formula n}
        (shape : ∀ x y, encodeFormula (build x y) = node tag (Nat.pair (encodeName x) (encodeName y)))
        (read : unpack code = (tag, fields))
        (parsed : ((decodeName n fields.unpair.1).bind fun x =>
          (decodeName n fields.unpair.2).bind fun y => some (build x y)) = some p) :
        encodeFormula p = code := by
      obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp parsed
      obtain ⟨y, hy, built⟩ := Option.bind_eq_some_iff.mp rest
      cases built
      rw [shape, decodeName_value hx, decodeName_value hy, Nat.pair_unpair]
      exact reconstructed read
    have unary {scope tag child : Nat} {build : Formula scope → Formula n}
        (shape : ∀ q, encodeFormula (build q) = node tag (encodeFormula q))
        (read : unpack code = (tag, child))
        (parsed : ((decodeFormulaFuel fuel scope child).bind fun q => some (build q)) = some p) :
        encodeFormula p = code := by
      obtain ⟨q, hq, built⟩ := Option.bind_eq_some_iff.mp parsed
      cases built
      rw [shape, ih hq]
      exact reconstructed read
    have binary {tag fields : Nat} {build : Formula n → Formula n → Formula n}
        (shape : ∀ q r, encodeFormula (build q r) = node tag (Nat.pair (encodeFormula q) (encodeFormula r)))
        (read : unpack code = (tag, fields))
        (parsed : ((decodeFormulaFuel fuel n fields.unpair.1).bind fun q =>
          (decodeFormulaFuel fuel n fields.unpair.2).bind fun r => some (build q r)) = some p) :
        encodeFormula p = code := by
      obtain ⟨q, hq, rest⟩ := Option.bind_eq_some_iff.mp parsed
      obtain ⟨r, hr, built⟩ := Option.bind_eq_some_iff.mp rest
      cases built
      rw [shape, ih hq, ih hr, Nat.pair_unpair]
      exact reconstructed read
    rw [decodeFormulaFuel] at h
    split at h
    next _ read =>
      cases h
      exact reconstructed read
    next _ fields read => exact atom (build := Formula.eq) (fun _ _ => rfl) read h
    next _ fields read => exact atom (build := Formula.mem) (fun _ _ => rfl) read h
    next _ child read => exact unary (build := Formula.neg) (fun _ => rfl) read h
    next _ fields read => exact binary (build := Formula.imp) (fun _ _ => rfl) read h
    next _ fields read => exact binary (build := Formula.iff) (fun _ _ => rfl) read h
    next _ fields read => exact binary (build := Formula.conj) (fun _ _ => rfl) read h
    next _ fields read => exact binary (build := Formula.disj) (fun _ _ => rfl) read h
    next _ child read => exact unary (build := Formula.all) (fun _ => rfl) read h
    next _ child read => exact unary (build := Formula.ex) (fun _ => rfl) read h
    next => contradiction

theorem encodeFormula_of_decode {n code : Nat} {p : Formula n}
    (h : decodeFormula n code = some p) : encodeFormula p = code :=
  decodeFormulaFuel_canonical (code + 1) h

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
