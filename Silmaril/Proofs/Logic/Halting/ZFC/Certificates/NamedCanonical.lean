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


private theorem decodeNamedFuel_canonical (fuel : Nat) {k code : Nat}
    {p : Named.Formula (Fin k)} (h : decodeNamedFuel fuel k code = some p) :
    encodeNamed p = code := by
  induction fuel generalizing k code p with
  | zero => simp [decodeNamedFuel] at h
  | succ fuel ih =>
    have paired {tag fields : Nat} {α β : Type} {a : Option α} {b : Option β}
        {build : α → β → Named.Formula (Fin k)} {encodeA : α → Nat} {encodeB : β → Nat}
        (left : ∀ {x}, a = some x → encodeA x = fields.unpair.1)
        (right : ∀ {y}, b = some y → encodeB y = fields.unpair.2)
        (shape : ∀ x y, encodeNamed (build x y) = node tag (Nat.pair (encodeA x) (encodeB y)))
        (read : unpack code = (tag, fields))
        (parsed : (a.bind fun x => b.bind fun y => some (build x y)) = some p) :
        encodeNamed p = code := by
      obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp parsed
      obtain ⟨y, hy, built⟩ := Option.bind_eq_some_iff.mp rest
      cases built
      rw [shape, left hx, right hy, Nat.pair_unpair]
      exact reconstructed read
    rw [decodeNamedFuel] at h
    split at h
    next _ fields read =>
      exact paired (build := Named.Formula.eq) decodeName_value decodeName_value
        (fun _ _ => rfl) read h
    next _ fields read =>
      exact paired (build := Named.Formula.mem) decodeName_value decodeName_value
        (fun _ _ => rfl) read h
    next _ child read =>
      obtain ⟨q, hq, built⟩ := Option.bind_eq_some_iff.mp h
      cases built
      rw [encodeNamed, ih hq]
      exact reconstructed read
    next _ fields read => exact paired (build := Named.Formula.imp) ih ih (fun _ _ => rfl) read h
    next _ fields read => exact paired (build := Named.Formula.iff) ih ih (fun _ _ => rfl) read h
    next _ fields read => exact paired (build := Named.Formula.conj) ih ih (fun _ _ => rfl) read h
    next _ fields read => exact paired (build := Named.Formula.disj) ih ih (fun _ _ => rfl) read h
    next _ fields read =>
      exact paired (build := Named.Formula.all) decodeName_value ih
        (fun _ _ => rfl) read h
    next _ fields read =>
      exact paired (build := Named.Formula.ex) decodeName_value ih
        (fun _ _ => rfl) read h
    next => contradiction

theorem encodeNamed_of_decode {k code : Nat} {p : Named.Formula (Fin k)}
    (h : decodeNamed k code = some p) : encodeNamed p = code :=
  decodeNamedFuel_canonical (code + 1) h

end Silmaril.Proofs.Logic.Halting.ZFC.Certificates.Godel
