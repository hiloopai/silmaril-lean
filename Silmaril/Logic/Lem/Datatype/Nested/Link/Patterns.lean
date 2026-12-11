module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Methods
public import Silmaril.Logic.Lem.Pattern.Linker.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Nested.Patterns

/-! # Certified pattern views for iterated unary types -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Family.Realizes
open Core
variable {S : Family} {D : TypeModel} {h : S.Realizes D} {F : Fragment} {M : Model F}
    (c : S.Tag) (f : Pattern.Includes M h.model) {n : Nat} (σ : Fin 1 → Ty n)

theorem payload (δ : TyEnv n) (hn : S.layout.arity c ≠ 0) (x : Val δ ((S.ty 1).subst σ))
    (y : Val δ ((Payload.type (S.args c)).subst σ)) :
    x = (useOp c f σ .make).value M δ y ↔
      (useOp c f σ .test).value M δ x = true ∧ (useOp c f σ .select).value M δ x = y :=
  Proofs.payload c f σ δ hn x y

theorem literal (δ : TyEnv n) (hz : S.layout.arity c = 0) (x : Val δ ((S.ty 1).subst σ)) :
    (useOp c f σ .test).value M δ x = true ↔ x = (useOp c f σ (.literal hz)).value M δ :=
  Proofs.literal c f σ δ hz x

variable [@Pattern.Observations D]

def constructor : Pattern.Constructor M ((S.ty 1).subst σ) :=
  if hz : S.layout.arity c = 0 then
    .constant {
      value := useOp c f σ (.literal hz)
      test u := .app (useOp c f σ .test) u
      law δ ρ u := literal c f σ δ hz (u.eval M δ ρ) }
  else
    .applied (S.layout.arity c - 1) _ (useOp c f σ .make) {
      test u := .app (useOp c f σ .test) u
      select u := .app (useOp c f σ .select) u
      law δ ρ u y := payload c f σ δ hz (u.eval M δ ρ) y }

def head : Pattern.Head M n where
  arity := S.layout.arity c
  instantiate t := do
    let .named k _ args := t | none
    if one : k.arity = 1 then
      let σ : Fin 1 → Ty n := fun _ => args ⟨0, one ▸ Nat.zero_lt_one⟩
      if e : (S.ty 1).subst σ = t then return e ▸ constructor c f σ else none
    else none

end Silmaril.Logic.Lem.Datatype.Nested.Family.Realizes

namespace Silmaril.Logic.Lem.Datatype.Nested.Link.Matching
open Core Elaboration
variable {S : Family} {D : TypeModel} (h : S.Realizes D) (xs : S.Tag → String)
    (ledger : Source.Env) (t : Surface.Target)

def patterns : Pattern.Linker.Profile :=
  Pattern.Linker.Profile.on h.model (@Pattern.instObservations D) fun f ns _ R =>
    let find (k : Key) := (List.finRange S.layout.count).find? fun c => S.path ++ [xs c] == k
    { R with head? p :=
        match Adapter.ctorKey ns p >>= find with
        | some c => some (Family.Realizes.head c f)
        | none => R.head? p }

/-- The published constructors must have the same names in the same
order as the methods supplied to the pattern resolver. -/
def base : Rules where
  target := t
  basis := Basis.onWith h.model S.symbolEq
  declaration _ s d p v := p.values = List.ofFn xs ∧ Installed S ledger s d p v

def adapter : Elaboration.Adapter (base h xs ledger t) D :=
  fun r i => hooksFor h ledger r (fun p => p.values == List.ofFn xs)
    (fun _ _ _ _ _ yes ok => i.rules.2.2.1 _ _ _ _ _ ⟨beq_iff_eq.mp yes, ok⟩)

def supply {r} (i : Component (base h xs ledger t) r D) (w : World)
    (hr : w.rules = some r) (hd : w.types = D) : (patterns h xs).Evidence w.frame :=
  ⟨hd, includeThrough (i.includes hr hd) (Basis.onSelf h.model)⟩

def policy := (base h xs ledger t).union (Pattern.Linker.rulesWith (patterns h xs) t D) rfl

def withPatterns : Elaboration.Adapter (policy h xs ledger t) D :=
  Pattern.Linker.attach (adapter h xs ledger t) (patterns h xs) (supply h xs ledger t)

end Silmaril.Logic.Lem.Datatype.Nested.Link.Matching
