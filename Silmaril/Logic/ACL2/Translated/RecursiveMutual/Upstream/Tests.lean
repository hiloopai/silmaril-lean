module

import Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Thms
import Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Book
import Silmaril.Logic.ACL2.Recursive.Admitted.Thms
import Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.After
import Silmaril.Logic.ACL2.Recursive.Transport.Thms
import Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Calls

namespace Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream

#print axioms accepted
#print axioms terminates
#print axioms guard_table
#print axioms callee_bodies
#print axioms memberLaw
#print axioms evens_equation
#print axioms odds_equation
#print axioms evens_verified
#print axioms odds_verified
#print axioms evens_guarded
#print axioms odds_guarded
#print axioms member_guard_iff
#print axioms mutual_step
#print axioms mutual_activations_wf
#print axioms mutual_activations
#print axioms evens_activates_odds
#print axioms stuck_arg_eq
#print axioms stuck_rejected

-- The admitted block as one world event, and a following book.
#print axioms Recursive.AdmittedBlock.terminates
#print axioms Recursive.AdmittedBlock.equation_mem
#print axioms Recursive.AdmittedBlock.models
#print axioms Recursive.AdmittedBlock.checked
#print axioms Recursive.AdmittedBlock.book_expand
#print axioms atomic
#print axioms equations_mem
#print axioms worldModel_interpret
#print axioms worldModel_reduct
#print axioms world_models
#print axioms world_guarded
#print axioms odds_term
#print axioms skipEvensProof
#print axioms skipEvens_from_equations
#print axioms development
#print axioms development_checked
#print axioms development_model
#print axioms stuck_not_admitted
#print axioms stuck_members_alone

-- `Block.extendWorld` is not gated by admission: the edited clique still extends the world as a
-- bare block. The gate is `AdmittedBlock`, which the edited clique cannot inhabit.
example : World := stuckBlock.extendWorld World.initial (fun _ => rfl)

-- The block moved after a preceding book.
#print axioms Recursive.Body.toTerm_mapOld
#print axioms Recursive.Block.equation_mapOld
#print axioms Recursive.Body.callsSatisfy_mapOld
#print axioms Recursive.Body.evalWith_mapOld
#print axioms Recursive.Block.terminatesBy_mapOld
#print axioms Recursive.Block.interpretBy_mapOld
#print axioms Recursive.Block.modelBy_mapOld_reduct
#print axioms membersFresh
#print axioms after_checked
#print axioms after_body
#print axioms after_equations
#print axioms pair_equation_mem
#print axioms after_models
#print axioms after_model

-- Collisions are side conditions, not chosen away. A preceding definition named SIL-EVENS breaks
-- member freshness; a preceding theorem named SIL-ODDS breaks theorem-name freshness.
def collidingWorld : World := World.initial.define (name := evensName) ⟨rfl, rfl⟩ pairBody

example : ¬ block.MembersFreshIn collidingWorld.signature := fun fresh => by
  have collision := fresh (k := 1) evensSelf.property
  contradiction

-- The colliding world names no theorems, so only the function-name requirement fails there.
example (name : Name) : collidingWorld.theoremAt name = none := rfl

def theoremWorld : World := prefixWorld.addTheorem oddsName ⟨rfl, rfl⟩ ⟨0, .truth⟩ .truth

example : ¬ blockAfter.TheoremNamesFresh theoremWorld := fun fresh => by
  have collision := fresh (k := 1) oddsSelf.property
  contradiction

-- The theorem world keeps `prefixWorld`'s signature, where the members are fresh, so only the
-- theorem-name requirement fails there.
example : block.MembersFreshIn theoremWorld.signature := membersFresh

-- A recursive definition calling the preceding book's SIL-PAIR.
#print axioms Translated.Recursive.oldCallWith_sound
#print axioms Translated.Recursive.oldTermWith_sound
#print axioms Translated.Recursive.lowerBodyWith_sound
#print axioms Translated.Recursive.lowerBodyWith_guards
#print axioms pairs_needs_calls
#print axioms prefix_models
#print axioms pair_from_book
#print axioms pairsLaws
#print axioms pairsMemberLaw
#print axioms pairs_equation
#print axioms pairs_cons
#print axioms pairs_checked
#print axioms pairs_models
#print axioms pairs_preserves_pair
#print axioms no_pair_member
#print axioms pairs_member_guards
#print axioms Translated.Recursive.lowerBodyWith_oldGuards
#print axioms pairs_old_guards
#print axioms pair_guard_reached
#print axioms strong_rejected
#print axioms untaken_branch

section OldCalls

open Translated Translated.Recursive

def unknownName : Name := ⟨"ACL2", "SIL-UNKNOWN"⟩

-- An old call needs the name in the old signature: SIL-UNKNOWN is declared by the source only.
def unknownSource : Signature := ⟨fun f => if f = unknownName then some 1 else none⟩
example : oldTermWith callProfile ((lower unknownSource [xName]
    (.call unknownName (RawArgs.ofList [.var xName]))).get rfl) = none := rfl

-- An old call needs the old signature's arity: SIL-PAIR is unary in `prefixWorld`.
def binaryPairSource : Signature := ⟨fun f => if f = pairName then some 2 else none⟩
example : oldTermWith callProfile ((lower binaryPairSource [xName]
    (.call pairName (RawArgs.ofList [.var xName, .var xName]))).get rfl) = none := rfl

-- Reserved names never become old calls, at any arity, even when both signatures declare them there.
def reservedOld : Signature :=
  ⟨fun f => if f = eqName ∨ f = endpName then some 1 else if f = carName then some 2 else none⟩
def reservedProfile : Profile := ⟨reservedOld, false, none, true⟩
example : oldTermWith reservedProfile ((lower reservedOld [xName]
    (.call eqName (RawArgs.ofList [.var xName]))).get rfl) = none := rfl
example : oldTermWith reservedProfile ((lower reservedOld [xName]
    (.call carName (RawArgs.ofList [.var xName, .var xName]))).get rfl) = none := rfl
example : oldTermWith reservedProfile ((lower reservedOld [xName]
    (.call endpName (RawArgs.ofList [.var xName]))).get rfl) = none := rfl

-- BINARY-+: `lower` always makes it the built-in primitive, which only `plus` lowers. A hand-built
-- external callee with that name is reserved too.
def plusOld : Signature := ⟨fun f => if f = Primitive.binaryAdd.name then some 2 else none⟩
def plusSymbol : plusOld.Symbol 2 := ⟨Primitive.binaryAdd.name, rfl⟩
def plusSum : Checked plusOld [xName]
    (.call Primitive.binaryAdd.name (RawArgs.ofList [.var xName, .var xName])) :=
  (lower plusOld [xName] (.call Primitive.binaryAdd.name (RawArgs.ofList [.var xName, .var xName]))).get rfl
example : oldTermWith (⟨plusOld, false, some plusSymbol, true⟩ : Profile) plusSum =
    some (.app plusSymbol (Fin.cases (.var 0) (Fin.cases (.var 0) Fin.elim0))) := rfl
example : oldTermWith (⟨plusOld, false, none, true⟩ : Profile) plusSum = none := rfl
example : oldTermWith (⟨plusOld, false, none, true⟩ : Profile)
    (Checked.call (S := plusOld) (scope := [xName]) (name := Primitive.binaryAdd.name)
      (actuals := RawArgs.ofList [.var xName, .var xName]) (.external rfl)
      (.cons (.var ⟨0, by decide⟩ rfl) (.cons (.var ⟨0, by decide⟩ rfl) .nil))) = none := rfl

-- A successful binary old call: SIL-JOIN, declared at arity two by both signatures.
def joinName : Name := ⟨"ACL2", "SIL-JOIN"⟩
def joinSignature : Signature := ⟨fun f => if f = joinName then some 2 else none⟩
def joinSymbol : joinSignature.Symbol 2 := ⟨joinName, rfl⟩
def joinProfile : Profile := ⟨joinSignature, false, none, true⟩
def joinCall : Checked joinSignature [xName] (.call joinName (RawArgs.ofList [.var xName, .var xName])) :=
  (lower joinSignature [xName] (.call joinName (RawArgs.ofList [.var xName, .var xName]))).get rfl
def joinTerm : Term joinSignature 1 := .app joinSymbol (Fin.cases (.var 0) (Fin.cases (.var 0) Fin.elim0))
example : oldTermWith joinProfile joinCall = some joinTerm := rfl

def joinInterp : ∀ {n}, joinSignature.Symbol n → (Fin n → Standard.Object) → Standard.Object :=
  fun {n} _ args => if h : 1 < n then .cons (args ⟨0, by omega⟩) (args ⟨1, h⟩) else .nil

theorem joinLaws : Laws joinProfile (fun f args => joinInterp f args) joinInterp where
  consp declared _ := absurd declared (by decide)
  cdr declared _ := absurd declared (by decide)
  car declared _ := absurd declared (by decide)
  eq declared _ := absurd declared (by decide)
  equal declared _ := absurd declared (by decide)
  endp declared _ := absurd declared (by decide)
  plus _ hp _ := by cases hp
  old _ := fun _ _ _ => rfl

-- Its value, through the generic soundness theorem: `(sil-join x x)` is `(cons x x)` here.
example (x : Standard.Object) :
    joinTerm.eval (Standard.objectModel joinSignature joinInterp) (fun _ => x) = .cons x x :=
  (oldTermWith_sound joinProfile _ joinInterp joinLaws (fun _ => x) joinCall joinTerm rfl).trans rfl

-- Member/old collisions are not rejected by the lowerer, which resolves members first: with SIL-PAIR
-- as a member, `(sil-pair (car x))` lowers to a member call. `Block.fresh` rejects it instead:
-- `no_pair_member`.
example : (lowerBodyWith callProfile (Signature.empty.add pairName 1) ((lower sourceSignature [xName]
    (.call pairName (RawArgs.ofList [.call carName (RawArgs.ofList [.var xName])]))).get rfl)).isSome =
      true := rfl

-- The primitive dispatch comes first: with CAR declared in the old signature, `(car x)` is still the
-- primitive `.car`, not an old call.
def carOld : Signature := ⟨fun f => if f = carName then some 1 else none⟩
def carSource : Signature := ⟨fun f => if f = carName then some 1 else none⟩
example : oldTermWith (⟨carOld, false, none, true⟩ : Profile) ((lower carSource [xName]
    (.call carName (RawArgs.ofList [.var xName]))).get rfl) = some (.car (.var 0)) := rfl

-- The declared call itself lowers to the typed `.app` of SIL-PAIR.
example : oldTermWith callProfile ((lower sourceSignature [xName]
    (.call pairName (RawArgs.ofList [.var xName]))).get rfl) =
      some (.app pairSymbol (Fin.cases (.var 0) Fin.elim0)) := rfl

end OldCalls

end Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream
