module

public import Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.After
public import Silmaril.Logic.ACL2.Translated.Recursive.Thms
import Silmaril.Logic.ACL2.OrdinalAdmission.Thms

@[expose] public section

/-!
A recursive definition that calls the preceding book's SIL-PAIR.

```
(defun sil-pairs (x)
  (if (endp x) 'nil (cons (sil-pair (car x)) (sil-pairs (cdr x)))))
```

The body is written here as translated syntax; it is a toy, not an ACL2 export. It follows
`prefixBook` from `Upstream/After.lean`, which defines `(sil-pair (x) (cons x x))`.

- **Lowering:** `callProfile` is the list profile over `prefixWorld`'s signature with `calls`. The
  call `(sil-pair (car x))` is not a member call, so it lowers as an old term, the typed call
  `.app` of SIL-PAIR at the arity `prefixWorld` declares. It sits in the CONS context beside the
  recursive call.
- **Source equation:** the checked body, evaluated under the source interpretation, is the admitted
  value (`pairs_equation`, from `lowerBodyWith_sound` with the old-call law). On a cons it is
  `(cons (cons a a) (sil-pairs d))` (`pairs_cons`).
- **Admission:** the existing CDR certificate `.ite (.apply [.base, .cdr 0]) .base` is accepted by
  evaluation, and the block is an `AdmittedBlock` over `prefixWorld`.
- **World:** the development, `prefixBook` and then the admitted block, is checked. Its admitted
  model restricts to the preceding model, so SIL-PAIR keeps its interpretation and its equation.
- **Law:** the `old` law ties SIL-PAIR to `(cons x x)`, which `prefixBook`'s definition forces in
  every object model of `prefixWorld` (`pair_from_book`).
- **Collisions:** the lowerer resolves member names first; an old/member collision is rejected when
  the block is built (`Block.fresh`; `no_pair_member`).
- **Guards:** `lowerBodyWith_guards` applies unchanged and concludes member guards only: SIL-PAIRS's
  own guard at its recursive call (`pairs_member_guards`). SIL-PAIR's guard at the old calls the
  lowered body reaches comes from the separate old-call bridge `lowerBodyWith_oldGuards`
  (`pairs_old_guards`, `pair_guard_reached`). Both are facts about the source guard table at source
  values; the world has no guard table. Untaken branches are not claimed (`untaken_branch`), and a
  strengthened helper guard is rejected by the obligation (`strong_rejected`).
-/

namespace Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream

open CategoryTheory Standard Guards Translated.Recursive

def pairsName : Name := ⟨"ACL2", "SIL-PAIRS"⟩
def xName : Name := ⟨"ACL2", "X"⟩

def pairsFormals : List Name := [xName]

def pairsSource : Raw := .ite
  (.call endpName (RawArgs.ofList [.var xName]))
  (.quote (.symbol ⟨"COMMON-LISP", "NIL"⟩))
  (.call Primitive.cons.name (RawArgs.ofList [
    .call pairName (RawArgs.ofList [.call carName (RawArgs.ofList [.var xName])]),
    .call pairsName (RawArgs.ofList [.call cdrName (RawArgs.ofList [.var xName])])]))

def sourceNames : List Name := [endpName, carName, cdrName, conspName, pairName, pairsName]

/-- The source declares the list functions, SIL-PAIR and SIL-PAIRS, each unary. -/
def sourceSignature : Signature := ⟨fun f => if f ∈ sourceNames then some 1 else none⟩

def pairsChecked : Checked sourceSignature pairsFormals pairsSource :=
  (lower sourceSignature pairsFormals pairsSource).get rfl

/-- The list profile over `prefixWorld`'s signature, with calls to its symbols. -/
def callProfile : Profile := ⟨prefixWorld.signature, false, none, true⟩

def pairsMembers : Signature := Signature.empty.add pairsName 1

def pairsLowered : Recursive.Body prefixWorld.signature pairsMembers 1 :=
  (lowerBodyWith callProfile pairsMembers pairsChecked).get rfl

/-- Without `calls`, the same body does not lower: SIL-PAIR is not an old term of the list
profile. -/
theorem pairs_needs_calls :
    lowerBodyWith ⟨prefixWorld.signature, false, none, false⟩ pairsMembers pairsChecked = none := rfl

theorem pairs_arity {k : Nat} (f : pairsMembers.Symbol k) : 1 = k := by
  have h := f.property
  change (if f.val = pairsName then some 1 else none) = some k at h
  split at h
  · exact Option.some.inj h
  · cases h

def pairsBlock : Recursive.Block prefixWorld.signature where
  members := pairsMembers
  fresh {name k} h := by
    have h' := h
    change (if name = pairsName then some 1 else none) = some k at h'
    split at h'
    · rename_i same; subst same; rfl
    · cases h'
  body f := pairs_arity f ▸ pairsLowered

def pairsSelf : pairsBlock.members.Symbol 1 := ⟨pairsName, rfl⟩

def pairsAdmitted : Recursive.AdmittedBlock prefixWorld where
  block := pairsBlock
  fresh _ := rfl
  argument f := (0 : Fin 1).cast (pairs_arity f)
  certificate _ := .ite (.apply [.base, .cdr 0]) .base
  accepted := by
    intro k f
    have same := pairs_arity f
    subst same
    rfl

/-! The preceding model: SIL-PAIR is `(cons x x)`. -/

def pairInterp : ∀ {n}, prefixWorld.signature.Symbol n → (Fin n → Object) → Object :=
  fun {n} _ args => if h : 0 < n then .cons (args ⟨0, h⟩) (args ⟨0, h⟩) else .nil

def prefixModel : Model prefixWorld.signature := objectModel prefixWorld.signature pairInterp

theorem prefix_symbol {k : Nat} (f : prefixWorld.signature.Symbol k) : f.val = pairName ∧ k = 1 := by
  have h := f.property
  change (if f.val = pairName then some 1 else none) = some k at h
  split at h
  · exact ⟨‹_›, (Option.some.inj h).symm⟩
  · cases h

/-- The preceding model satisfies SIL-PAIR's definition. -/
theorem prefix_models : prefixWorld.Models prefixModel := by
  rintro p (⟨n, f, t, body, rfl⟩ | ⟨name, named⟩)
  · obtain ⟨fv, fp⟩ := f
    obtain ⟨same, arity⟩ := prefix_symbol ⟨fv, fp⟩
    change fv = pairName at same
    subst same arity
    have defined : some (pairBody.map toPrefix) = some t :=
      (World.initial.presentation.define_body_new pairFresh.1 pairBody).symm.trans body
    cases defined
    exact (Sentence.holds_eq prefixModel _ _).mpr fun _ => rfl
  · cases named

/-- The old-call law is forced by `prefixBook`: in any object model of `prefixWorld`, SIL-PAIR is
`(cons x x)`, by its definition. `pairInterp` is one such model (`prefix_models`). -/
theorem pair_from_book (interp : ∀ {n}, prefixWorld.signature.Symbol n → (Fin n → Object) → Object)
    (models : prefixWorld.Models (objectModel prefixWorld.signature interp)) (x : Object) :
    interp pairSymbol (fun _ => x) = .cons x x :=
  (Sentence.holds_eq _ _ _).mp (models _ (Or.inl pair_mem)) (fun _ => x)

/-! The source interpretation and the laws. -/

theorem pairsTerminates :
    OrdinalAdmission.Terminates pairsBlock prefixModel (pairsAdmitted.ordinalMeasure objectCdrSize) :=
  pairsAdmitted.terminates (M := prefixModel) objectCdrSize

def pairsTotal (args : Fin 1 → Object) : Object := pairsTerminates.interpret ⟨1, pairsSelf, args⟩

def sourceUnary (x : Object) (name : Name) : Object :=
  if name = endpName then Object.ofBool (!x.consp)
  else if name = carName then x.car
  else if name = cdrName then x.cdr
  else if name = conspName then Object.ofBool x.consp
  else if name = pairName then .cons x x
  else if name = pairsName then pairsTotal (fun _ => x)
  else Object.nil

def sourceInterp : Interpretation sourceSignature := fun {n} f args =>
  if h : n = 1 then sourceUnary (args ((0 : Fin 1).cast h.symm)) f.val else Object.nil

theorem source_arity {k : Nat} {name : Name} (declared : sourceSignature.arity name = some k) :
    k = 1 := by
  change (if name ∈ sourceNames then some 1 else none) = some k at declared
  split at declared
  · exact (Option.some.inj declared).symm
  · cases declared

theorem pairsLaws : Laws callProfile sourceInterp prefixModel.interpret where
  consp _ _ := rfl
  cdr _ _ := rfl
  car _ _ := rfl
  eq declared _ := absurd declared (by decide)
  equal declared _ := absurd declared (by decide)
  endp _ _ := rfl
  plus _ hp _ := by cases hp
  old _ {k} f declared args := by
    obtain ⟨fv, fp⟩ := f
    obtain ⟨same, arity⟩ := prefix_symbol ⟨fv, fp⟩
    change fv = pairName at same
    subst same arity
    rfl

theorem only_zero (i : Fin 1) : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)

theorem pairsMemberLaw : MemberLaw sourceInterp (fun state => pairsTerminates.interpret state) := by
  intro k f declared values
  have same := pairs_arity f
  subst same
  have named : f = pairsSelf := Subtype.ext (by
    have h := f.property
    change (if f.val = pairsName then some 1 else none) = some 1 at h
    split at h
    · assumption
    · cases h)
  subst named
  change pairsTotal (fun _ => values ((0 : Fin 1).cast rfl)) = pairsTerminates.interpret ⟨1, pairsSelf, values⟩
  congr 3
  funext i
  rw [only_zero i]
  rfl

/-- The source equation: the checked body, under the source interpretation, is the admitted value. -/
theorem pairs_equation (env : Fin pairsFormals.length → Object) :
    pairsChecked.eval sourceInterp env = pairsTotal env := by
  rw [← lowerBodyWith_sound callProfile sourceInterp prefixModel.interpret
    (fun state => pairsTerminates.interpret state) pairsLaws pairsMemberLaw env pairsChecked
    pairsLowered rfl]
  change _ = pairsTerminates.interpret ⟨1, pairsSelf, env⟩
  rw [pairsTerminates.interpret_unfold ⟨1, pairsSelf, env⟩]
  exact evalWith_irrel callProfile (M := prefixModel) env
    (fun state => pairsTerminates.interpret state) pairsLowered _ _

/-- SIL-PAIRS applies SIL-PAIR to each element. -/
theorem pairs_cons (a d : Object) :
    pairsTotal (fun _ => .cons a d) = .cons (.cons a a) (pairsTotal (fun _ => d)) := by
  refine (pairs_equation (fun _ => Object.cons a d)).symm.trans ?_
  rfl

/-! The development: the preceding book, then the admitted block. -/

def pairsWorld : World := pairsAdmitted.world

def pairsDevelopment : World.initial.Extension pairsWorld :=
  prefixBook.extension.comp pairsAdmitted.extension

theorem pairs_checked : pairsWorld.Checked :=
  pairsAdmitted.checked (prefixBook.checked (World.checked_bare _))

def pairsModel : Model pairsWorld.signature := pairsTerminates.model

theorem pairs_models : pairsWorld.Models pairsModel := by
  have models := pairsAdmitted.models (M := prefixModel) objectCdrSize prefix_models
  exact models

/-- The admitted model restricts to the preceding model: SIL-PAIR keeps its interpretation, its
equation holds, and SIL-PAIRS is the admitted value. -/
theorem pairs_preserves_pair :
    pairsModel.reduct pairsBlock.inclusion = prefixModel ∧
      (pairEquation.map pairsBlock.inclusion).Holds pairsModel ∧
      (∀ x, pairsModel.interpret (pairsBlock.inclusion.symbol pairSymbol) (fun _ => x) = .cons x x) ∧
      (∀ x, pairsModel.interpret (pairsBlock.symbol pairsSelf) (fun _ => x) = pairsTotal (fun _ => x)) :=
  ⟨pairsTerminates.model_reduct,
    pairs_models _ (Or.inl (Presentation.equations_map pairsAdmitted.extension.presentation pair_mem)),
    fun _ => rfl, fun _ => rfl⟩

/-- Old/member collisions are rejected: no block over `prefixWorld` can have SIL-PAIR as a member,
since `Block.fresh` requires members undeclared in the old signature. -/
theorem no_pair_member (B : Recursive.Block prefixWorld.signature) : B.members.arity pairName = none := by
  cases h : B.members.arity pairName with
  | none => rfl
  | some k => exact absurd (B.fresh h) (by decide)

/-- The guard bridge applies unchanged: from any argument list whose checked obligations hold,
SIL-PAIRS's guard holds at its recursive call. SIL-PAIR's own guard is not in this conclusion. -/
theorem pairs_member_guards (G : GuardTable sourceSignature) (env : Fin pairsFormals.length → Object)
    (obligations : obligation sourceInterp G env pairsChecked = true) :
    pairsLowered.CallsSatisfy (objectModel prefixWorld.signature prefixModel.interpret) env
      (MemberGuard G) :=
  lowerBodyWith_guards callProfile sourceInterp prefixModel.interpret pairsLaws G env pairsChecked
    pairsLowered rfl obligations

/-! SIL-PAIR's guard at the calls SIL-PAIRS reaches. -/

/-- The old-call bridge for SIL-PAIRS: wherever the checked obligation holds, every old call the
lowered body reaches outside contexts satisfies SIL-PAIR's source guard. -/
theorem pairs_old_guards (G : GuardTable sourceSignature) (env : Fin pairsFormals.length → Object)
    (obligations : obligation sourceInterp G env pairsChecked = true) :
    bodyOldCallsSatisfy (objectModel prefixWorld.signature prefixModel.interpret) env
      (fun f args => OldGuard G (P := callProfile) f args) pairsLowered :=
  lowerBodyWith_oldGuards callProfile sourceInterp prefixModel.interpret pairsLaws rfl G env pairsChecked
    pairsLowered rfl obligations

/-- On a cons `(a . d)`, the reached call `(sil-pair (car x))` satisfies SIL-PAIR's guard at `a`. -/
theorem pair_guard_reached (G : GuardTable sourceSignature) (a d : Object)
    (obligations : obligation sourceInterp G (fun _ => .cons a d) pairsChecked = true) :
    OldGuard G (P := callProfile) pairSymbol (fun _ => a) := by
  obtain ⟨declared, holds⟩ :=
    ((pairs_old_guards G _ obligations).2.1 (show Object.truth ≠ Object.nil by decide) 0).2
  refine ⟨declared, (congrArg (G.external ⟨pairName, declared⟩) (funext fun i => ?_)).trans holds⟩
  rw [only_zero i]
  rfl

/-- A strengthened SIL-PAIR guard, `(consp x)`; every other guard is `t`. -/
def strongGuards : GuardTable sourceSignature where
  primitive _ _ := true
  external {n} f args :=
    if h : n = 1 then (if f.val = pairName then (args ((0 : Fin 1).cast h.symm)).consp else true)
    else true

/-- The obligation checks the helper's guard on the taken branch: under the strengthened guard it
fails at `(1)`, whose CAR is an atom. -/
theorem strong_rejected :
    obligation sourceInterp strongGuards (fun _ => .cons (.integer 1) .nil) pairsChecked = false := rfl

/-- Untaken branches are not claimed: at NIL the obligation holds under the strengthened guard,
though SIL-PAIR's guard fails at `(car nil)`. A branch-insensitive claim would be false. -/
theorem untaken_branch :
    obligation sourceInterp strongGuards (fun _ => .nil) pairsChecked = true ∧
      ¬ OldGuard strongGuards (P := callProfile) pairSymbol (fun _ => Object.nil.car) :=
  ⟨rfl, fun ⟨_, holds⟩ => Bool.false_ne_true holds⟩

end Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream
