module

public import Silmaril.Logic.Lem.Pattern.Partial.Linked.Thms
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Defs

/-! # Check the saved PPC filter, its collection primitives and the guarded image -/

@[expose] public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC
open Core Elaboration Library.Collections Pattern.Partial.Linked

abbrev elt : Ty 1 := .param 0
abbrev xsTy := set elt
abbrev testTy := elt.arr .bool
abbrev stepTy := elt.arr (xsTy.arr xsTy)
def profile : Classes.Qualified :=
  ⟨⟨1, testTy.arr (xsTy.arr xsTy)⟩, [⟨Classes.Adapter.emptyClass setType, (0 : Fin 1)⟩]⟩

abbrev signature := profile.lower
def key : Key := ["MachineDefUtils", "set_filter"]

/-- The two parameters of Set_helpers.fold are the element and the
*nominal set* accumulator. SetType lowers to a Boolean dictionary. -/
def args : Fin 2 → Ty 1 := fun i => if i.val = 0 then elt else xsTy

section
variable {D : TypeModel} {F : Fragment} {M : @Model D F}

structure Inputs (M : Model F) where
  logic : Sugar.Library M
  codec : Sugar.Sets.Codec M
  fold : F.Const Op.fold.profile.lower
  insert : F.Const Op.insert.profile.lower

variable (i : Inputs M)

abbrev ctx := ((Ctx.push Fin.elim0 .bool).push testTy).push xsTy
abbrev inner := (ctx.push elt).push xsTy

def foldOp : Term F ctx (stepTy.arr (xsTy.arr (xsTy.arr xsTy))) :=
  (Ref.mk _ i.fold args).term rfl

def insertOp : Term F inner (.arr .bool stepTy) :=
  (Ref.mk _ i.insert Ty.param).term (Ty.subst_id _)

def step : Term F ctx stepTy :=
  .lam (.lam (Pattern.branch i.logic.data (.app (a := elt) (.var 3) (.var 1))
    (lem_app% (insertOp i) [.var 4, .var 1, .var 0]) (.var 0)))

def body : Body F signature :=
  .lam (.lam (.lam (lem_app% (foldOp i)
    [step i, .var 0, .app (i.codec.write (a := elt)) (.lam (.bool false))])))

def params (δ : TyEnv 1) : TyEnv 2 := fun j => @Ty.denote 1 D δ (args j)

/-- The off-domain interpretation belongs to the prepared collection
profile. The finite-set law is independent of that choice. -/
noncomputable def filter (h : Carriers D) (off : Op.fold.Value D) (δ : TyEnv 1) :
    @Val 1 D δ signature.body :=
  fun _ f xs => h.fold off (params (D := D) δ)
    (fun x k => if (show Bool from f x) then h.insert δ x k else k) xs ((h.pred δ elt).symm (fun _ => false))

end

variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules} (inc : Component p.rules r p.types)
  {fs : List Surface.File} (b : DevelopmentWith r p.types fs)

structure Installed (o : Op) where
  ref : Shallow.Value b o.slot.key o.profile.lower
  canonical : ref.key = o.slot.key
  job : b.files.jobs.any (Client.installs o)

def installed? (o : Op) : Option (Installed p b o) := do
  let v ← Shallow.value? b o.slot.key o.profile.lower
  if h : v.key = o.slot.key ∧ b.files.jobs.any (Client.installs o) then
    return ⟨v, h.1, h.2⟩
  none

def inputs (fold : Installed p b .fold) (insert : Installed p b .insert) :
    @Inputs p.types b.world.frag (b.world.runtimeAt b.files.extension.types_eq) :=
  letI := p.types
  let hr := b.files.extension.rules_eq
  let hd := b.files.extension.types_eq
  let syntaxPart := p.syntaxPart (p.expressionPart.trans inc)
  let part := (Component.right (a := p.viewRules.union (Pattern.Linker.rulesWith p.patterns t p.types) rfl)
    (b := Sugar.Adapter.standardRules t p.sets p.sugar) rfl).trans syntaxPart
  let s := includeThrough (part.includes (w := b.world) hr hd) (Basis.onSelf (Sugar.Adapter.seedModel p.sets))
  ⟨⟨b.world.dataIncludes hr hd, b.world.listsIncludes hr hd⟩,
    ⟨p.sets, includeThrough s ⟨Hom.right, rfl⟩⟩, fold.ref.symbol, insert.ref.symbol⟩

/-- Require the class identity and parameter, not just the erased
dictionary type which several inactive classes can share. -/
def recorded? (subject : Key) : Option Classes.Qualified :=
  let notes := (p.classes.trans inc).readNotes (w := b.world) b.files.extension.rules_eq
  (Classes.Adapter.inventory notes (publicNames b.exports)).context.qualified.lookup subject

structure Verified where
  recorded : recorded? p inc b key = some profile
  fold : Installed p b .fold
  insert : Installed p b .insert
  code : Checked b key (body (inputs p inc b fold insert))

/-- Compare the typed body and check public identities in the *final* world.
No predicates, folds or equality tests on source carriers are run. -/
def verify? : Option (Verified p inc b) :=
  letI := sameProfile
  if h : recorded? p inc b key = some profile then do
    let fold ← installed? p b .fold
    let insert ← installed? p b .insert
    return ⟨h, fold, insert, ← check? b key (body (inputs p inc b fold insert))⟩
  else none

namespace Guarded
open Pattern.Partial

/-- SetType on the payload. It has no active methods on the two
prover selections, but still occupies one Boolean argument. -/
def profile : Classes.Qualified :=
  ⟨OptionMap.signature, [⟨Classes.Adapter.emptyClass setType, (0 : Fin 2)⟩]⟩

def body {D : TypeModel} {O : @Pattern.Observations D} {F : Fragment} {M : @Model D F}
    (i : Image.Inputs (O := O) M) : Body F profile.lower :=
  .lam (Indreln.Binders.rename (fun j => j.elim0) (Image.body i))

structure Verified where
  recorded : recorded? p inc b Image.key = some profile
  inputs : {i // Image.inputs? p inc b = some i}
  code : Checked b Image.key (body inputs.val)

def verify? : Option (Verified p inc b) :=
  letI := sameProfile
  if h : recorded? p inc b Image.key = some profile then do
    let i ← (Image.inputs? p inc b).attach
    return ⟨h, i, ← check? b Image.key (body i.val)⟩
  else none

end Guarded

end Silmaril.Logic.Lem.Sugar.Examples.PPC
