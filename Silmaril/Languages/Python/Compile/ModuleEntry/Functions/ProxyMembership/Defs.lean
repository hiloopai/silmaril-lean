module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Defs
public import Silmaril.Languages.Python.Core.Closure.Class.ProxyNamespace.Defs

/-! A checked assertion over the type namespace of a nonescaping class dictionary view. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ProxyMembership

open Source (Expr Stmt Name Scope)
open Core.Closure (Heap Value Failure)
open Core.Closure.Class.ProxyNamespace (viewType)

structure Test (scope : Scope) where
  receiver : Name
  reference : GlobalReference scope receiver
  key : Core.Text
  negated : Bool

def namespaceExpr (receiver : Name) : Expr :=
  .attribute (.attribute (.attribute (.name receiver) "__dict__") "__class__") "__dict__"

inductive Translation (scope : Scope) : Stmt → Test scope → Prop where
  | checked {name reference points key negated} (text : Core.Text.ofPoints? points = some key) :
      Translation scope (.assert_ (.comparison (.text points)
        [(if negated then .notIn else .in_, namespaceExpr name)]) none) ⟨name, reference, key, negated⟩

def check? (scope : Scope) : (source : Stmt) → Option {test // Translation scope source test}
  | .assert_ (.comparison (.text points) [(.in_, .attribute
      (.attribute (.attribute (.name name) "__dict__") "__class__") "__dict__")]) none => do
    let reference ← globalReference? scope name
    match text : Core.Text.ofPoints? points with
    | some key => some ⟨⟨name, reference, key, false⟩, .checked (reference := reference) (negated := false) text⟩
    | none => none
  | .assert_ (.comparison (.text points) [(.notIn, .attribute
      (.attribute (.attribute (.name name) "__dict__") "__class__") "__dict__")]) none => do
    let reference ← globalReference? scope name
    match text : Core.Text.ofPoints? points with
    | some key => some ⟨⟨name, reference, key, true⟩, .checked (reference := reference) (negated := true) text⟩
    | none => none
  | _ => none

def test {scope : Scope} (heap : Heap) (read : Name → Except Failure Value) (plan : Test scope) :
    Except Failure Bool := do
  let receiver ← read plan.receiver
  let kind ← viewType heap receiver
  return kind.contains plan.key != plan.negated

structure OwnTest (scope : Scope) where
  receiver : Name
  reference : GlobalReference scope receiver
  key : Core.Text
  negated : Bool
  message : Option Core.Text

def membershipPolarity? : Source.Comparison → Option Bool
  | .in_ => some false
  | .notIn => some true
  | _ => none

def literalMessage? : Option Expr → Option (Option Core.Text)
  | none => some none
  | some (.text points) => (Core.Text.ofPoints? points).map some
  | _ => none

inductive OwnTranslation (scope : Scope) : Stmt → OwnTest scope → Prop where
  | checked {name reference points key operator negated sourceMessage message}
      (keyText : Core.Text.ofPoints? points = some key)
      (polarity : membershipPolarity? operator = some negated)
      (messageText : literalMessage? sourceMessage = some message) :
      OwnTranslation scope (.assert_ (.comparison (.text points)
        [(operator, .attribute (.name name) "__dict__")]) sourceMessage) ⟨name, reference, key, negated, message⟩

def ownCheck? (scope : Scope) : (source : Stmt) → Option {plan // OwnTranslation scope source plan}
  | .assert_ (.comparison (.text points) [(operator, .attribute (.name name) "__dict__")]) message => do
    let reference ← globalReference? scope name
    match keyText : Core.Text.ofPoints? points, polarity : membershipPolarity? operator,
        messageText : literalMessage? message with
    | some key, some negated, some payload =>
      some ⟨⟨name, reference, key, negated, payload⟩, .checked keyText polarity messageText⟩
    | _, _, _ => none
  | _ => none

/-- Resolve the receiver and settle own membership before delivering an
optional literal message. The successful branch uses no message value. -/
def runOwn {scope : Scope} (heap : Heap) (read : Name → Except Failure Value) (plan : OwnTest scope) :
    Except Failure Unit := do
  let receiver ← read plan.receiver
  let present ← Core.Closure.Class.ProxyNamespace.ownContains heap receiver plan.key
  unless present != plan.negated do
    throw (.defined (plan.message.elim .assertionError fun text => .raisedInstance (.message .assertionError text)))

inductive ConstructTranslation (scope : Scope) : Stmt → OwnTest scope → Prop where
  | checked {name reference points key operator negated sourceMessage message}
      (keyText : Core.Text.ofPoints? points = some key)
      (polarity : membershipPolarity? operator = some negated)
      (messageText : literalMessage? sourceMessage = some message) :
      ConstructTranslation scope (.assert_ (.comparison (.text points)
        [(operator, .attribute (.callWith (.name name) []) "__dict__")]) sourceMessage)
        ⟨name, reference, key, negated, message⟩

def constructCheck? (scope : Scope) : (source : Stmt) → Option {plan // ConstructTranslation scope source plan}
  | .assert_ (.comparison (.text points) [(operator, .attribute (.callWith (.name name) []) "__dict__")]) message => do
    let reference ← globalReference? scope name
    match keyText : Core.Text.ofPoints? points, polarity : membershipPolarity? operator,
        messageText : literalMessage? message with
    | some key, some negated, some payload =>
      some ⟨⟨name, reference, key, negated, payload⟩, .checked keyText polarity messageText⟩
    | _, _, _ => none
  | _ => none

/-- Check the live base chain before asking the executor to dispatch a
constructor. The executor, not the guard, selects and runs `__init__`. -/
def constructor (heap : Heap) (value : Value) : Except Failure Value := do
  let .linkedClass owner := value | throw .unsupportedPreparedCall
  Core.Closure.Class.ProxyNamespace.ordinaryInstanceClass heap owner
  return value

def runInstance (heap : Heap) (receiver : Value) (key : Core.Text) (negated : Bool)
    (message : Option Core.Text) : Except Failure Unit := do
  let present ← Core.Closure.Class.ProxyNamespace.instanceContains heap receiver key
  unless present != negated do
    throw (.defined (message.elim .assertionError fun text => .raisedInstance (.message .assertionError text)))

/-- A named alias can identify either a live class or a live instance. No
lookup is repeated after the read, and an instance never uses class keys. -/
def runNamed {scope : Scope} (heap : Heap) (read : Name → Except Failure Value) (plan : OwnTest scope) :
    Except Failure Unit := do
  let receiver ← read plan.receiver
  match receiver with
  | .linkedInstance _ => runInstance heap receiver plan.key plan.negated plan.message
  | _ => runOwn heap (fun _ => .ok receiver) plan

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ProxyMembership
