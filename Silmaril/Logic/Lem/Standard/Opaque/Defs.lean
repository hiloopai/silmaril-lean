module

public import Silmaril.Logic.Lem.Elaboration.Opaque.Defs
public import Silmaril.Logic.Lem.Standard.Defs

/-! # Explicit client carriers in a Standard datatype group

A client supplies its interpretation before any datatype allocation.
Only a matching opaque declaration can introduce that spelling. The
entire group still goes through the ordinary datatype planner and installer.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Opaque
open Core Elaboration
open Elaboration.Opaque (Client key)
open Indreln.Source.Adapter (Layouts)

/-- Freshness extends along the list, so even keys at different arities
cannot collide. All carrier equations refer to the *final* interpretation. -/
inductive Reserved (t : Surface.Target) (D : TypeModel) : List TypeCtor → List Client → Prop
  | nil {prior} : Reserved t D prior []
  | cons {prior cs} {c : Client} : c.Fresh prior → Abstract.replacement? (key c.head) = none →
      c.token t = none → D.interpret c.head = c.meaning →
      Reserved t D (c.head :: prior) cs → Reserved t D prior (c :: cs)

/-- Include the same protected heads as the ordinary Standard selection. -/
def Protected {t} (p : Prepared t) (fs : List Surface.File) (cs : List Client) :=
  Reserved t p.types (fixed ++ (widthHeads p.size ++ reservedHeads fs)) cs

/-- Forget the first protected head without changing any allocated carriers.
Freshness compares qualified names even across different arities. -/
def forget {prior I ls} (c : Client) (fresh : c.Fresh prior)
    (a : Allocation (I.bind c.head c.meaning) (c.head :: prior) ls) : Allocation I prior ls where
  plan := a.plan
  within _ h := a.within (List.mem_cons_of_mem _ h)
  agrees x h := (a.agrees x (List.mem_cons_of_mem _ h)).trans
    (I.bind_other (fun eq => fresh.2.2.2.2 x h (congrArg key eq)) _)
  bindings := a.bindings
  fields := a.fields
  realizes := a.realizes

/-- Reserve exactly the supplied heads. None enter the lexical builtins. -/
def reserve (t : Surface.Target) (fs : List Surface.File) (ls : Layouts) (I : TypeModel)
    (prior : List TypeCtor) (cs : List Client) :
    Check {a : Allocation I prior ls // Reserved t a.plan.types prior cs} :=
  match cs with
  | [] => do
    let plan ← Datatype.Adapter.prepareOver t I fs prior builtins initialEnv
    let a ← allocate ls plan
    return ⟨a, .nil⟩
  | c :: rest =>
    if ok : c.Fresh prior ∧ Abstract.replacement? (key c.head) = none ∧ c.token t = none then do
      let ⟨a, h⟩ ← reserve t fs ls (I.bind c.head c.meaning) (c.head :: prior) rest
      have first := (a.agrees c.head (List.mem_cons_self ..)).trans (I.bind_self ..)
      return ⟨forget c ok.1 a, .cons ok.1 ok.2.1 ok.2.2 first h⟩
    else reject default "invalid, sized, represented or reserved opaque client head"

/-- Use the usual word selection, datatype and witness allocation and
mathematical profile. The only change is the list of protected heads. -/
def prepare (t : Surface.Target) (fs : List Surface.File) (cs : List Client) (profile : Profile t := {}) :
    Check {p : Prepared t // Protected p fs cs} := do
  let some b := backend? t | reject default "expected a HOL or Isabelle target"
  (Layouts.prepare t fs).bind fun ls => do
    let size := WordSelection.mk (wordSize fs) profile.words?
    let hs := fixed ++ (widthHeads size ++ reservedHeads fs)
    let ⟨a, h⟩ ← reserve t fs ls (base size) hs cs
    return ⟨finish profile none none b ls size (reservedHeads fs) a, h⟩

def registered (cs : List Client) (k : Key) := cs.any fun c => k == key c.head

/-- Apply the opaque declaration check separately at each registered
name. Other group members must pass the regular Standard check. -/
def allows {t} (p : Prepared t) (cs : List Client) (s : Scope)
    (ds : List Surface.TypeDef) (x : Surface.TypeDef) :=
  match cs.find? (fun c => s.key x.name.val == key c.head) with
  | none => p.allowsType s ds x
  | some c => Elaboration.Opaque.allows c [] s [x] x

/-- Intercept planning only. Keep the original rules and all installation
checks. These clients do not authorize type printers or substitutions. -/
def hooks {t r fs} (p : Prepared t) (cs : List Client) (_ : Protected p fs cs)
    (host : Hooks (some r) p.types) : Hooks (some r) p.types :=
  { host with plan := fun dst s d =>
      match d.val with
      | .types ds =>
        if ds.any (fun x => registered cs (s.key x.name.val)) then
          match ds.find? (fun x => !allows p cs s ds x) with
          | some x => some (reject x.name.span "unregistered or incompatible client type declaration")
          | none => p.groups.plan dst s d
        else host.plan dst s d
      | .directive (.typeRep _ id ..) =>
        if (s.visible.typeAt (components id)).any (fun c => registered cs (key c)) then
          some (reject d.span "opaque client does not authorize a type representation")
        else host.plan dst s d
      | _ => host.plan dst s d }

/-- Check actual public names after linking, including clients unused by
any term. A protected head alone does not publish a name. -/
def published (cs : List Client) (exports : Registry) :=
  cs.all fun c => (publicNames exports).typeAt (key c.head) == some c.head

end Silmaril.Logic.Lem.Standard.Opaque
