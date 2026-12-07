module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Installed.Defs

/-! # Bounded compositional reflection into one typed valuation -/

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Reflected
open Silmaril.Logic.Smt (SE)
open Replay (Model loadedSort loadedDenote intDenote eqTerm andTerm recognized meaning)
open Replay.Scoped (trueTerm falseTerm notTerm)
open Installed
open GuardBinding.Semantics (Valuation Loaded)

@[expose] def realizeBool (v : Valuation) (m : Model) : Model :=
  { realize v m with atom := fun t => (scalarName boolSort t).elim (m.atom t) fun n => v.bool (smtName n) = true }

structure LQuote (t : SE) where
  value : Valuation → Loaded
  intermediate : ∀ v m, loadedDenote (scalarModel v m) t = value v
  realized : ∀ v m, loadedDenote (realizeBool v m) t = value v

structure IQuote (t : SE) where
  value : Valuation → Int
  agree : ∀ v m, intDenote (realizeBool v m) t = value v

structure BQuote (t : SE) where
  value : Valuation → Prop
  agree : ∀ v m, Replay.eval (realizeBool v m) t ↔ value v

private def lConst (n : String) (h : symbol n = true) : LQuote (scalar loadedSort n) :=
  ⟨fun v => v.loaded (smtName n),
   fun _ _ => by simp [loadedDenote,scalarModel,fromScalar,scalarName,scalar,h],
   fun _ _ => by simp [loadedDenote,realizeBool,realize,scalarModel,fromScalar,scalarName,scalar,h]⟩

private def lSpecified (z : Int) : LQuote (specified z) :=
  ⟨fun _ => .specified z,
   fun _ _ => by simp [specified,loadedDenote,intDenote,integerLiteral,intSort],
   fun _ _ => by simp [specified,loadedDenote,intDenote,integerLiteral,intSort]⟩

private def iConst (n : String) (h : symbol n = true) : IQuote (scalar intSort n) :=
  ⟨fun v => v.int (smtName n), fun _ _ => by
    simp [intDenote,realizeBool,realize,projectInt,scalarModel,fromScalar,scalarName,scalar,h]⟩

private def iLiteral (z : Int) : IQuote (integerLiteral z) :=
  ⟨fun _ => z, fun _ _ => by simp [intDenote,integerLiteral,intSort]⟩

private def iAccess {t : SE} (x : LQuote t) : IQuote (getInt t) :=
  ⟨fun v => v.field (x.value v), fun v m => by
    simp [intDenote,realizeBool,realize,projectInt,getInt,intSort,x.intermediate v m]⟩

def loaded (t : SE) : Option (LQuote t) := do
  if let some n := scalarName loadedSort t then
    if h : t = scalar loadedSort n ∧ symbol n = true then return h.1.symm ▸ lConst n h.2 else none
  else
    let .list [_,_,.list [.list [_,.list [.atom "int-lit", .atom raw],_]]] := t | none
    let z ← raw.toInt?
    if h : t = specified z then return h.symm ▸ lSpecified z else none

def integer (t : SE) : Option (IQuote t) := do
  if let some n := scalarName intSort t then
    if h : t = scalar intSort n ∧ symbol n = true then return h.1.symm ▸ iConst n h.2 else none
  else
    match t with
    | .list [_, .list [.atom "int-lit", .atom raw], _] =>
      let z ← raw.toInt?
      if h : t = integerLiteral z then return h.symm ▸ iLiteral z else none
    | .list [_,_,.list [x]] =>
      if h : t = getInt x then return h.symm ▸ iAccess (← loaded x) else none
    | _ => none

private def bConst (n : String) (h : symbol n = true) : BQuote (scalar boolSort n) :=
  ⟨fun v => v.bool (smtName n) = true, fun v m => by
    change (realizeBool v m).atom (scalar boolSort n) ↔ _
    simp [realizeBool,scalarName,scalar,h]⟩
private def bTrue : BQuote trueTerm := ⟨fun _ => True, fun _ _ => Iff.rfl⟩
private def bFalse : BQuote falseTerm := ⟨fun _ => False, fun _ _ => Iff.rfl⟩
private def bNot {x : SE} (q : BQuote x) : BQuote (notTerm x) :=
  ⟨fun v => ¬ q.value v, fun v m => not_congr (q.agree v m)⟩
private def bTest {x : SE} (q : LQuote x) : BQuote (recognized x) :=
  ⟨fun v => (q.value v).isSpecified = true, fun v m => by
    change (loadedDenote (realizeBool v m) x).isSpecified = true ↔ _
    rw [q.realized v m]⟩
private def bEqInt {x y : SE} (l : IQuote x) (r : IQuote y) : BQuote (eqTerm intSort x y) :=
  ⟨fun v => l.value v = r.value v, fun v m => by
    change intDenote (realizeBool v m) x = intDenote (realizeBool v m) y ↔ _
    rw [l.agree v m,r.agree v m]⟩
private def bEqLoaded {x y : SE} (l : LQuote x) (r : LQuote y) : BQuote (eqTerm loadedSort x y) :=
  ⟨fun v => l.value v = r.value v, fun v m => by
    change loadedDenote (realizeBool v m) x = loadedDenote (realizeBool v m) y ↔ _
    rw [l.realized v m,r.realized v m]⟩
private def bEqBool {x y : SE} (l : BQuote x) (r : BQuote y) : BQuote (eqTerm boolSort x y) :=
  ⟨fun v => l.value v ↔ r.value v, fun v m => by
    change (Replay.eval (realizeBool v m) x ↔ Replay.eval (realizeBool v m) y) ↔ _
    rw [l.agree v m,r.agree v m]⟩
private def implTerm (x y : SE) : SE := .list [boolSort, impliesKey, .list [x,y]]
private def bImpl {x y : SE} (l : BQuote x) (r : BQuote y) : BQuote (implTerm x y) :=
  ⟨fun v => l.value v → r.value v, fun v m => by
    change (Replay.eval (realizeBool v m) x → Replay.eval (realizeBool v m) y) ↔ _
    rw [l.agree v m,r.agree v m]⟩

structure BList (xs : List SE) where
  conjunction : Valuation → Prop
  disjunction : Valuation → Prop
  cSound : ∀ v m, Replay.evalAll (realizeBool v m) xs ↔ conjunction v
  dSound : ∀ v m, Replay.evalAny (realizeBool v m) xs ↔ disjunction v
private def nil : BList [] := ⟨fun _ => True,fun _ => False,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
private def cons {x : SE} {xs : List SE} (q : BQuote x) (t : BList xs) : BList (x::xs) :=
  ⟨fun v => q.value v ∧ t.conjunction v, fun v => q.value v ∨ t.disjunction v,
    fun v m => and_congr (q.agree v m) (t.cSound v m),
    fun v m => or_congr (q.agree v m) (t.dSound v m)⟩
private def disj (xs : List SE) : SE := .list [boolSort,
  .list [.atom "op", .atom "or", .list [boolSort,boolSort], boolSort], .list xs]
private def bOr {xs : List SE} (q : BList xs) : BQuote (disj xs) := ⟨q.disjunction,q.dSound⟩
private def bAnd {xs : List SE} (q : BList xs) : BQuote (andTerm xs) := ⟨q.conjunction,q.cSound⟩

mutual

def reflect : (fuel : Nat) → (t : SE) → Option (BQuote t)
  | 0, _ => none
  | f+1, t => do
    if let some n := scalarName boolSort t then
      if h : t = scalar boolSort n ∧ symbol n = true then return h.1.symm ▸ bConst n h.2 else none
    else
      match t with
      | .list [_,_,.list []] =>
        if h : t = trueTerm then return h.symm ▸ bTrue
        else if h : t = falseTerm then return h.symm ▸ bFalse else none
      | .list [_,.list [.atom "op", .atom "and", _,_],.list xs] =>
        if h : t = andTerm xs then return h.symm ▸ bAnd (← reflectList f xs) else none
      | .list [_,.list [.atom "op", .atom "or", _,_],.list xs] =>
        if h : t = disj xs then return h.symm ▸ bOr (← reflectList f xs) else none
      | .list [_,_,.list [x]] =>
        if h : t = notTerm x then return h.symm ▸ bNot (← reflect f x)
        else if h : t = recognized x then return h.symm ▸ bTest (← loaded x) else none
      | .list [_,_,.list [x,y]] =>
        if h : t = eqTerm intSort x y then return h.symm ▸ bEqInt (← integer x) (← integer y)
        else if h : t = eqTerm loadedSort x y then return h.symm ▸ bEqLoaded (← loaded x) (← loaded y)
        else if h : t = eqTerm boolSort x y then return h.symm ▸ bEqBool (← reflect f x) (← reflect f y)
        else if h : t = implTerm x y then return h.symm ▸ bImpl (← reflect f x) (← reflect f y) else none
      | _ => none
termination_by f _ => (f,0)

def reflectList (f : Nat) : (xs : List SE) → Option (BList xs)
  | [] => some nil
  | x::xs => do return cons (← reflect f x) (← reflectList f xs)
termination_by xs => (f,xs.length + 1)

end

structure Linked (p : LinkedPacket) (ref : Nat) where
  encoded : SE
  exactRef : meaning p.nodes ref = some encoded
  quote : BQuote encoded

def link (p : LinkedPacket) (ref : Nat) : Option (Linked p ref) := do
  let n ← p.nodes[ref]?
  guard (n.weight ≤ 65536)
  match h : meaning p.nodes ref with
  | none => none
  | some t => return ⟨t,h,← reflect 64 t⟩

structure NamedTracker (p : LinkedPacket) where
  name : String
  validName : symbol name = true
  exactRef : meaning p.nodes p.tracker = some (scalar boolSort name)

def namedTracker (p : LinkedPacket) : Option (NamedTracker p) := do
  let t ← meaning p.nodes p.tracker
  let n ← scalarName boolSort t
  if h : meaning p.nodes p.tracker = some (scalar boolSort n) ∧ symbol n = true then
    some ⟨n,h.2,h.1⟩
  else none

structure SourceQuote (p : LinkedPacket) (source : Asserted.Source) where
  ref : Nat
  exactSource : Asserted.sourceRef p source = some ref
  linked : Linked p ref

def sourceQuote (p : LinkedPacket) (source : Asserted.Source) : Option (SourceQuote p source) :=
  match h : Asserted.sourceRef p source with
  | none => none
  | some k => do return ⟨k,h,← link p k⟩

/-- This predicate refers only to the sources computed by the checked table,
not arbitrary listed assumptions or local hypotheses. -/
@[expose] def ReflectedInputs (r : Replay.Scoped.Result) (v : Valuation) : Prop :=
  ∀ s ∈ r.sources, ∃ q : SourceQuote r.packet s, q.linked.quote.value v

def coverage (r : Replay.Scoped.Result) : Bool :=
  r.sources.all fun s => (sourceQuote r.packet s).isSome

/-- Optional check on supplied source evidence: a missing computed source
cannot be repaired by adding an unrelated translated leaf. -/
@[expose] def covers (r : Replay.Scoped.Result) (offered : List Asserted.Source) : Bool :=
  r.sources.all (fun s => offered.contains s)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Reflected
