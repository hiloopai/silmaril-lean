module

public import Silmaril.Logic.Lem.Scheduling.Isolation.Standard
public import Silmaril.Logic.Lem.Directives.Linker.Agreement

/-! # Sufficient executable checks for isolation of a concrete claim -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation
open Core Directives.Linker
variable {s : Scheme}

/-- Propose the rigid typing and compare its intrinsic syntax with the original saved code. -/
def ordinaryTree? (v : World) (ns : Namespace) (e : Surface.Expr) (b : Body v.frag s) (fuel : Nat) :
    Option (PLift (Resolved v ns [] e.val (Inference.forget b.erase))) := do
  let ⟨z, h⟩ ← resolveExpr v ns fuel [] e
  match ok : Inference.check Fin.elim0 z s.body with
  | none => none
  | some t => do
    let ⟨eq⟩ ← sameSyntaxWith v.symbolEq b.erase t.erase
    return ⟨by rw [eq, ((Inference.check_eq_some_iff t).mp ok).1]; exact h⟩

def recorded? (v : World) (k : Key) (ns : Namespace) (e : Surface.Expr) (fuel : Nat) :
    Option {s : Scheme // Recorded v k ns e s} :=
  match saved : v.bodyAt k with
  | none => none
  | some b => do
    let ⟨h⟩ ← ordinaryTree? v ns e b.term fuel
    return ⟨b.scheme, ⟨b.sym, b.found⟩, .inr ⟨b, saved, h⟩⟩

def Shared.add? {base l r : World} {jobs : List Job} (fuel : Nat) (u : {w // Shared base jobs l r w})
    (j : {j // j ∈ jobs}) : Option {w // Shared base jobs l r w} :=
  match j with
  | ⟨.definition k ns _ e, mem⟩ => do
    let some ⟨s, hl⟩ := recorded? l k ns e fuel | none
    let some ⟨t, hr⟩ := recorded? r k ns e fuel | none
    if eq : t = s then
      let some ⟨z, h⟩ := resolveExpr u.val ns fuel [] e | none
      match fresh : u.val.lookup k, ok : Inference.check Fin.elim0 z s.body with
      | none, some a => some ⟨u.val.extend k s a, .add u.property mem fresh h ok hl (eq ▸ hr)⟩
      | _, _ => none
    else none
  | _ => none

/-- Select definitions by canonical key in dependency order. A failure is inconclusive. -/
def shared? (base : World) (jobs : List Job) (l r : World) (keys : List Key) (fuel : Nat) :
    Option {w // Shared base jobs l r w} :=
  keys.foldlM (fun u k => do
    let some j := jobs.attach.find? (fun j => match j.val with
      | .definition x .. => x == k
      | _ => false)
      | none
    Shared.add? fuel u j) ⟨base, .imports⟩

def determined? {v : World} (u : World) (c : Claim v) (fuel : Nat) : Option (PLift (Determined u c.job)) := do
  let ⟨z, h⟩ ← resolveExpr u c.scope fuel [] c.source
  match ok : Inference.check Fin.elim0 z (.bool : Ty 0) with
  | none => none
  | some t => some ⟨z, t, h, ok⟩

def ordinary? {v : World} (c : Claim v) (fuel : Nat) : Option (PLift (Ordinary c)) :=
  (ordinaryTree? (s := ⟨0, .bool⟩) v c.scope c.source c.term fuel).map fun h => ⟨.inr h.down⟩

end Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation

namespace Silmaril.Logic.Lem.Standard
open Elaboration Elaboration.Scheduling.Isolation
variable {t : Surface.Target} {ss l r : Sources} {a : Linked t ss}
    {b : Linked t (ss ++ l)} {c : Linked t (ss ++ r)} {k : Key}

/-- Sufficient source and definition checks common to both kinds of observation. -/
def sharedAfter? (a : Linked t ss) (b : Linked t (ss ++ l)) (c : Linked t (ss ++ r))
    (keys : List Key) (fuel : Nat) :
    Option {u // (∃ fs, parseSources l = .ok fs ∧ Independent fs) ∧ l.Perm r ∧
      Shared a.development.world b.development.files.jobs b.development.world c.development.world u} :=
  match parseSources l with
  | .error _ => none
  | .ok fs =>
    if ind : Independent fs ∧ l.Perm r then
      (shared? a.development.world b.development.files.jobs b.development.world c.development.world
        keys fuel).map fun w => ⟨w.val, ⟨fs, rfl, ind.1⟩, ind.2, w.property⟩
    else none

/-- Certify a concrete observation without evaluating either claim. Supply
the canonical keys of new definitions needed by the claim in dependency order. -/
def sameClaim? (left : linkAfter a l = .ok b) (right : linkAfter a r = .ok c)
    (x : Shallow.NamedClaim b.development k) (y : Shallow.NamedClaim c.development k)
    (keys : List Key) (fuel : Nat) : Option (PLift (x.claim.run = y.claim.run)) :=
  match one : claimJobs b.development.files.jobs k with
  | [_] => do
    let some ⟨u, ok⟩ := sharedAfter? a b c keys fuel | none
    let ⟨det⟩ ← determined? u x.claim fuel
    let ⟨p⟩ ← ordinary? x.claim fuel
    let ⟨q⟩ ← ordinary? y.claim fuel
    return ⟨by
      obtain ⟨⟨_, parsed, ind⟩, perm, chain⟩ := ok
      exact linkAfter_shared_run_eq left right parsed ind perm chain (unique_of_single one) x y det p q⟩
  | _ => none

/-- Compare complete value functions, including polymorphic definitions. -/
def sameValue? (left : linkAfter a l = .ok b) (right : linkAfter a r = .ok c)
    {px py s} (x : Shallow.Value b.development px s) (y : Shallow.Value c.development py s)
    (keys : List Key) (fuel : Nat) : Option (PLift (HEq x.apply y.apply)) := do
  let some ⟨u, ok⟩ := sharedAfter? a b c keys fuel | none
  if eq : x.key = y.key then
    match found : u.lookup x.key with
    | none => none
    | some ⟨sig, _⟩ =>
      if h : sig = s then
        some ⟨by
          subst sig
          obtain ⟨⟨_, parsed, ind⟩, perm, chain⟩ := ok
          exact linkAfter_value_heq left right parsed ind perm chain x y eq found⟩
      else none
  else none

end Silmaril.Logic.Lem.Standard
