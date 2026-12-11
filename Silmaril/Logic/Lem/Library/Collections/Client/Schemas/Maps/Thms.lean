module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Polymorphic
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Maps.Polymorphic

/-! # Checking the original map claims in Standard developments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
open Core Elaboration Literals
open Indreln.Source.Adapter (maybeTy)
variable {w : World} (i : Input w) {n d : Nat} {Γ : Ctx n d} {a : Ty n}

theorem expose_value {D : TypeModel} (e : w.types = D) (g : Term w.frag Γ a) (δ : TyEnv n)
    (ρ : @Env _ _ D δ Γ) :
    (exposeMethod w g).eval (w.runtimeAt e) δ ρ = g.eval (w.runtimeAt e) δ ρ :=
  Proofs.expose_value e g δ ρ

theorem success (o : Options i) (u : MaybeValue o) (miss : Closed w .bool) (v : Bool)
    (hv : u.out = some v) : i.v (findBranch o u.term miss) = v :=
  Proofs.success i o u miss v hv

theorem lookup_empty (o : Options i) (l : Slot i .lookup) (z : Slot i .mapEmpty)
    (eq : Comparison i lookupCtx (maybeTy V)) :
    (lookupEmpty i o l z eq).holds (Development.runtime w) :=
  Proofs.lookup_empty i o l z eq

theorem lookup_insert (o : Options i) (l : Slot i .lookup) (s : Slot i .mapInsert)
    (eq : Comparison i (insertCtx (dict V)) (maybeTy V)) (Q : Full i) :
    (lookupInsert i o l s eq Q).holds (Development.runtime w) :=
  Proofs.lookup_insert i o l s eq Q

theorem member_empty (s : Slot i .member) (r : Slot i .domain) (z : Slot i .mapEmpty) :
    (memberEmpty i s r z).holds (Development.runtime w) :=
  Proofs.member_empty i s r z

theorem member_insert (s : Slot i .member) (r : Slot i .domain) (x : Slot i .mapInsert)
    (eq : Comparison i (insertCtx .bool) .bool) (Q : Full i) :
    (memberInsert i s r x eq Q).holds (Development.runtime w) :=
  Proofs.member_insert i s r x eq Q

def comparator? (Γ : Ctx n d) (a : Ty n) (raw : Core.Linked w.frag n d) :
    Option (Comparison i Γ a) := do
  let g ← raw.check Γ (cmp a)
  let v := exposeMethod w g
  let .app _ (.app (.app _ test) tail) := v.erase | none
  let y ← tail.check Γ ((cmp a).prod .bool)
  let x ← if h : a = .bool then some (h.symm ▸ boolean (Γ := Γ) i) else do
    let .lam _ (.lam _ (.app (.global r) _)) := test | none
    pure (structural i (← full? i r))
  let z := projected i x y
  let ⟨ok⟩ ← equal? i v z.term
  return ⟨g, fun δ ρ p q => by
    erw [← expose_value i.same g δ ρ, ok δ ρ]
    exact z.law δ ρ p q⟩

def verified (s : Sentence w.frag) (h : s.holds (Development.runtime w)) : Decision w :=
  ⟨s, true, ⟨fun _ => rfl, fun _ => h⟩⟩

/-- Context sizes propose a rule. Successful certification still
requires matching the entire context and beta-contracted sentence. -/
def polymorphic? (opt : Option (Options i)) : Sentence w.frag → Option (Decision w)
  | ⟨2, 3, _, u⟩ => do
    let .app (.app op _) _ := u.erase | none
    let o ← opt
    let l ← slot? i .lookup
    let z ← slot? i .mapEmpty
    let eq ← comparator? i lookupCtx (maybeTy V) op
    return verified _ (lookup_empty i o l z eq)
  | ⟨2, 4, _, _⟩ => do
    let s ← slot? i .member
    let r ← slot? i .domain
    let z ← slot? i .mapEmpty
    return verified _ (member_empty i s r z)
  | ⟨2, 7, Γ, u⟩ => do
    let .app (.app op _) (.app (.app (.app _ (.app (.global q) _)) _) _) := u.erase | none
    let Q ← full? i q
    let x ← slot? i .mapInsert
    if Γ 0 = .bool then
      let s ← slot? i .member
      let r ← slot? i .domain
      let eq ← comparator? i (insertCtx .bool) .bool op
      return verified _ (member_insert i s r x eq Q)
    else
      let o ← opt
      let l ← slot? i .lookup
      let eq ← comparator? i (insertCtx (dict V)) (maybeTy V) op
      return verified _ (lookup_insert i o l x eq Q)
  | _ => none

variable (o : Options i) (ks : List Nat) (read : Raw w → Option (Table i .bool))

def fetch? (raw : Raw w) : Option (MaybeValue o) := do
  let .app (.app (.app _ d) k) m := raw | none
  return fetch o (← slot? i .lookup) (← dict? d) (← number? i ks k) (← read m)

def optionEq? (u : Raw w) : Option (Atom i .bool) := do
  let .app (.app op x) y := u | none
  let x ← fetch? i o ks read x
  let y ← match y with
    | .global _ => some (absentValue o)
    | .app _ (.bool b) => some (presentValue o b)
    | _ => none
  compare? (α := Option Bool) (a := maybeTy .bool) (pack o .bool Fin.elim0).injective x y op

/-- Only the successful branch determines the result. Preserve the
entire unselected expression in the typed comparison. -/
def findEq? (u : Raw w) : Option (Atom i .bool) := do
  let .app (.app op (.app (.app _ (.app _ x)) miss)) y := u | none
  let x ← fetch? i o ks read x
  let miss ← dict? miss
  let some v := x.out | none
  let _ : DecidableEq (i.val .bool) := Bool.decEq
  if hv : x.out = some v then
    let found : Atom i .bool := ⟨_, v, success i o x miss v hv⟩
    let e ← comparator? i Fin.elim0 .bool op
    return comparison (α := Bool) Function.injective_id found (← bit? i y) e.term (e.law _ _)
  else none

/-- All numeral candidates are checked against the installed scalar
basis. The client may supply others without changing soundness. -/
def reader (ks : List Nat) (opt : Option (Options i)) : Reader w :=
  let f := Library.Lists.Fold.check? w i.on .left
  fun orig s => do
    if let some u := body? s then
      let original ← body? orig
      let v ← finite? i ks f original u <|> do
        let o ← opt
        let scan := table? i ks f 12
        optionEq? i o ks scan u <|> findEq? i o ks scan u
      return decided i v
    else polymorphic? i opt s

variable {t : Surface.Target} {ss : Sources} (d : Standard.Linked t ss) {profile : Standard.Profile t}

/-- Obtain a checker once per successful link. An unrecognized option
declaration disables only the rules which use that declaration. -/
def check (h : Standard.linkSources t ss (profile := profile) = .ok d)
    (ks : List Nat := List.range 43) : (key : Key) → Option (Certificate d key) :=
  if ready : d.prepared.collections?.isSome then
    let opt := if ok : unreserved d.source.inputs profile then options? d ready (allocated (prepared h) ok) else none
    certify? d (reader (inputs d ready) ks opt)
  else fun _ => none

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
