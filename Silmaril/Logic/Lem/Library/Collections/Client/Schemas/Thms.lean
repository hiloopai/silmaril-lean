module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Literals
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Development.Source.Thms

import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas

/-! # Recognize the complete typed statement and return the corresponding named proof -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas
open Core Elaboration

variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules} {fs : List Surface.File}
    (b : DevelopmentWith r p.types fs)

theorem standard {ss} (d : Standard.Linked t ss) : Imports d.prepared d.development :=
  fun _ _ ok => realized d ok

theorem ordered (p : Standard.Prepared .hol) (arb : Ordered.Arbitrary)
    (b : DevelopmentWith (Ordered.policy p arb) p.types fs) : Imports p b :=
  Proofs.ordered p arb b

variable {p}

/-- The typed lookup and the installation identify the same runtime symbol. -/
theorem Symbol.runtime_eq {w : World} {o : Op} (u : Symbol w o) {f : o.Value w.types}
    (ok : Realized o f w.frame) (δ : TyEnv o.profile.plain.arity) :
    w.runtime o.profile.lower u.sym δ = lift o f δ :=
  Proofs.law u ok δ

theorem Binary.realized (resolved : Imports p b) (o : Binary) (job : b.files.jobs.any (installs o.op)) :
    Realized o.op (o.value p.carriers) b.world.frame :=
  Proofs.binary resolved o job

theorem reflexive_valid (resolved : Imports p b) (z : Symbol b.world .subset)
    (hit : b.files.jobs.any (installs .subset)) :
    (reflexive z).holds (Development.runtime b.world) :=
  Proofs.refl_valid p.carriers z (Proofs.subset resolved hit)

theorem universal_valid (resolved : Imports p b) (m : Symbol b.world .member) (u : Symbol b.world .universal)
    (a : b.files.jobs.any (installs .member)) (z : b.files.jobs.any (installs .universal)) :
    (universal m u).holds (Development.runtime b.world) :=
  Proofs.univ_valid p.carriers m u (Proofs.membership resolved a) (Proofs.univ_slot resolved z)

theorem irreflexive_valid (resolved : Imports p b) (z : Symbol b.world .proper)
    (hit : b.files.jobs.any (installs .proper)) :
    (irreflexive (logic p b) z).holds (Development.runtime b.world) :=
  Proofs.irrefl_valid p.carriers _ z (Proofs.proper resolved hit)

theorem strict_valid (resolved : Imports p b) (s : Symbol b.world .subset) (z : Symbol b.world .proper)
    (a : b.files.jobs.any (installs .subset)) (c : b.files.jobs.any (installs .proper)) :
    (strict (logic p b) s z).holds (Development.runtime b.world) :=
  Proofs.strict_valid p.carriers _ s z (Proofs.subset resolved a) (Proofs.proper resolved c)

theorem pointwise_valid (resolved : Imports p b) (o : Binary) (z : Symbol b.world o.op)
    (m : Symbol b.world .member)
    (a : b.files.jobs.any (installs o.op)) (c : b.files.jobs.any (installs .member)) :
    (pointwise (logic p b) o z m).holds (Development.runtime b.world) :=
  Proofs.pointwise_valid p.carriers _ o z m (Proofs.binary resolved o a) (Proofs.membership resolved c)

open Directives.Linker in
theorem aligned {w : World} {n d} {Γ Δ : Ctx n d} {a : Term w.frag Γ .bool} {b : Term w.frag Δ .bool}
    (h : ∀ i, Γ i = Δ i) (ok : (beta a).erase = (beta b).erase) (M : Interpretation w.frag) :
    (Sentence.mk n d Γ a).holds M ↔ (Sentence.mk n d Δ b).holds M :=
  Proofs.aligned h ok M

open Directives.Linker in
def compareBodies (w : World) {n d} {Γ Δ : Ctx n d} (a : Term w.frag Γ .bool) (b : Term w.frag Δ .bool) :
    Option (PLift (∀ M, (Sentence.mk n d Γ a).holds M ↔ (Sentence.mk n d Δ b).holds M)) := do
  if h : ∀ i, Γ i = Δ i then
    let ⟨ok⟩ ← sameSyntaxWith w.symbolEq (beta a).erase (beta b).erase
    return ⟨aligned h ok⟩
  else none

/-- Compare both contexts at every index and the entire beta-contracted
syntax, including the symbol identity and type substitution at every use. -/
def matches? (w : World) : (p q : Sentence w.frag) → Option (PLift (∀ M, p.holds M ↔ q.holds M))
  | ⟨n, d, _, a⟩, ⟨m, e, _, b⟩ =>
    if hn : n = m then
      if hd : d = e then by subst m; subst e; exact compareBodies w a b
      else none
    else none

def rule? (resolved : Imports p b) (s : Site) :
    Option {r : Sentence b.world.frag // r.holds (Development.runtime b.world)} :=
  match s with
  | .refl => do
    let z ← symbol? b.world .subset
    if h : b.files.jobs.any (installs .subset) then
      return ⟨reflexive z, reflexive_valid b resolved z h⟩
    else none
  | .irrefl => do
    let z ← symbol? b.world .proper
    if h : b.files.jobs.any (installs .proper) then
      return ⟨irreflexive (logic p b) z, irreflexive_valid b resolved z h⟩
    else none
  | .strict => do
    let s ← symbol? b.world .subset
    let z ← symbol? b.world .proper
    if h : b.files.jobs.any (installs .subset) ∧ b.files.jobs.any (installs .proper) then
      return ⟨strict (logic p b) s z, strict_valid b resolved s z h.1 h.2⟩
    else none
  | .pointwise o => do
    let z ← symbol? b.world o.op
    let m ← symbol? b.world .member
    if h : b.files.jobs.any (installs o.op) ∧ b.files.jobs.any (installs .member) then
      return ⟨pointwise (logic p b) o z m, pointwise_valid b resolved o z m h.1 h.2⟩
    else none
  | .univ => do
    let m ← symbol? b.world .member
    let u ← symbol? b.world .universal
    if h : b.files.jobs.any (installs .member) ∧ b.files.jobs.any (installs .universal) then
      return ⟨universal m u, universal_valid b resolved m u h.1 h.2⟩
    else none

namespace Literals
variable {w : World} (resolved : Imports p b) (k : Codec b.world)

include resolved in
theorem universal_valid (m : Symbol b.world .member) (u : Symbol b.world .universal)
    (hm : b.files.jobs.any (installs .member)) (hu : b.files.jobs.any (installs .universal))
    (a : Ty 0) (dm du : Closed b.world .bool) (x : Closed b.world a) :
    (formula (test m a dm x (allSet u a du))).holds (Development.runtime b.world) :=
  Proofs.Literals.universal p.carriers m u (Proofs.membership resolved hm) (Proofs.univ_slot resolved hu) a dm du x

include resolved in
theorem member_valid (m : Symbol b.world .member) (hm : b.files.jobs.any (installs .member))
    (dm : Closed b.world .bool) (xs : List (Closed b.world .nat)) (x : Closed b.world .nat) (hit : x ∈ xs) :
    (formula (test m .nat dm x (display (logic p b) k xs))).holds (Development.runtime b.world) :=
  Proofs.Literals.memberOf _ k p.carriers m (Proofs.membership resolved hm) dm xs x hit

include resolved in
theorem choice_valid (m : Symbol b.world .member) (c : Symbol b.world .choose)
    (hm : b.files.jobs.any (installs .member)) (hc : b.files.jobs.any (installs .choose))
    (dm dc : Closed b.world .bool) (xs : List (Closed b.world .nat)) (ne : xs ≠ []) :
    let s := display (logic p b) k xs
    (formula (test m .nat dm (pick c dc s) s)).holds (Development.runtime b.world) :=
  Proofs.Literals.choice _ k p.carriers m c (Proofs.membership resolved hm)
    (Proofs.Literals.choose_slot resolved hc) dm dc xs ne

include resolved in
theorem subset_valid (z : Symbol b.world .subset) (hz : b.files.jobs.any (installs .subset))
    (dz : Closed b.world .bool) (xs ys : List (Closed b.world .nat)) (sub : xs ⊆ ys) :
    let L := logic p b
    (formula (included z dz (display L k xs) (display L k ys))).holds (Development.runtime b.world) :=
  Proofs.Literals.inclusion _ k p.carriers z (Proofs.subset resolved hz) dz xs ys sub

/-- Only exact occurrences justify membership. Distinct terms need
not denote distinct elements. -/
def contains? (x : Closed w .nat) : (ys : List (Closed w .nat)) → Option (PLift (x ∈ ys))
  | [] => none
  | y :: ys =>
    match Directives.Linker.sameSyntaxWith w.symbolEq x.erase y.erase with
    | some eq => some ⟨List.mem_cons.mpr (.inl (Term.erase_injective eq.down))⟩
    | none => (contains? x ys).map fun ok => ⟨List.mem_cons_of_mem _ ok.down⟩

def covers? (ys : List (Closed w .nat)) : (xs : List (Closed w .nat)) → Option (PLift (xs ⊆ ys))
  | [] => some ⟨List.nil_subset _⟩
  | x :: xs => do
    let ⟨hit⟩ ← contains? x ys
    let ⟨rest⟩ ← covers? ys xs
    return ⟨List.cons_subset.mpr ⟨hit, rest⟩⟩

inductive Kind where
  | universal | member | choice | subset

/-- Read candidate inputs only. A successful rule is a valid template.
The caller must still compare it with the actual linked statement. -/
def rule? (kind : Kind) (q : Sentence b.world.frag) :
    Option {a : Sentence b.world.frag // a.holds (Development.runtime b.world)} := do
  let some (.app (.app (.app _ dict) x) y) := body? q | none
  let dm ← dict.check Fin.elim0 .bool
  let L := logic p b
  match kind with
  | .universal =>
    let m ← symbol? b.world .member
    let u ← symbol? b.world .universal
    let ⟨a, v⟩ ← x.infer Fin.elim0
    let .app _ d := y | none
    let du ← d.check Fin.elim0 .bool
    if h : b.files.jobs.any (installs .member) ∧ b.files.jobs.any (installs .universal) then
      return ⟨formula (test m a dm v (allSet u a du)),
        universal_valid b resolved m u h.1 h.2 a dm du v⟩
    else none
  | .member =>
    let m ← symbol? b.world .member
    let value ← x.check Fin.elim0 .nat
    let xs ← display? y
    let ⟨hit⟩ ← contains? value xs
    if h : b.files.jobs.any (installs .member) then
      return ⟨formula (test m .nat dm value (display L k xs)),
        member_valid b resolved k m h dm xs value hit⟩
    else none
  | .choice =>
    let m ← symbol? b.world .member
    let c ← symbol? b.world .choose
    let .app (.app _ d) _ := x | none
    let dc ← d.check Fin.elim0 .bool
    let xs ← display? y
    if h : b.files.jobs.any (installs .member) ∧ b.files.jobs.any (installs .choose) ∧ xs ≠ [] then
      let s := display L k xs
      return ⟨formula (test m .nat dm (pick c dc s) s),
        choice_valid b resolved k m c h.1 h.2.1 dm dc xs h.2.2⟩
    else none
  | .subset =>
    let z ← symbol? b.world .subset
    let xs ← display? x
    let ys ← display? y
    let ⟨ok⟩ ← covers? ys xs
    if h : b.files.jobs.any (installs .subset) then
      return ⟨formula (included z dm (display L k xs) (display L k ys)),
        subset_valid b resolved k z h dm xs ys ok⟩
    else none

end Literals

abbrev Certificate (key : Key) := {q : Shallow.NamedObligation b key // q.Holds}

/-- Compare the full statement even when a rule recovered its candidate
inputs from only part of the syntax. The proof is for this exact lookup. -/
def certify? (key : Key) (read : Sentence b.world.frag →
    Option {a : Sentence b.world.frag // a.holds (Development.runtime b.world)}) :
    Option (Certificate b key) := do
  if h : (b.obligation? key).isSome then
    let q := Shallow.namedObligation b key h
    let some a := read q.claim.sentence | none
    let some ok := matches? b.world q.claim.sentence a.val | none
    return ⟨q, (ok.down _).mpr a.property⟩
  else none

/-- Neither checker evaluates the contents of a collection or a numeral. -/
def prove? (resolved : Imports p b) (s : Site) : Option (Certificate b s.key) :=
  certify? b s.key (fun _ => rule? b resolved s)

def Literals.prove? (resolved : Imports p b) (k : Literals.Codec b.world) (kind : Literals.Kind) (key : Key) :
    Option (Certificate b key) :=
  certify? b key (Literals.rule? b resolved k kind)

open Development
variable {b} {key : Key} (q : Certificate b key)

theorem hol4_holds (V : HOL4.FromLem.Family.Supply) :
    ((hol4 V).I.obj (adapted b)).Entails ∅ (HOL4.FromLem.Family.sentence V q.val.claim.sentence) :=
  (obligation_target_iff _ ((toHOL4 V).ρ.app _) (hol4_expansive V _)).mp q.property

theorem isabelle_holds :
    (isabelle.I.obj (adapted b)).Entails ∅ (ToIsabelle.translate q.val.claim.sentence) :=
  (obligation_target_iff _ (toIsabelle.ρ.app _) (isabelle_expansive _)).mp q.property

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas
