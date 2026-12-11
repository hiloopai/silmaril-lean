module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Defs
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Choice.Thms
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Sound
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas

/-! # Prove or refute closed finite set predicates at their installed symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite
open Core Elaboration Equations Literals Enumeration
open Standard.VerifiedTargets.Emitted.Comparison (match?)
variable {w : World} (h : Carriers w.types) (L : LogicLib w) (k : Codec w)

theorem one_spec (Q : Full w) (f : One L k Q) (δ : TyEnv 1) (z : Bool) (x : (δ 0).carrier) :
    h.elts δ Var (w.runtime _ f.sym δ z x) = {x} := Proofs.one_spec h L k Q f δ z x

theorem negative_spec (u : Symbol w .member) (f : Negative L u) (δ : TyEnv 1) (z : Bool)
    (x : (δ 0).carrier) (s : @Val 1 w.types δ Pred) :
    w.runtime _ f.sym δ z x s = true ↔ ¬ w.runtime _ u.sym δ z x s = true :=
  Proofs.negative_spec L u f δ z x s

theorem bind_eq {n d : Nat} (δ : TyEnv n) {Γ : Ctx n d} {a u : Ty n}
    (no : Term w.frag Γ a) (body : Term w.frag (Γ.push u) a)
    (ρ : @Env n _ w.types δ Γ) :
    letI := w.types
    (bindValue L no body).eval w.runtime δ ρ = (Term.lam body).eval w.runtime δ ρ :=
  Proofs.bind_eq L δ no body ρ

theorem quantified_spec (Q : Full w) (δ : TyEnv 1) (z : Bool) (P : (δ 0).carrier → Bool)
    (s : @Val 1 w.types δ Pred) (all : Bool) (f : Quantified L k Q all) :
    w.runtime _ f.sym δ z P s = true ↔ Quantifies all P (h.elts δ Var s) :=
  Proofs.quantified_spec h L k Q δ z P s all f

/-- HOL4 checks EXISTS or EVERY on SET_TO_LIST. Any finite enumeration
gives the source meaning, independently of the order of the elements. -/
theorem quantified_list {α : Type} (all : Bool) (P : α → Bool) {s : Set α}
    {xs : List α} (en : Sets.Enumerates s xs) :
    Quantifies all P s ↔ (if all then xs.all P else xs.any P) = true := by
  cases all <;> simp [Quantifies, List.any_eq_true, List.all_eq_true, en.2]

theorem filter_spec (Q : Full w) (δ : TyEnv 1) (z : Bool) (P : (δ 0).carrier → Bool)
    (s : @Val 1 w.types δ Pred) (f : Filter L k Q) :
    h.elts δ Var (w.runtime _ f.sym δ z P s) = {x ∈ h.elts δ Var s | P x = true} :=
  Proofs.filter_spec h L k Q δ z P s f

theorem Contents.equal {x y : SetTerm w} {xs ys : List Nat} (X : Contents h x xs) (Y : Contents h y ys) :
    value x = value y ↔ xs ⊆ ys ∧ ys ⊆ xs := Proofs.equal h X Y

theorem Contents.of_eq {x y : SetTerm w} {xs : List Nat} (X : Contents h x xs) (e : value y = value x) :
    Contents h y xs := (congrArg (h.elts nums Var) e).trans X

variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
  (imports : Imports p b) (part : Component p.rules r p.types) (g : Carriers b.world.types) (hints : List Nat)

include imports in
theorem combined {x y : SetTerm b.world} {xs ys : List Nat} (X : Contents g x xs) (Y : Contents g y ys)
    (o : Binary) (u : Symbol b.world o.op) (job : b.files.jobs.any (installs o.op)) (z : Closed b.world .bool) :
    Contents g (combine o u z x y) (combineLists o xs ys) :=
  Proofs.combined g p.carriers z X Y o u (Schemas.Proofs.binary imports o job)

include imports in
theorem smaller {x y : SetTerm b.world} {xs ys : List Nat} (X : Contents g x xs) (Y : Contents g y ys)
    (u : Symbol b.world .proper) (job : b.files.jobs.any (installs .proper)) (z : Closed b.world .bool) :
    value (proper u z x y) = true ↔ xs ⊆ ys ∧ ¬ ys ⊆ xs :=
  Proofs.smaller g p.carriers z X Y u (Schemas.Proofs.proper imports job)

include imports in
theorem tested {x : SetTerm b.world} {xs : List Nat} (X : Contents g x xs)
    (m : Symbol b.world .member) (job : b.files.jobs.any (installs .member))
    (z : Closed b.world .bool) (n : Closed b.world .nat) :
    value (test m .nat z n x) = true ↔ (value n : Nat) ∈ xs :=
  Proofs.tested g p.carriers z X m (Schemas.Proofs.membership imports job) n

include imports in
/-- Compare a checked source quantifier to the actual imported list of
this finite set. The two hidden arguments may be different. -/
theorem quantified_toList (Q : Full b.world) (δ : TyEnv 1) (z z' : Bool) (P : (δ 0).carrier → Bool)
    (s : @Val 1 b.world.types δ Pred) (fin : (g.elts δ Var s).Finite) (all : Bool)
    (f : Quantified (logic p b) (codec p b part) Q all)
    (u : Symbol b.world .toList) (hit : b.files.jobs.any (installs .toList)) :
    let xs : List (δ 0).carrier := b.world.runtime _ u.sym δ z' s
    b.world.runtime _ f.sym δ z P s = true ↔ (if all then xs.all P else xs.any P) = true :=
  (quantified_spec g _ _ Q δ z P s all f).trans
    (quantified_list all P (enumerates b imports g u hit δ z' s fin))

def atom? (s : SetTerm b.world) : Option {xs : List Nat // Contents g s xs} := do
  let L := logic p b
  let k := codec p b part
  let i := scalars p b part
  have on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  if let some xs := display? s.erase then
    let ⟨e⟩ ← sameValue? s (display L k xs)
    let n ← numbers? on i hints xs
    have enc := e.trans (display_encode g L k xs n.val n.property)
    return ⟨n.val, (congrArg (g.elts nums Var) enc).trans (g.elts_encode ..)⟩
  let .app (.app _ z) x := s.erase | none
  let z ← z.check Fin.elim0 .bool
  let x ← x.check Fin.elim0 .nat
  let ⟨n, hn⟩ ← number? on i hints x
  let Q ← full? b.world ["Set","singleton"]
  let f ← match? ["Set","singleton"] (one L k Q)
  let ⟨e⟩ ← sameValue? s (singleton L f z x)
  have eq := one_spec g L k Q f nums (value z) (value x)
  return ⟨[n], by unfold Contents; erw [e, eq, hn]; exact Set.ext fun _ => (List.mem_singleton (α := Nat)).symm⟩

open Indreln.Binders in
/-- Recheck the two closed operands under the binder. Require agreement
with the actual import and match the whole lambda, including its variable. -/
def threshold? (test : Closed b.world (Sugar.setTy .nat)) :
    Option {f : Nat → Bool // value test = f} := do
  let .lam .nat (.app (.app cmp _) c) := test.erase | none
  let Γ := Ctx.push (Fin.elim0 : Ctx 0 0) .nat
  let op ← cmp.check Γ (Basic.cmpTy .nat)
  let x ← c.check Γ .nat
  let r : Ren Fin.elim0 Γ := fun i => i.elim0
  let op ← Recursion.Ranked.narrow r op
  let x ← Recursion.Ranked.narrow r x
  let ⟨eq⟩ ← sameValue? test (threshold op.val x.val)
  have on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  let i := scalars p b part
  let ⟨n, hn⟩ ← number? on i hints x.val
  [Scalar.Comparison.gt, .lt, .le, .ge].findSome? fun c => do
    let ⟨cmp⟩ ← order? on i c op.val
    have v : value test = fun y => value op.val y (value x.val) := eq
    return ⟨fun y => c.eval y n, by erw [v, cmp, hn]; rfl⟩

def filtered? (s : SetTerm b.world) : Option {xs : List Nat // Contents g s xs} := do
  let .app (.app (.app _ z) test) x := s.erase | none
  let z ← z.check Fin.elim0 .bool
  let test ← test.check Fin.elim0 (Sugar.setTy .nat)
  let x ← x.check Fin.elim0 (set .nat)
  let ⟨P, eq⟩ ← threshold? b part hints test
  let ⟨xs, X⟩ ← atom? b part g hints x
  let Q ← full? b.world ["Set","filter"]
  let f ← match? ["Set","filter"] (filtering (logic p b) (codec p b part) Q)
  let t := lem_app% (Term.global ⟨_, f.sym, fun _ => .nat⟩) [z, test, x]
  let ⟨e⟩ ← sameValue? s t
  have spec := filter_spec g (logic p b) (codec p b part) Q nums (value z) (value test) (value x) f
  return ⟨xs.filter P, by unfold Contents; erw [e, spec, X, eq]; exact Set.ext fun _ => (List.mem_filter (as := xs)).symm⟩

/-- Combine two finite displays without relying on syntactic inequality of numerals. -/
def contents? (s : SetTerm b.world) : Option {xs : List Nat // Contents g s xs} :=
  atom? b part g hints s <|> filtered? b part g hints s <|> do
    let .app (.app (.app _ z) x) y := s.erase | none
    let z ← z.check Fin.elim0 .bool
    let x ← x.check Fin.elim0 (set .nat)
    let y ← y.check Fin.elim0 (set .nat)
    let a ← atom? b part g hints x
    let c ← atom? b part g hints y
    [Binary.union, .inter, .diff].findSome? fun o => do
      let u ← symbol? b.world o.op
      let ⟨e⟩ ← sameValue? s (combine o u z x y)
      if job : b.files.jobs.any (installs o.op) then
        have ok := combined b imports g a.property c.property o u job z
        return ⟨_, Contents.of_eq g ok e⟩
      else none

abbrev Result (q : Closed w .bool) := {v : Bool // value q = true ↔ v = true}

def answer {q : Closed w .bool} (P : Prop) [Decidable P] (e : value q = true ↔ P) : Result q :=
  ⟨decide P, e.trans decide_eq_true_iff.symm⟩

def equal? (q : Closed b.world .bool) : Option (Result q) := do
  let .app (.app op x) y := q.erase | none
  let x ← x.check Fin.elim0 (set .nat)
  let y ← y.check Fin.elim0 (set .nat)
  let a ← contents? b imports part g hints x
  let c ← contents? b imports part g hints y
  let op ← op.check Fin.elim0 (Basic.cmpTy (set .nat))
  let ⟨e⟩ ← sameValue? q (lem_app% op [x,y])
  have on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  let ⟨law⟩ ← Recursion.Ranked.equality b.world on 6 op
  return answer (a.val ⊆ c.val ∧ c.val ⊆ a.val)
    (by rw [e]; exact (law _ _).trans (Contents.equal g a.property c.property))

def predicate? (q : Closed b.world .bool) : Option (Result q) := do
  let .app (.app (.app _ z) x) y := q.erase | none
  let z ← z.check Fin.elim0 .bool
  let y ← y.check Fin.elim0 (set .nat)
  let a ← contents? b imports part g hints y
  if let some s := x.check Fin.elim0 (set .nat) then
    let c ← contents? b imports part g hints s
    let u ← symbol? b.world .proper
    let ⟨e⟩ ← sameValue? q (proper u z s y)
    if job : b.files.jobs.any (installs .proper) then
      have ok := smaller b imports g c.property a.property u job z
      return answer (c.val ⊆ a.val ∧ ¬ a.val ⊆ c.val) (by rw [e]; exact ok)
    else none
  let x ← x.check Fin.elim0 .nat
  let m ← symbol? b.world .member
  have on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  let n ← number? on (scalars p b part) hints x
  if job : b.files.jobs.any (installs .member) then
    have law := tested b imports g a.property m job z x
    have ok : value (test m .nat z x y) = true ↔ n.val ∈ a.val := n.property ▸ law
    if let some e := sameValue? q (test m .nat z x y) then
      return answer (n.val ∈ a.val) (by rw [e.down]; exact ok)
    let L := logic p b
    let f ← match? ["Set","NIN"] (negative L m)
    let ⟨e⟩ ← sameValue? q (notMember L f z x y)
    have neg := negative_spec L m f nums (value z) (value x) (value y)
    return answer (n.val ∉ a.val) (by rw [e]; exact neg.trans (not_congr ok))
  else none

/-- Open one saved application, leaving its argument untouched. This
lets a source definition of null expose the comparator it really uses. -/
def applied? (q : Closed b.world .bool) : Option (Result q) := do
  let .app f x := q.erase | none
  let f ← f.check Fin.elim0 ((set .nat).arr .bool)
  let x ← x.check Fin.elim0 (set .nat)
  let ⟨e⟩ ← sameValue? q (.app f x)
  let u := Recursion.Ranked.field b.world (by rw [b.files.extension.rules_eq]; rfl) f
  let .app (.app op _) y := (Directives.Linker.beta (.app u.val x)).erase | none
  let op ← op.check Fin.elim0 (Basic.cmpTy (set .nat))
  let y ← y.check Fin.elim0 (set .nat)
  let term := lem_app% op [x,y]
  let ⟨same⟩ ← sameValue? (.app u.val x) term
  let v ← equal? b imports part g hints term
  have step : value q = value term := e.trans ((congrFun u.property.symm (value x)).trans same)
  return ⟨v.val, by rw [step]; exact v.property⟩

def quantifier? (q : Closed b.world .bool) : Option (Result q) := do
  let .app (.app (.app _ z) test) x := q.erase | none
  let z ← z.check Fin.elim0 .bool
  let test ← test.check Fin.elim0 (Sugar.setTy .nat)
  let x ← x.check Fin.elim0 (set .nat)
  let ⟨P, eq⟩ ← threshold? b part hints test
  let ⟨xs, X⟩ ← contents? b imports part g hints x
  [true,false].findSome? fun all => do
    let Q ← full? b.world (quantKey all)
    let f ← match? (quantKey all) (quantified (logic p b) (codec p b part) Q all)
    let t := lem_app% (Term.global ⟨_, f.sym, fun _ => .nat⟩) [z, test, x]
    let ⟨e⟩ ← sameValue? q t
    have spec := quantified_spec g (logic p b) (codec p b part) Q nums (value z) (value test) (value x) all f
    have ok : value q = true ↔ Quantifies all P {n | n ∈ xs} := by erw [e, spec, X, eq]
    return ⟨_, ok.trans (quantified_list all P (dedup_enumerates xs))⟩

def positive? (q : Closed b.world .bool) : Option (Result q) :=
  predicate? b imports part g hints q <|> equal? b imports part g hints q <|>
    quantifier? b imports part g hints q <|> applied? b imports part g hints q

def boolean? (q : Closed b.world .bool) : Option (Result q) :=
  positive? b imports part g hints q <|> do
    let .app _ u := q.erase | none
    let u ← u.check Fin.elim0 .bool
    let L := logic p b
    let _ := b.world.types
    let ⟨eq⟩ ← sameValue? q (L.neg u)
    let v ← positive? b imports part g hints u
    return answer (v.val ≠ true)
      (by rw [eq]; exact (Sugar.eval_neg L Fin.elim0 _ u).trans (not_congr v.property))

theorem closed_iff (x : Closed w .bool) :
    (formula x).holds (Development.runtime w) ↔ value x = true :=
  Proofs.closed_iff x

/-- The exact obligation with its sign. Applies also to a development
with a separately supplied ordered conversion. -/
abbrev Signed (k : Key) := (q : Shallow.NamedObligation b k) × {v : Bool // q.Holds ↔ v = true}

/-- Recheck the whole sentence before applying a closed rule. -/
def decideWith? (rule : (x : Closed b.world .bool) → Option (Result x)) (k : Key) :
    Option (Signed b k) := do
  if hit : (b.obligation? k).isSome then
    let q := Shallow.namedObligation b k hit
    let some body := body? q.claim.sentence | none
    let some x := body.check Fin.elim0 .bool | none
    let some eq := matches? b.world q.claim.sentence (formula x) | none
    let some v := rule x | none
    return ⟨q, v.val, (eq.down _).trans ((closed_iff x).trans v.property)⟩
  else none

/-- False refutes this exact sentence. No result means unrecognized. -/
def decide? (k : Key) : Option (Signed b k) :=
  decideWith? b (boolean? b imports part g hints) k

open Development
variable {b} {key : Key} (q : Signed b key)

theorem Signed.atOrigin :
    q.1.claim.body.sentence.holds (runtime q.1.claim.origin) ↔ q.2.val = true :=
  (obligation_origin q.1.claim).symm.trans q.2.property

theorem Signed.hol4 (V : HOL4.FromLem.Family.Supply) :
    ((hol4 V).I.obj (adapted b)).Entails ∅ (HOL4.FromLem.Family.sentence V q.1.claim.sentence) ↔ q.2.val = true :=
  (obligation_target_iff _ ((toHOL4 V).ρ.app _) (hol4_expansive V _)).symm.trans q.2.property

theorem Signed.isabelle :
    (isabelle.I.obj (adapted b)).Entails ∅ (ToIsabelle.translate q.1.claim.sentence) ↔ q.2.val = true :=
  (obligation_target_iff _ (toIsabelle.ρ.app _) (isabelle_expansive _)).symm.trans q.2.property

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite
