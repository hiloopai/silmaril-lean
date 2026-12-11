module

public import Silmaril.Logic.Lem.CrossTarget.Compound.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Tuple.Claims

/-! # Sufficient checks for linked, possibly open, obligations -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Compound
open Core Elaboration

variable {l r u : World} {ss : Sources} {manual : Bool} {s : Scheme}

/-- Recover a pair from equal reducts on a shared fragment. -/
def Pair.ofReduct {F : Fragment} (f : Hom F l.frag) (g : Hom F r.frag)
    (eq : (Development.runtime l).reduct f = (Development.runtime r).reduct g)
    (x : F.Const s) : Pair l r :=
  ⟨s, f s x, g s x, by
    change HEq (((Development.runtime l).reduct f).terms s x) (((Development.runtime r).reduct g).terms s x)
    rw [eq]⟩

/-- Lists and data share their intrinsic interpretation on common carriers. -/
def intrinsic (types : l.types = r.types) (hl : l.rules.isSome) (hr : r.rules.isSome)
    (numerals : List Nat := []) : List (Pair l r) :=
  let data {s} (x : Data.Sym s) : Pair l r :=
    .ofReduct l.data r.data (by
      dsimp only [Development.runtime, Interpretation.reduct]
      rw [l.dataLaw hl, r.dataLaw hr, types]) x
  let lists {s} (x : Lists.Sym s) : Pair l r :=
    .ofReduct l.lists r.lists (by
      dsimp only [Development.runtime, Interpretation.reduct]
      rw [l.listsLaw hl, r.listsLaw hr, types]) x
  [data .cond, data .pair, data .fst, data .snd, data .succ, lists .nil, lists .cons, lists .foldr] ++
    numerals.map fun n => data (.numeral n)

def basis (b : Linked ss manual) (types : (world b.hol).types = (world b.isa).types)
    (numerals : List Nat := []) : List (Pair (world b.hol) (world b.isa)) :=
  intrinsic types (by rw [b.hol.development.files.extension.rules_eq]; rfl)
    (by rw [b.isa.development.files.extension.rules_eq]; rfl) numerals

/-- Recognize full quantification via the two laws about all predicates. -/
def universal? {n m} (x : Ref l.frag n) (y : Ref r.frag m) : Option (Pair l r) := do
  let ⟨s, a, _⟩ := x
  let ⟨t, b, _⟩ := y
  if h : s = t then
    let .universal p := l.observe s a | none
    let .universal q := r.observe t b | none
    return ⟨t, h ▸ a, b, by cases h; exact p.trans q.symm⟩
  else none

/-- Use a canonical lookup from the fragment certified by `Linked.agreement?`. -/
def ofKey? (ok : AgreesOn u l r) (key : Key) : Option (Pair l r) :=
  match a : u.lookup key, b : l.lookup key, c : r.lookup key with
  | some ⟨s, _⟩, some ⟨t, x⟩, some ⟨v, y⟩ =>
    if h : t = s then
      if i : v = s then
        some ⟨s, h ▸ x, i ▸ y, by cases h; cases i; exact binding ok a b c⟩
      else none
    else none
  | _, _, _ => none

variable {n d : Nat} {Γ : Ctx n d} {a : Ty n}

/-- Propose the first pair of certified full quantifiers in the two terms. -/
def withUniversal {m e} {Δ : Ctx m e} {b : Ty m} (pairs : List (Pair l r))
    (p : Term l.frag Γ a) (q : Term r.frag Δ b) : List (Pair l r) :=
  let extra := (ToHOL.refs p).findSome? fun c =>
    match l.observe c.scheme c.sym with
    | .universal _ => (ToHOL.refs q).findSome? (universal? c)
    | _ => none
  pairs ++ extra.toList

/-- Both term images use the original instances, including phantom arguments. -/
def term? (pairs : List (Pair l r)) (types : l.types = r.types)
    (x : Term l.frag Γ a) (y : Term r.frag Γ a) (passes := 0) (keep : List Key := []) :
    Option (PLift (Agree types x y)) := do
  let p := expand l x passes keep
  let q := expand r y passes keep
  let ps := withUniversal pairs p q
  let f := p.map (rename ps)
  let g := q.map (Hom.right (F := l.frag))
  let ⟨h⟩ ← Directives.Linker.sameSyntaxWith (l.symbolEq.sum r.symbolEq) f.erase g.erase
  return ⟨agree ps types x y passes (Term.erase_injective h)⟩

/-- Check inputs of all shared named claims without evaluating or
expanding either claim. Use on the whole import closure. -/
def checkBinders (xs : List (Obligation l)) (ys : List (Obligation r)) :
    Check (PLift (MatchBinders xs ys)) :=
  if ok : (xs.map (·.key)).Nodup ∧ (ys.map (·.key)).Nodup then
    if same : ∀ a ∈ xs, ∀ b ∈ ys, a.key = b.key → binders a = binders b then .ok ⟨ok.1, ok.2, same⟩
    else reject default "different claim parameters or local types"
  else reject default "ambiguous named claim"

/-- Compare the complete typed matrices, including types of unused locals.
Also propose a pair of full quantifiers from actual occurrences. -/
def sentence? (pairs : List (Pair l r)) (types : l.types = r.types)
    (x : Sentence l.frag) (y : Sentence r.frag) (passes := 0) (keep : List Key := []) :
    Option (PLift (Aligned types x y)) := do
  let p := expand l x.body passes keep
  let q := expand r y.body passes keep
  let ps := withUniversal pairs p q
  let ⟨h⟩ ← ToIsabelle.Tuple.compareMatrix (l.symbolEq.sum r.symbolEq)
    (p.map (rename ps)).close (q.map Hom.right).close
  return ⟨aligned ps types x y passes h⟩

variable (b : Linked ss manual) (types : (world b.hol).types = (world b.isa).types)

def named? (pairs : List (Pair (world b.hol) (world b.isa))) (key : Key)
    (passes := 0) (keep : List Key := []) : Option (Named b types key) :=
  match h : b.hol.development.obligation? key, i : b.isa.development.obligation? key with
  | some x, some y => (sentence? pairs types x.sentence y.sentence passes keep).map fun p =>
    ⟨⟨x, h⟩, ⟨y, i⟩, p.down⟩
  | _, _ => none

/-- The certificate includes lookup of both original symbols, even if the
two environments use different indices for the same key. -/
abbrev Registered (l r : World) (k : Key) :=
  {p : Pair l r // l.lookup k = some ⟨p.scheme, p.left⟩ ∧ r.lookup k = some ⟨p.scheme, p.right⟩}

/-- Compare a final-instance retranslation with its original registration in
the designated runtime. The ambient definitions used as equations must be
identified by scheme and symbol, including phantom parameters. -/
def expandedReplay? {t k} {d : Spine t ss} (r : Spine.Replay d k)
    (passes : Nat) (keep : List Key := []) :
    letI := d.world.types
    Option {c : d.world.frag.Const r.out.1.lower //
      d.world.lookup k = some ⟨_, c⟩ ∧ d.world.runtime _ c = r.out.2.value d.world.runtime} :=
  let w := d.world
  letI := w.types
  match w.bodyAt k with
  | none => none
  | some ⟨s, c, found, b, h⟩ =>
    if eq : s = r.out.1.lower then by
      subst s
      let x := expand w b passes keep
      let y := expand w r.out.2 passes keep
      exact (Directives.Linker.compareBodiesWith w.symbolEq x y).map fun ok =>
        ⟨c, found, (funext h).trans ((expand_value b passes keep).symm.trans
          ((ok.down _ w.runtime).trans (expand_value r.out.2 passes keep)))⟩
    else none

/-- Preservation after checked expansion, at every type and dictionary assignment. -/
theorem expanded_denotes {t k} {d : Spine t ss} (r : Spine.Replay d k) {passes keep}
    (ok : (expandedReplay? r passes keep).isSome) :
    let c := ((expandedReplay? r passes keep).get ok).val
    InSources d.source.inputs r.scope.path r.decl.val ∧ active t r.decl.val ∧
      d.world.lookup k = some ⟨r.out.1.lower, c⟩ ∧ r.SourceValue (d.world.runtime _ c) := by
  obtain ⟨src, on, law⟩ := r.sourceValue
  have both := ((expandedReplay? r passes keep).get ok).property
  exact ⟨src, on, both.1, by rw [both.2]; exact law⟩

/-- A previously certified declaration can now be used in larger terms. -/
def comparedPair? {k s t} {x : Body l.frag s} {y : Body r.frag t}
    (pairs : List (Pair l r)) (types : l.types = r.types)
    (left : Compared l k x) (right : Compared r k y) (passes := 0) (keep : List Key := []) :
    Option (Registered l r k) :=
  if h : s = t then by
    subst t
    exact (term? pairs types x y passes keep).map fun e =>
      ⟨⟨s, left.symbol, right.symbol, compared left right e.down⟩, left.value.1, right.value.1⟩
  else none

/-- Compare saved bodies at an exact canonical key. This requires both
lookups and agreement of the entire scheme. It does not replay an
instance installation or resolve a source alias. -/
def savedPair? (pairs : List (Pair l r)) (types : l.types = r.types)
    (k : Key) (passes := 0) :
    Option {p : Pair l r // l.lookup k = some ⟨p.scheme, p.left⟩ ∧ r.lookup k = some ⟨p.scheme, p.right⟩} :=
  match l.bodyAt k, r.bodyAt k with
  | some ⟨s, a, ha, x, u⟩, some ⟨t, b, hb, y, v⟩ =>
    if h : s = t then by
      subst t
      exact (term? pairs types x y passes).map fun ok =>
        ⟨⟨s, a, b, symbols_agree (funext u) (funext v) ok.down⟩, ha, hb⟩
    else none
  | _, _ => none

/-- Recover the literal tests from the pattern rules in the final frame. -/
def literalTests {t ss} (d : Standard.Linked t ss) : Pattern.Linker.Imports (world d).frame :=
  let p := d.prepared
  let i := p.casePart (p.syntaxPart p.expressionPart)
  let j := (Component.right (a := p.viewRules) (b := Pattern.Linker.rulesWith p.patterns t p.types) rfl).trans i
  Pattern.Linker.imports j d.development.files.extension.rules_eq d.development.files.extension.types_eq

/-- A pair for the same literal test, using the two pattern component laws. -/
def patternPair {ss m} (b : Linked ss m) (types : (world b.hol).types = (world b.isa).types)
    (z : Pattern.Primitives.Sym s) : Pair (world b.hol) (world b.isa) :=
  letI := (world b.hol).types
  let x := (literalTests b.hol).tests
  let f := x.hom
  have lEq := x.agrees
  letI := (world b.isa).types
  let y := (literalTests b.isa).tests
  let g := y.hom
  have rEq := y.agrees
  .ofReduct f g (by
    dsimp only [Development.runtime, Interpretation.reduct, f, g]
    erw [lEq, rEq]
    exact congrArg (fun D => (⟨D, @Pattern.Primitives.model D⟩ : Interpretation _)) types) z

set_option maxHeartbeats 600000 in
/-- Retain each selection's original job and certificate of local final
instance fidelity alongside the agreement at the shared public key. -/
structure Final (name : Key) where
  shared : Shared (world b.hol) (world b.isa) (exports b.hol) (exports b.isa) name
  hol : CheckedReplay b.hol shared.key
  isa : CheckedReplay b.isa shared.key
  signature : hol.1.out.1 = isa.1.out.1
  pair : Pair (world b.hol) (world b.isa)
  left : (world b.hol).lookup shared.key = some ⟨pair.scheme, pair.left⟩
  right : (world b.isa).lookup shared.key = some ⟨pair.scheme, pair.right⟩

/-- Require both per-selection replays, identical source qualifications
and agreement of the two retranslated bodies over the supplied pairs. -/
def checkFinal (pairs : List (Pair (world b.hol) (world b.isa))) (name : Key)
    (passes := 0) (fuel := 512) (keep : List Key := []) : Check (Final b name) := do
  let ⟨x, h, i⟩ ← b.checkFinal name fuel
  if e : h.1.out.1 = i.1.out.1 then
    match comparedPair? pairs types h.2 i.2 passes keep with
    | some p => return ⟨x, h, i, e, p.val, p.property.1, p.property.2⟩
    | none => reject h.1.decl.span s!"cannot confirm cross-target agreement of {repr x.key}"
  else reject i.1.decl.span s!"different replay qualifications for {repr x.key}"

end Silmaril.Logic.Lem.CrossTarget.Compound
