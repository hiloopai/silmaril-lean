module

public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Headers
public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Template
public import Silmaril.Logic.Lem.Directives.Linker.Sized.Defs

/-! # Exact source operands of declarations with a target representation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings
open Core Elaboration Directives.Linker

/-- A fresh template must implement exactly the local promise, if any.
An override keeps the scheme and identity of a preceding declaration. -/
inductive Destination (g : Store) (s : Scope) (k : Key) (sig : Signature) :
    Option String → Publication → Store → Type where
  | fresh {x} : k = s.key x → g.Vacant k → (s.pending.lookup x = none ∨ s.pending.lookup x = some sig) →
      (Qualified.inventory g).specs.lookup k = none →
      Destination g s k sig (some x) (templatePub k (some x)) (g.add [(k, sig.scheme)])
  | replace : Live g k sig.scheme → Destination g s k sig none (annotateKey k) g
  | printer {pub} : Live g k sig.scheme → Recorded s (External.slot false k) pub →
      Destination g s k sig none pub g

def single {d} (ps : List String) (j : Field.Input ps.length) (foreign := false) : Plan d :=
  fun _ => .single {params := ps, locals := j.locals, ctx := j.ctx, type := j.result, foreign}

def holes {d : Surface.Decl} (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (types : Fin (Whole.operands d.val).length → Ty ps.length) : Plan d :=
  fun i => .single {params := ps, locals := ls, ctx := Γ, type := types i, foreign := true}

abbrev Width (sig : Numeric.Source.Signature) :=
  {ν : Numeric.Assignment sig.params.sizes.length // Numeric.Satisfies sig.scheme.ranges ν}

def sized {d} (sig : Numeric.Source.Signature) (populated : ∃ ν, Numeric.Satisfies sig.scheme.ranges ν)
    (j : Width sig → Field.Input sig.params.types.length) : Plan d := fun _ =>
  ⟨Width sig, let ⟨ν, h⟩ := populated; ⟨⟨ν, h⟩⟩, fun ν =>
    ⟨sig.params.types, (j ν).locals, (j ν).ctx, (j ν).result, sig.params.sizes.zip (List.ofFn ν.val), false⟩⟩

def defineFamily (g : Store) (k : Key) (sig : Numeric.Source.Signature) : Store :=
  {g with numeric := .signature k ⟨sig, []⟩ :: g.numeric}

def defineForward (g : Store) (k : Key) (q : Classes.Qualified) : Store :=
  {g with ordinary := .definition k q :: g.ordinary}

/-- Original declarations, their exact publications and their operand types.
The surrounding layout checks activation, freshness and scope effects.
A token may occur only under an explicit representation. -/
inductive Rule (t : Surface.Target) (g : Store) (s : Scope) :
    (d : Surface.Decl) → Publication → Store → Plan d → Type 1 where
  | header {d pub} : (h : Header t g s d.val pub) → (emp : Whole.operands d.val = []) →
      Rule t g s d pub g (Plan.empty d emp)
  | template {d k x count rhs src pub out} (sig : Signature) (j : Field.Input sig.params.length) :
      TemplateAt t s d.val k x count rhs → Whole.operands d.val = [src] →
      (sig.params.Nodup ∧ count ≤ Directives.arity sig.result) →
      Opening s.visible sig.params src.val (.start sig.result) rhs.val j →
      Destination g s k sig x pub out →
      Rule t g s d pub out (single sig.params j (d.val matches .directive (.termRep ..)))
  | field {l id xs e} (q : Selector t s id xs (.replacement e)) (j : Field.Input q.sig.params.length) :
      Opening s.visible q.sig.params e.val (.start q.sig.result) (Field.template xs e).val j →
      Rule t g s ⟨l, .directive (.termRep t .field id xs (.replacement e))⟩
        (annotateKey q.key) g (single q.sig.params j true)
  | fieldSpecial {l id xs fmt es} (q : Selector t s id xs (.special fmt es))
      (formals : External.Prefix (xs.map (·.val)).length) (types : Fin es.length → Ty formals.params.length) :
      formals.scheme = q.sig.scheme → (External.Format.split fmt.toList).2.length = es.length →
      Rule t g s ⟨l, .directive (.termRep t .field id xs (.special fmt es))⟩
        (annotateKey q.key) g (holes formals.params (xs.map (·.val)) formals.domains types)
  | special {d pub} (a : External.Special t s d.val) (q : External.Prefix a.locals.length)
      (types : Fin (Whole.operands d.val).length → Ty q.params.length) :
      Live g a.key q.scheme → Recorded s (External.slot false a.key) pub →
      Rule t g s d pub g (holes q.params a.locals q.domains types)
  | sized {l id xs e x sig} (origin : Sized.Promise t t s id xs e x sig)
      (j : Width sig → Field.Input sig.params.types.length) :
      g.Vacant (s.key x) →
      (∀ ν, Opening s.visible sig.params.types e.val (.start (sig.scheme.body.erase ν.val))
        (Field.template xs e).val (j ν)) →
      Rule t g s ⟨l, .directive (.termRep t .function id xs (.replacement e))⟩
        {families := [x]} (defineFamily g (s.key x) sig) (Settings.sized sig origin.populated j)
  | reserve {l n ascii ty}
      (a : Classes.Source.SignatureIn s.visible ((Qualified.inventory g).constraints s.visible) ty) :
      g.Vacant (s.key n.val) → Rule t g s ⟨l, .spec n ascii ty⟩ (Forward.publication n.val ascii a)
        {g with ordinary := .specification (s.key n.val) (a.sig.params, a.qualified) :: g.ordinary}
        (Plan.empty _ rfl)
  | forward {d k} (a : Forward.Written t s d.val k) (sig : Signature)
      (needs : List (Classes.Requirement sig.params.length)) (j : Field.Input sig.params.length) :
      (Qualified.inventory g).specs.lookup k = some (sig.params, ⟨sig.scheme, needs⟩) →
      g.Vacant k → Opening s.visible sig.params a.rhs.val (.start sig.result) a.closed.val j →
      Rule t g s d (annotateKey k) (defineForward g k ⟨sig.scheme, needs⟩) (single sig.params j)

end Silmaril.Logic.Lem.Reconstruction.Language.Settings
