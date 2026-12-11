module

public import Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed.Meaning

/-! # Interpretation obligations of typed Lem directives -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Settings
open Core Elaboration Directives.Linker

/-- Explicit inputs for one source selection. A missing module, format,
named sort, native type or selector cannot supply its corresponding law. -/
structure Interpretation (D : TypeModel) where
  tokens : TokenEnv D
  modules : List String := []
  types : List (String × Datatype.Source.Entry) := []
  formats : External.Formats D := fun _ _ _ _ {_ _} _ _ _ => none
  sorts : External.SortEnv := fun _ _ _ _ {_} _ _ => none
  records : Option Datatype.Adapter.Prepared := none

variable {D : TypeModel} {ns : Namespace} {t : Surface.Target} {g out : Store}
  {s : Scope} {d : Surface.Decl} {pub : Publication} {plan : Plan d} {k : Key}

abbrev Value (D : TypeModel) (sig : Scheme) :=
  (δ : TyEnv sig.arity) → @Val _ D δ sig.body

def TypeRhs.Agrees {ps rhs} (r : TypeRhs ns ps rhs) (I : Interpretation D) (a : ps.Ty) : Prop :=
  match r with
  | .source b _ => ∀ ν δ, (a.erase ν).denote δ = (b.erase ν).denote δ
  | .token (text := text) ys .. =>
    ∃ u, I.types.lookup text = some u ∧ ∃ fits : Datatype.Source.Arg.Fits ys u.params,
      ∀ ν δ, (a.erase ν).denote δ = (Numeric.Source.bindingAt (ps := ps) u ys fits ν).denote δ

def projection {P : Datatype.Adapter.Prepared} {id}
    (f : Datatype.Adapter.FieldSignature P ns id) : Value P.types f.scheme := fun δ =>
  letI := P.types
  let r := (f.record Ty.param).branch
  let value : Val δ (f.scheme.body.subst Ty.param) := fun x => r.project δ x f.id.slot
  f.scheme.body.subst_id ▸ value

/-- Require the genuine projection from an allocated record. A live
value at the same spelling cannot discharge a field equation. -/
def Selector.Agrees {id xs rep} (q : Selector t s id xs rep) (I : Interpretation D)
    (value : Value D q.sig.scheme) : Prop :=
  ∃ P, I.records = some P ∧ P.types = D ∧ ∃ f : Datatype.Adapter.FieldSignature P s.visible id,
    f.scheme = q.sig.scheme ∧ HEq (projection f) value

/-- A qualified representation sees only the public formals. Its law
must therefore hold for every hidden dictionary tuple. -/
def Live.Agrees {sig} (r : Live g k sig) (M : Model g.frag) (Q : Model (Qualified.fragment g))
    (value : Value D sig) : Prop :=
  match r with
  | .plain h => M _ ⟨k, h⟩ = value
  | .qualified (q := q) h => ∀ δ args,
    Curried.uncurry δ (q.domains Ty.param) _ (Q _ (.value k q h) δ) args = value δ

def Header.Means {node} (r : Header t g s node pub) (I : Interpretation D) (M : Model g.frag)
    (Q : Model (Qualified.fragment g)) : Prop :=
  match r with
  | .spelling .. | .flag | .admin .. | .fieldAlias .. | .asciiLabel .. | .fieldRename ..
  | .unavailable .. | .qualifiedUnavailable .. | .fieldUndefined .. => True
  | .backend (names := names) .. => names ⊆ I.modules
  | .carrier _ _ _ a _ rhs _ => rhs.Agrees I a
  | .sorts u _ => ∀ n ν (σ : Fin u.head.arity → Ty n) δ, u.requires ν σ I.sorts δ
  | .family q => ∀ n (σ : Fin q.params.length → Ty n) δ r, q.Realizes σ M δ r
  | .familyAt (xs := xs) _ q =>
    ∀ ν n (σ : Fin (Numeric.Source.partition xs).types.length → Ty n) δ ds r, q.Realizes ν σ M Q δ ds r
  | .operator (text := text) _ h _ _ => h.Agrees M Q (I.tokens text _)
  | .fieldOperator (text := text) q _ => q.Agrees I (I.tokens text _)

def Destination.live {sig x} (u : Destination g s k sig x pub out) : Live out k sig.scheme :=
  match u with
  | .fresh .. => .plain (by simp [Store.add, Store.known])
  | .replace u | .printer u _ => u

def first {src} (h : Whole.operands d.val = [src]) : Fin (Whole.operands d.val).length :=
  Fin.cast (congrArg List.length h.symm) (0 : Fin 1)

def closed {ps : List String} {src rhs a j} (openBody : Opening ns ps src (.start a) rhs j)
    (body : (δ : TyEnv ps.length) → Env δ j.ctx → Val δ j.result) : Value D ⟨ps.length, a⟩ :=
  fun δ => openBody.close (body δ) (fun i => i.elim0)

/-- Evaluate the ordered holes under the *same* actual arguments.
Agreement factors the subject through that exact backend operation. -/
def Factors (I : Interpretation D) (t : Surface.Target) (owner subject : Key) (format : String)
    (ls : List String) (q : External.Prefix ls.length) (types : Fin (Whole.operands d.val).length → Ty q.params.length)
    (ops : (holes q.params ls q.domains types).Value (D := D)) (value : Value D q.scheme) : Prop :=
  ∀ δ, ∃ op, I.formats t owner subject format types q.result δ = some op ∧
    ∀ args, op (fun i => ops i () δ args) = Curried.uncurry δ q.domains q.result (value δ) args

/-- Source laws mention the chosen meanings of the original operands.
Presentation and reservation alone prove no equation. -/
def Rule.Means (r : Rule t g s d pub out plan) (I : Interpretation D)
    (before : Model g.frag) (after : Model out.frag)
    (qbefore : Model (Qualified.fragment g)) (qafter : Model (Qualified.fragment out))
    (ops : plan.Value (D := D)) : Prop :=
  match r with
  | .header h _ => h.Means I before qbefore
  | .template _ _ _ one _ opening dest =>
    dest.live.Agrees after qafter (closed opening (ops (first one) ()))
  | .field q _ opening => q.Agrees I (closed opening (ops (first rfl) ()))
  | .special a q types live _ =>
    ∃ u, live.Agrees before qbefore u ∧ Factors I t s.path a.key a.format a.locals q types ops u
  | .fieldSpecial (l := l) (id := id) (es := es) (xs := xs) (fmt := fmt) q formals types same _ =>
    ∃ u : Value D formals.scheme, q.Agrees I (same ▸ u) ∧
      Factors (d := ⟨l, .directive (.termRep t .field id xs (.special fmt es))⟩)
        I t s.path q.key fmt (xs.map Surface.Located.val) formals types ops u
  | .sized (x := x) (sig := sig) _ _ _ opening =>
    ∃ h, ∀ (ν : Width sig),
      qafter _ (.family (s.key x) ⟨sig, []⟩ h ν.val ν.property) =
        closed (opening ν) (ops (first rfl) ν)
  | .indexed a subject =>
    subject.Agrees I.records qafter (fun ν => closed (a.opening ν) (ops (first rfl) ν))
  | .reserve .. => True
  | .forward (k := k) a sig needs _ _ _ opening =>
    ∃ h, (Live.qualified (k := k) (q := ⟨sig.scheme, needs⟩) h).Agrees after qafter
      (closed opening (ops (first (congrArg Whole.operands a.original)) ()))

end Silmaril.Logic.Lem.Reconstruction.Language.Settings
