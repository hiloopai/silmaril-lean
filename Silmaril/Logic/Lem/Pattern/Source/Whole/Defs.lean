module

public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Reconstruction.Whole.Matching

/-! # The one written initializer of a simultaneous Lem pattern binding -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source.Whole
open Core Elaboration Reconstruction.Whole

/-- The type, scope and all names of this job come from the written
pattern. No projected term or child lowering occurs in this rule. -/
structure Header (V : Linker.Profile) (w : World) (s : Scope) (ts : Surface.Targets)
    (b : Surface.Binding Surface.Expr) (pub : Publication) where
  lib : Linker.Imports w.frame
  ev : V.Evidence w.frame
  src : Surface.Pattern
  lhs : Linker.lhs? s.visible (.value (.plain ts b)) = some (src, annotate b.annotation b.body)
  type : Ty 0
  annotation : ∀ ty ∈ b.annotation, TypeIn s.visible [] ty.val type
  pat : @Pat w.frame.types (V.observations ev) _ 0 w.frame.runtime type
  linear : letI := w.frame.types; letI := V.observations ev; pat.Linear
  resolved :
    letI := w.frame.types
    letI := V.observations ev
    (V.resolver ev lib s.visible []).resolve [] src type = .ok ⟨pat,linear⟩
  consistent : TupleArity.Consistent (TupleArity.ofPattern src)
  total : letI := w.frame.types; letI := V.observations ev; Linker.Total pat
  published : letI := w.frame.types; letI := V.observations ev; pub = Linker.publication pat
  fresh : ∀ x ∈ pub.values, w.lookup (s.key x) = none

variable {V : Linker.Profile} {w v : World} {s : Scope} {ts b pub} {sp : Surface.Span}
    {P : Profile} (h : Header V w s ts b pub)

/-- The new binders are visible only after the job. Its single operand
has empty locals and parameters, even for a constructor-headed lhs. -/
abbrev Header.context (P : Profile) : Context :=
  ⟨[], [], Fin.elim0, h.type, P.forms w s.visible []⟩

abbrev Header.plan (P : Profile) : Plan ⟨sp,.value (.plain ts b)⟩ :=
  fun _ => Family.single (h.context P)

/-- A key for an ambiguous product needs the grouping of the source
initializer and a projection through the pattern. The signature and
the inferred key at the actual destination must agree with the binder. -/
def Header.Registered (v : World) : Prop :=
  letI := w.frame.types
  letI := V.observations h.ev
  let l := h.pat.scope []
  ∀ i, ∃ (sym : v.frag.Const (Linker.scheme l i))
      (g : Linker.Keys.BinderKey w s h.src (annotate b.annotation b.body) h.type (l.get i)),
    v.lookup (Linker.key s l i) = some ⟨_,sym⟩ ∧
    v.inferred.lookup (Linker.key s l i) = g.group.map (fun k => ⟨_,Linker.binderKey l i k⟩)

def contract (V : Linker.Profile) (P : Profile) : Contract :=
  fun {w v} _ s d pub =>
    match d with
    | ⟨_,.value (.plain ts b)⟩ => fun plan => ∃ h : Header V w s ts b pub, h.Registered v ∧ plan = h.plan P
    | _ => fun _ => False

abbrev Header.Tree (P : Profile) := (h.context P).Tree w s.visible b.body.val

def Header.pack (f : Extension w v) (reg : h.Registered v) (x : h.Tree P) :
    Reconstruction.Whole.Installation (contract V P) f s ⟨sp,.value (.plain ts b)⟩ pub :=
  ⟨h.plan P, ⟨h,reg,rfl⟩, Fin.cases (fun _ => x) (fun i => i.elim0)⟩

/-- Equality with an original saved body, through the actual symbol map.
Preferred inline replacements play no part in this comparison. -/
def Original (f : Extension w v) (k : Key) {sig : Scheme} (u : Body w.frag sig) : Prop :=
  (v.bodyAt k).map SavedBody.expansion = some ⟨sig,u.map f.hom⟩

structure Header.Matches (A : Alignment P) (f : Extension w v) (x : h.Tree P) : Prop where
  registered : h.Registered v
  meets : x.Meets (A.code w s.visible []) (A.ok w s.visible [])
  checked : Linker.Justified w s.visible
    (Linker.child (ps := []) [] (annotate b.annotation b.body) (x.emit (A.code w s.visible [])))
  original :
    letI := w.frame.types
    letI := V.observations h.ev
    ∀ i, Original f (Linker.key s (h.pat.scope []) i) (Linker.project h.pat (x.emit (A.code w s.visible [])) i)

/-- The exact plan and tree used to read *every* installed projection. -/
def law (V : Linker.Profile) (A : Alignment P) : Contract.Law (contract V P) :=
  fun {w _ f s d pub} =>
    match d with
    | ⟨_,.value (.plain ts b)⟩ => fun inst =>
      ∃ (h : Header V w s ts b pub) (x : h.Tree P) (ok : h.Matches A f x),
        h.pack f ok.registered x = inst
    | _ => fun _ => False

end Silmaril.Logic.Lem.Pattern.Source.Whole
