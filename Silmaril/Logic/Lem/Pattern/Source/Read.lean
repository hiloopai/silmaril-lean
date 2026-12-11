module

public import Silmaril.Logic.Lem.Pattern.Source.Rows
public import Silmaril.Logic.Lem.Directives.Linker.Agreement
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms

/-! # Local pattern proposals for the mixed syntax reader -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source
open Core Linker Reconstruction.Expression
open Pattern.Expression (Rows packed)

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps : List String} {l : Locals ps.length} {a r : Ty ps.length} {rows : Rows}

def gather {n : Nat} {β : Fin n → Type} (f : ∀ i, Option (β i)) : Option (∀ i, β i) :=
  (Read.children? (fun i => (f i).map ULift.up)).map fun xs i => (xs i).down

def arms? (R : Resolver M ps.length) (l : Locals ps.length) (a : Ty ps.length) (rows : Rows) :
    Option (Arms R l a rows) := do
  if ne : rows ≠ [] then
    let ar ← (TupleArity.check default rows.arities).toOption
    let pat (i : Fin rows.length) := R.resolve l (rows.get i).1 a
    let each (i : Fin rows.length) : Option {p // pat i = .ok p} :=
      match pat i with
      | .ok p => some ⟨p,rfl⟩
      | .error _ => none
    let p ← gather each
    return ⟨fun i => (p i).val.val, fun i => (p i).val.property, fun i => (p i).property, ar.down, ne⟩
  else none

variable {R : Resolver M ps.length}

/-- Candidate bodies may come from any elaborator. The common reader
will independently reconstruct each child against the original syntax. -/
def Arms.candidates? (A : Arms R l a rows) (go : Pattern.Expression.Lower F ps.length) (r : Ty ps.length) :
    Option (∀ i, (A.sites r i).Code F) :=
  gather fun i => ((Pattern.Expression.expect go r ((A.pat i).scope l) (rows.get i).2).toOption).map
    (scope _).property.outward

variable {w : Elaboration.World} {obs : @Observations w.types} (R : @Resolver w.types obs _ w.runtime ps.length)
  (L : @Includes w.types _ _ w.runtime (@Lists.model w.types)) (go : Pattern.Expression.Lower w.frag ps.length)

def finish? {q : Site ps} {n : Nat} {qs : Fin n → Site ps} (t : q.Code w.frag)
    (tag : Form R q qs) (bs : ∀ i, (qs i).Code w.frag) (full : strict tag bs) :
    Option (Read.Proposal w (code (R := R) L) strict q t) :=
  (Directives.Linker.sameSyntaxWith w.symbolEq (code L tag bs).erase t.erase).map
    fun eq => ⟨n,qs,tag,bs,Term.erase_injective eq.down,full⟩

variable {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode}

def input? (src : Surface.Expr) (rows : Rows) (h : Input R e src rows) (t : Term w.frag Γ r) :
    Option (Read.Proposal w (code (R := R) L) strict ⟨ls,Γ,e,r⟩ t) :=
  letI := w.types
  letI := obs
  do
    let ⟨l,s⟩ := locals ls Γ
    let some ⟨a,u⟩ := (go l src none).toOption | none
    let some A := arms? R l a rows | none
    let some bs := A.candidates? go r | none
    if ok : covered (A.clauses bs) = true then
      let xs : ∀ i, Site.Code w.frag (Fin.cons (α := fun _ => Site ps) (atScope l src a) (A.sites r) i) :=
        Fin.cases ((scope l).property.outward u) bs
      have full := A.of_covered bs ok
      have ready : strict (Form.input s h A) xs := by
        cases h
        · exact full
        · exact fun δ ρ => full δ ρ _
      finish? R L t (.input s h A) xs ready
    else none

def parameters? {k} (ts : Ctx ps.length (k+1)) (b : Ty ps.length) (rows : Rows)
    (h : Parameters e (k+1) rows) (t : Term w.frag Γ r) :
    Option (Read.Proposal w (code (R := R) L) strict ⟨ls,Γ,e,r⟩ t) :=
  letI := w.types
  letI := obs
  do
    if eq : Ty.arrows ts b = r then
      let ⟨l,s⟩ := locals ls Γ
      let some A := arms? R l (packed ts) rows | none
      let some bs := A.candidates? go b | none
      if ok : covered (A.clauses bs) = true then
        let tag : Form R ⟨ls,Γ,e,r⟩ (A.sites b) := eq ▸ Form.function s ts h A
        have ready : strict tag bs := by subst r; exact A.of_covered bs ok
        finish? R L t tag bs ready
      else none
    else none

/-- Recognize only full ordered matrices. Exact re-emission includes
the unreachable code and every symbol instance. -/
def propose : Read.Proposer w (code (R := R) L) strict
  | ⟨_,_,.cases (some src) rows,_⟩, t => input? R L go src rows (.cases ..) t
  | ⟨_,_,.letIn b rhs,_⟩, t =>
    let v := Pattern.Expression.localBinding R b
    input? R L go v.2 [(v.1,rhs)] (.letIn ..) t
  | ⟨_,_,.cases none rows,.arr a b⟩, t => parameters? R L go (fun _ : Fin 1 => a) b rows (.cases rows) t
  | ⟨_,_,.lambda (p :: qs) rhs,r⟩, t =>
    match Pattern.Expression.domains R (p :: qs) (some r) with
    | .ok (ts, some b) => parameters? R L go ts b _ (.lambda p qs rhs) t
    | _ => none
  | _, _ => none

end Silmaril.Logic.Lem.Pattern.Source
