module

public import Silmaril.Logic.Lem.Pattern.Source.Rows
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Forms

/-! # Nominal variable names at typed pattern sites -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source
open Core Linker Reconstruction.Expression
open NameRestriction (Table Allowed rowNames)

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps : List String} {l : Locals ps.length} {a : Ty ps.length}
  {R : Resolver M ps.length} {rows : Pattern.Expression.Rows}

/-- Only the additional slots of the original RHSs. No spelling is
assigned to the packed input, a constructor or a global reference. -/
def Arms.Named (A : Arms R l a rows) (rs : Table) : Prop :=
  ∀ i, ∀ b ∈ (A.pat i).scope [], Allowed rs b.2 b.1

instance (A : Arms R l a rows) (rs : Table) : Decidable (A.Named rs) :=
  inferInstanceAs (Decidable (∀ i, ∀ b ∈ (A.pat i).scope [], Allowed rs b.2 b.1))

variable {q : Site ps} {n} {qs : Fin n → Site ps}

def Form.Named (rs : Table) : Form R q qs → Prop
  | .input _ _ A | .function _ _ _ A => A.Named rs

instance (rs : Table) (tag : Form R q qs) : Decidable (tag.Named rs) :=
  match tag with
  | .input _ _ A | .function _ _ _ A => inferInstanceAs (Decidable (A.Named rs))

/-- Compare only the lexical choices needed to reuse the file pass.
A constructor-headed local let must agree on which side binds its arguments. -/
def localAgrees (R : Resolver M ps.length) (ns : Elaboration.Namespace) : Surface.ExprNode → Bool
  | .letIn {head := .function x _, ..} _ =>
    (ns.constructorAt [x.val]).isSome == (R.head? ⟨x, []⟩).isSome
  | _ => true

def Form.agrees (ns : Elaboration.Namespace) : Form R q qs → Bool
  | .input (ls := ls) (e := e) (l := l) (rows := rows) _ _ _ =>
    localAgrees R ns e && rows.all fun row =>
      rowNames ns ls row.1 == Pattern.Expression.namesWith (R.bindsName l) row.1
  | .function (ls := ls) (l := l) (rows := rows) _ _ _ _ =>
    rows.all fun row =>
      rowNames ns ("" :: ls) row.1 == Pattern.Expression.namesWith (R.bindsName l) row.1

/-- Strengthen the local pattern condition in a mixed source reader. -/
def named (rs : Table) : Condition (Form R) F :=
  fun tag children => strict tag children ∧ tag.Named rs

/-- Check the actual typed scopes, also for custom views that the
file's namespace alone cannot classify. No second elaboration. -/
def withNames {w : Elaboration.World} {obs : @Observations w.types}
    {R : @Resolver w.types obs _ w.runtime ps.length} {L : @Includes w.types _ _ w.runtime (@Lists.model w.types)}
    (rs : Table) (p : Read.Proposer w (code (R := R) L) strict) :
    Read.Proposer w (code (R := R) L) (named rs) := fun q t => do
  let u ← p q t
  if h : u.tag.Named rs then
    return ⟨u.count, u.sites, u.tag, u.children, u.emits, u.ready, h⟩
  else none

end Silmaril.Logic.Lem.Pattern.Source
