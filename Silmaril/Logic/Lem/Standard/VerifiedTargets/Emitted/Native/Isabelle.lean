module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Standard
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Inline.Thms

/-! # Native equality and reuse of a checked Isabelle/HOL equation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core
open Lem.ToIsabelle.Basic
open Library.Basic (Op)
universe u

variable {reg w fs} {b : Elaboration.Build .isabelle reg w fs} {a : Ty 0}
  {s : Subject b a} {retain : Selection} {xs : Fields} {expand : Bool}
  {I : ImportsTable b.world.frag}

def slotAgrees (v : Elaboration.World) (K : @Model v.types v.frag) (r : Ref v.frag 0) : Prop :=
  letI := v.types
  r.eval K Fin.elim0 = r.eval v.runtime Fin.elim0

/-- Name and interpretation of the instance substituted by the HOL compiler. -/
abbrev EqualityAt (v : Elaboration.World) (I : ImportsTable v.frag) (A : Ty 0) :=
  {c : v.frag.Const Op.structural.scheme //
    Op.structural.Realized v.frame ∧ v.lookup Op.structural.key = some ⟨_, c⟩ ∧
      I.name (Inline.ref c A) = ["HOL", "eq"]}

def equalityAt? {ss} (d : Linked .isabelle ss) (I : ImportsTable d.development.world.frag) (A : Ty 0) :
    Option (EqualityAt d.development.world I A) := do
  let c ← structural? d
  if h : I.name (Inline.ref c.val A) = ["HOL", "eq"] then return ⟨c.val, c.property.1, c.property.2, h⟩
  else none

variable {P : Development.InstallPolicy} {C : Development.Contract w.frag}
  (adm : Development.runtime b.world ∈ (Development.linked b P C).contract.admitted)
  {A : Ty 0} (e : EqualityAt b.world I A)

include adm in
/-- Interpret the original decoded term with the chosen instance of
HOL.eq inlined. Other instances still need slots. -/
theorem Checked.isabelle_inline (c : Checked s retain I (.id _) xs expand)
    {N : HOLLight.Model.{u} (Inline.layout b.world.symbolEq e.val A c.term).sig}
    (R : Lem.ToHOL.Representation (Inline.binding b.world.symbolEq e.val A c.term) b.world.runtime Fin.elim0 N)
    (ρ : HOLLight.TypeValuation.{u}) (ν : HOLLight.FreeEnv N ρ) :
    letI := b.world.types
    (Inline.checked b.world.symbolEq e.val A c.term).denote N ρ ν .empty =
      R.encode ρ (Inline.covers _ _ _ _) (s.term.value b.world.runtime Fin.elim0) := by
  have env : R.pull ρ (Lem.ToHOL.fits (Inline.template b.world.symbolEq e.val A c.term)) ν .empty =
    (fun i => i.elim0) := funext fun i => i.elim0
  exact (Inline.denote e.property.1 e.property.2.1 _ _ c.term R ρ ν).trans
    (congrArg (R.encode ρ _) ((congrArg _ env).trans (c.value adm)))

include adm in
theorem Checked.isabelle_inline_claim {k} {q : Shallow.NamedClaim b k}
    (c : Checked (.claim q) retain I (.id _) xs expand)
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (Inline.layout b.world.symbolEq e.val A c.term).sign).Mod)
    (R : Lem.ToHOL.Representation (Inline.binding b.world.symbolEq e.val A c.term) b.world.runtime
      Fin.elim0 N.obj.as.object) :
    Isabelle.Pure.Valid N.obj.as (Inline.sentence b.world.symbolEq e.val A c.term) ↔ q.Holds :=
  (Inline.valid_iff e.property.1 e.property.2.1 _ _ c.term N R).trans
    ⟨fun h => (c.value adm).symm.trans (h _),
     fun h env => by rw [show env = (fun i => i.elim0) from funext fun i => i.elim0]; exact (c.value adm).trans h⟩

/-- Eliminate the target coordinates of a native RHS once its residual
slots agree. The value compared with that RHS need not agree beforehand. -/
theorem inline_equation_iff (rhs : Term b.world.frag Fin.elim0 a)
    {K : @Model b.world.types b.world.frag}
    {N : HOLLight.Model.{u} (Inline.layout b.world.symbolEq e.val A rhs).sig}
    (R : Lem.ToHOL.Representation (Inline.binding b.world.symbolEq e.val A rhs) K Fin.elim0 N)
    (slots : ∀ r ∈ (Inline.binding b.world.symbolEq e.val A rhs).refs, slotAgrees b.world K r)
    (v : @Val _ b.world.types Fin.elim0 a) :
    letI := b.world.types
    (∀ ρ ν, R.encode ρ (Inline.covers _ _ _ _) v =
      (Inline.checked b.world.symbolEq e.val A rhs).denote N ρ ν .empty) ↔
      v = rhs.value b.world.runtime Fin.elim0 := by
  have h ρ ν := (Inline.denote e.property.1 e.property.2.1 _ _ rhs (transferSlots R slots) ρ ν).trans
    (congrArg (R.encode ρ _) (congrArg _ (show _ = (fun i => i.elim0) from funext fun i => i.elim0)))
  exact ⟨fun g => (R.encode (fun _ => .bool) _).injective
    ((g _ (fun _ t => Classical.choice (t.denote _ _).property)).trans (h _ _)),
    fun eq ρ ν => (congrArg (R.encode ρ _) eq).trans (h ρ ν).symm⟩

variable {k sig} {v : Shallow.Value b k sig} {job : v.key ∈ b.files.jobs.filterMap definitionKey}
  {args : Fin sig.arity → Ty 0}
  (rhs : Checked (.specialize v job args) retain I (.id _) xs expand)
  {K : @Model b.world.types b.world.frag}
  {N : HOLLight.Model.{u} (Inline.layout b.world.symbolEq e.val A rhs.term).sig}
  (R : Lem.ToHOL.Representation (Inline.binding b.world.symbolEq e.val A rhs.term) K Fin.elim0 N)

/-- Look up the constant in the verified header and compare its value
in the native operation table with the complete inlined target RHS. -/
def Checked.inlineEquation : Prop :=
  letI := b.world.types
  let r : Ref b.world.frag 0 := ⟨sig, v.symbol, args⟩
  I.find ((xs.take 4).drop 2) r.type = some r ∧
    ∀ ρ ν, R.encode ρ (Inline.covers _ _ _ _) (r.eval K Fin.elim0) =
      (Inline.checked b.world.symbolEq e.val A rhs.term).denote N ρ ν .empty

include adm in
/-- Model checks on the earlier residual slots suffice. The slot for
the new declaration is checked by its own defining equation. -/
theorem Checked.inline_local_iff
    (same : ∀ r ∈ (Inline.binding b.world.symbolEq e.val A rhs.term).refs,
      letI := b.world.types
      r.eval K Fin.elim0 = r.eval b.world.runtime Fin.elim0) :
    letI := b.world.types
    let r : Ref b.world.frag 0 := ⟨sig, v.symbol, args⟩
    rhs.inlineEquation e R ↔ I.find ((xs.take 4).drop 2) r.type = some r ∧
      r.eval K Fin.elim0 = r.eval b.world.runtime Fin.elim0 := by
  intro r
  exact and_congr_right fun _ => (inline_equation_iff e rhs.term R same _).trans
    (iff_of_eq (congrArg (_ = ·) (rhs.value adm)))

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
