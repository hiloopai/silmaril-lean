module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Constructors

/-! # Native equations as pairs of closed, typed kernel expressions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core

variable {F : Fragment} {D : TypeModel}

abbrev Closed (F : Fragment) (a : Ty 0) := Term F Fin.elim0 a

/-- Abstract the same arguments, in the same order, on both sides. -/
structure Branch (F : Fragment) where
  type : Ty 0
  left : Closed F type
  right : Closed F type

namespace Branch

def header (isa : Bool) (side : String) : Fields :=
  [if isa then "isabelle" else "hol", "equation", side, "-"]

def read? (I : ImportsTable F) (isa : Bool) (xs : Fields × Fields) : Option (Branch F) := do
  let (a, _) ← readType xs.1.length (xs.1.drop 4)
  let l ← read I (header isa "left") a xs.1
  let r ← read I (header isa "right") a xs.2
  return ⟨a, l, r⟩

theorem sides {I : ImportsTable F} {isa xs b} (h : read? I isa xs = some b) :
    read I (header isa "left") b.type xs.1 = some b.left ∧
      read I (header isa "right") b.type xs.2 = some b.right := by
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hl, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hr, h⟩ := Option.bind_eq_some_iff.mp h; cases Option.some.inj h; exact ⟨hl, hr⟩

def fields (I : ImportsTable F) (isa : Bool) (b : Branch F) : Fields × Fields :=
  (header isa "left" ++ typeFields b.type ++ bodyFields I b.left.erase,
   header isa "right" ++ typeFields b.type ++ bodyFields I b.right.erase)

theorem fields_eq {I : ImportsTable F} {isa xs b} (h : read? I isa xs = some b) :
    fields I isa b = xs :=
  Prod.ext (read_exact (sides h).1).2.1.symm (read_exact (sides h).2).2.1.symm

def Holds (b : Branch F) (M : @Model D F) : Prop :=
  b.left.value M Fin.elim0 = b.right.value M Fin.elim0

def refs (b : Branch F) := Lem.ToHOL.refs b.left ++ Lem.ToHOL.refs b.right
def domains (b : Branch F) := Lem.ToHOL.domains b.left ++ Lem.ToHOL.domains b.right

theorem resolved {I : ImportsTable F} {isa xs b} (h : read? I isa xs = some b) :
    ∀ r ∈ b.refs, I.find (I.name r) r.type = some r :=
  List.forall_mem_append.mpr ⟨(read_exact (sides h).1).2.2, (read_exact (sides h).2).2.2⟩

/-- Equations on the declared instances determine exactly their
interpretation, relative to the designated primitive instances. -/
structure Specifies (I : ImportsTable F) (M : @Model D F)
    (base : List (Ref F 0)) (bs : List (Branch F)) : Prop where
  covered : bs.flatMap Branch.refs ⊆ I.instances
  iff : ∀ K, ((∀ x ∈ base, AgreesAt K M x) ∧ ∀ b ∈ bs, b.Holds K) ↔
    ∀ x ∈ I.instances, AgreesAt K M x

end Branch

/-- When the scheduled and initial instances themselves lie in the
table, agreement on the table is necessary as well as sufficient. -/
theorem Equation.table_iff {ok : Ref F 0 → Prop} {eq : F.SymbolEq}
    {initial table : List (Ref F 0)} {rows : List (Equation ok)}
    (sched : Equation.check eq initial rows table)
    (base : Equation.covers eq table initial) (lhs : Equation.covers eq table (rows.map Equation.lhs)) :
    ((∀ r ∈ initial, ok r) ∧ ∀ d ∈ rows, d.holds) ↔ ∀ r ∈ table, ok r :=
  ⟨fun ⟨h, laws⟩ => Equation.discharge sched h laws, fun h =>
    let init := fun r hr => h r (Equation.covers_subset base hr)
    ⟨init, (Equation.holds_iff sched init).mpr ⟨fun _ hd => h _ (Equation.covers_subset lhs (List.mem_map_of_mem hd)), h⟩⟩⟩

namespace Ground

variable {α : Type} {A : α → Ty 0}

theorem ref_op (r : Ref (fragment A) 0) : ref A (op r.sym) = r := by
  obtain ⟨_, ⟨o⟩, args⟩ := r
  cases (show args = Fin.elim0 from funext fun i => i.elim0); rfl

/-- A ground table can be filled from actual target instances. -/
def ofRead (read : Instances D (fragment A)) : @Model D (fragment A)
  | _, .op o, δ => cast (by
      rw [show δ = Fin.elim0 from funext fun i => i.elim0]
      exact congrArg HOL.Pointed.carrier ((A o).denote_subst _ _ |>.trans (by congr 1; funext i; exact i.elim0)))
      (read (ref A o))

theorem eval_ofRead (read : Instances D (fragment A)) (r : Ref (fragment A) 0) :
    r.eval (ofRead read) Fin.elim0 = read r := by
  obtain ⟨_, ⟨o⟩, args⟩ := r
  cases (show args = Fin.elim0 from funext fun i => i.elim0)
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

end Ground
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
