module

public import OrderingValues
public import OrderingReadback
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Branches.Targets

/-! # One table for the three Either specializations and their consumers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Native
open Core
open Comparison (comp)

abbrev mf := optionType fn
inductive Op
  | ordinary | nested | mixed
  | l | r | ln | rn | lb | rb | lt | gt
  | absent | just | bit | maybe | cross
  | test (o : Ordering) | bb | ff | fb | bf | yes | no | identity | neg | equiv
  deriving DecidableEq

def ty : Op → Ty 0
  | .ordinary => Sums.method fn fn .bool .bool
  | .nested => Sums.method mf mf .bool .bool
  | .mixed => Sums.method fn .bool .bool fn
  | .l => .arr fn (sumType fn .bool)
  | .r => .arr .bool (sumType fn .bool)
  | .ln => .arr mf (sumType mf .bool)
  | .rn => .arr .bool (sumType mf .bool)
  | .lb => .arr .bool (sumType .bool fn)
  | .rb => .arr fn (sumType .bool fn)
  | .lt | .gt => orderingType
  | .absent => mf
  | .just => .arr fn mf
  | .bit => .arr .bool (optionType .bool)
  | .maybe => .arr (comp fn fn) (comp mf mf)
  | .cross => .arr (comp fn .bool) (comp mf (optionType .bool))
  | .test _ => .arr orderingType .bool
  | .bb => comp .bool .bool
  | .ff => comp fn fn
  | .fb => comp fn .bool
  | .bf => comp .bool fn
  | .yes | .no | .identity | .neg => fn
  | .equiv => .arr .bool fn

abbrev F := Ground.fragment ty
abbrev ref := Ground.ref ty
def slot (o : Op) : Sums.Slot F (ref o).type := ⟨ref o, rfl⟩

def ordinary : Sums.Profile F fn fn .bool .bool :=
  ⟨slot .ordinary, slot .l, slot .r, slot .l, slot .r, slot .lt, slot .gt⟩
def nested : Sums.Profile F mf mf .bool .bool :=
  ⟨slot .nested, slot .ln, slot .rn, slot .ln, slot .rn, slot .lt, slot .gt⟩
def mixed : Sums.Profile F fn .bool .bool fn :=
  ⟨slot .mixed, slot .l, slot .r, slot .lb, slot .rb, slot .lt, slot .gt⟩

def rows := ordinary.branches ++ nested.branches ++ mixed.branches
def initial : List Op :=
  [.neg, .equiv, .l, .r, .ln, .rn, .lb, .rb, .lt, .gt, .absent, .just, .bit, .maybe, .cross,
   .test .lt, .test .eq, .test .gt, .bb, .ff, .fb, .bf, .yes, .no, .identity]
def base := initial.map ref

theorem excluded : Op.ordinary ∉ initial ∧ Op.nested ∉ initial ∧ Op.mixed ∉ initial := by decide +kernel

def key (isa : Bool) (root : String) : Op → Elaboration.Key
  | .ordinary | .nested | .mixed => route isa root Sums.key
  | .l | .ln | .lb => route isa root ["Either", "Left"]
  | .r | .rn | .rb => route isa root ["Either", "Right"]
  | .lt => Order.kernelName isa (.tag .lt)
  | .gt => Order.kernelName isa (.tag .gt)
  | .absent => route isa root ["Maybe", "Nothing"]
  | .just | .bit => route isa root ["Maybe", "Just"]
  | .maybe | .cross => route isa root OptionCompare.key
  | .test o => route isa root [root, name o]
  | .bb => route isa root ["Basic_classes", "boolCompare"]
  | .ff => route isa root [root, "compareAt"]
  | .fb => route isa root [root, "fb"]
  | .bf => route isa root [root, "bf"]
  | .yes => route isa root [root, "yes"]
  | .no => route isa root [root, "no"]
  | .identity => route isa root ["Function", "id"]
  | .neg => Boolean.name isa .neg
  | .equiv => Boolean.name isa (.bin .equiv)

def imports (isa : Bool) (root : String) : ImportsTable F :=
  ⟨fun x => key isa root (Ground.op x.sym), ref .ordinary :: ref .nested :: ref .mixed :: base⟩

variable {w : Elaboration.World} {root : String} (C : Client w root)

def value : (o : Op) → Comparison.V w (ref o).type
  | .ordinary => Sums.sumAt C.L C.z fn fn .bool .bool
  | .nested => Sums.sumAt C.L C.z mf mf .bool .bool
  | .mixed => Sums.sumAt C.L C.z fn .bool .bool fn
  | .l => fun x => Sums.packAt C.L fn .bool (.inl x)
  | .r => fun x => Sums.packAt C.L fn .bool (.inr x)
  | .ln => fun x => Sums.packAt C.L mf .bool (.inl x)
  | .rn => fun x => Sums.packAt C.L mf .bool (.inr x)
  | .lb => fun x => Sums.packAt C.L .bool fn (.inl x)
  | .rb => fun x => Sums.packAt C.L .bool fn (.inr x)
  | .lt => OptionCompare.token C.L.order .lt
  | .gt => OptionCompare.token C.L.order .gt
  | .absent => OptionCompare.packAt C.M fn none
  | .just => fun x => OptionCompare.packAt C.M fn (some x)
  | .bit => fun x => OptionCompare.packAt C.M .bool (some x)
  | .maybe => OptionCompare.maybeAt C.M C.L.order C.u fn fn
  | .cross => OptionCompare.maybeAt C.M C.L.order C.u fn .bool
  | (.test o) => probe C.L.order root (C.p o)
  | .bb => C.bb
  | .ff => C.ff
  | .fb => C.fb
  | .bf => C.bf
  | .yes => yes
  | .no => no
  | .identity => id
  | .neg => Bool.not
  | .equiv => fun (a b : Bool) => a == b

def model : @Model w.types F
  | _, .op o, δ => cast (by
      let _ := w.types
      rw [show δ = Fin.elim0 from Subsingleton.elim _ _]
      exact congrArg HOL.Pointed.carrier ((ty o).denote_subst _ _ |>.trans (by congr 1; funext i; exact i.elim0)))
      (value C o)

theorem at_ref (o : Op) : @Ref.eval _ w.types _ (model C) Fin.elim0 (ref o) = value C o :=
  eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

theorem slot_value (o : Op) : (slot o).value (model C) = value C o := at_ref C o

theorem specifies (isa : Bool) (ok : w.rules.isSome) :
    Branch.Specifies (imports isa root) (model C) base rows := by
  refine ⟨Equation.covers_subset (eq := Ground.symbolEq) rfl, ?_⟩
  intro K
  change (_ ∧ _) ↔ ∀ r ∈ ref .ordinary :: ref .nested :: ref .mixed :: base, _
  simp only [rows, List.forall_mem_append, List.forall_mem_cons]
  by_cases h : ∀ r ∈ base, AgreesAt K (model C) r
  · have use {a b c d} (P : Sums.Profile F a b c d)
        (cr : P.Coordinates C.L (model C)) (eq : P.cmp.value (model C) = Sums.sumAt C.L C.z a b c d)
        (sub : Equation.covers Ground.symbolEq base P.base) :=
      P.agrees_iff C.L C.z K (model C) ok cr eq (fun x hx => h x (Equation.covers_subset sub hx))
    have a := use ordinary ⟨slot_value C .l, slot_value C .r, slot_value C .l, slot_value C .r,
      slot_value C .lt, slot_value C .gt⟩ (slot_value C .ordinary) rfl
    have b := use nested ⟨slot_value C .ln, slot_value C .rn, slot_value C .ln, slot_value C .rn,
      slot_value C .lt, slot_value C .gt⟩ (slot_value C .nested) rfl
    have c := use mixed ⟨slot_value C .l, slot_value C .r, slot_value C .lb, slot_value C .rb,
      slot_value C .lt, slot_value C .gt⟩ (slot_value C .mixed) rfl
    rw [a, b, c]
    exact ⟨fun ⟨_, ⟨u, v⟩, t⟩ => ⟨u, v, t, h⟩, fun ⟨u, v, t, _⟩ => ⟨h, ⟨u, v⟩, t⟩⟩
  · exact ⟨fun v => (h v.1).elim, fun v => (h v.2.2.2).elim⟩

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Native
