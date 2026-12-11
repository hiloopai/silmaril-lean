module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Examples

/-! # One ground Isabelle/HOL room for Bool, Basic_classes and Maybe -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Joint
open Core
abbrev Symbol := Library.Boolean.Op ⊕ Order.Op ⊕ Options.Op

def type : Symbol → Ty 0 := Sum.elim Library.Boolean.Op.ty (Sum.elim Order.Op.ty Options.Op.ty)
def name : Symbol → Elaboration.Key := Sum.elim (Boolean.name true) (Sum.elim (Order.kernelName true) (Options.name true))
abbrev fragment := Ground.fragment type

def boolMap : Hom Library.Boolean.fragment fragment
  | _, .op o => Ground.Sym.op (A := type) (.inl o)

def orderMap : Hom Order.fragment fragment
  | _, .op .both => Ground.Sym.op (A := type) (.inl (.bin .conj))
  | _, .op o => Ground.Sym.op (A := type) (.inr (.inl o))

def optionMap : Hom Options.fragment fragment
  | _, .op .neg => Ground.Sym.op (A := type) (.inl .neg)
  | _, .op .equiv => Ground.Sym.op (A := type) (.inl (.bin .equiv))
  | _, .op o => Ground.Sym.op (A := type) (.inr (.inr o))

/-- Only the shared negation, conjunction and Boolean equality
coalesce. Option equality keeps its own specialization. -/
def uses := (Boolean.table true).instances.map (Ref.map boolMap) ++
  ((Order.table true).instances.map (Ref.map orderMap) ++ (Options.table true).instances.map (Ref.map optionMap))

def table : ImportsTable fragment :=
  ⟨fun r => name (Ground.op r.sym), ((uses.map fun r => Ground.op r.sym).eraseDups).map (Ground.ref type)⟩

theorem distinct : (table.instances.map table.key).Nodup := by decide +kernel

theorem unique : Set.InjOn table.key {r | r ∈ table.instances} :=
  fun _ hx _ hy => List.inj_on_of_nodup_map distinct hx hy

theorem covered {r} (hr : r ∈ uses) : r ∈ table.instances :=
  List.mem_map.mpr ⟨_, List.mem_eraseDups.mpr (List.mem_map_of_mem hr), Ground.ref_op r⟩

def bools : (Boolean.table true).Placement table where
  map := boolMap
  mem _ hr := covered (List.mem_append_left _ (List.mem_map_of_mem hr))
  name := by rintro ⟨_,⟨o⟩,_⟩ _; rfl

def orders : (Order.table true).Placement table where
  map := orderMap
  mem _ hr := covered (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hr)))
  name := by rintro ⟨_,⟨o⟩,_⟩ _; cases o <;> rfl

def options : (Options.table true).Placement table where
  map := optionMap
  mem _ hr := covered (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hr)))
  name := by rintro ⟨_,⟨o⟩,_⟩ _; cases o <;> rfl

variable {D : TypeModel} (l : Order.X D ≃ ToIsabelle.Basic.Order.carrier.{0}.val) (m : Options.X D ≃ Option Bool)

def model : @Model D fragment
  | _, .op (.inl o), δ => Library.Boolean.model _ (.op o) δ
  | _, .op (.inr (.inl o)), δ => Order.model l _ (.op o) δ
  | _, .op (.inr (.inr o)), δ => Options.model m _ (.op o) δ

theorem bool_ok : bools.Agrees (@Library.Boolean.model D) (model l m) := by
  apply bools.of_reduct; funext s c δ; cases c; rfl

theorem order_ok : orders.Agrees (Order.model l) (model l m) := by
  apply orders.of_reduct; funext s c δ; obtain ⟨o⟩ := c; cases o <;> rfl

theorem option_ok : options.Agrees (Options.model m) (model l m) := by
  apply options.of_reduct; funext s c δ; obtain ⟨o⟩ := c; cases o <;> rfl

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Joint
