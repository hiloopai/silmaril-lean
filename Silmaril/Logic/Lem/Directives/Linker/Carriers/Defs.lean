module

public import Silmaril.Logic.Lem.Directives.Linker.Declaration
public import Silmaril.Logic.Lem.Datatype.Adapter.Thms
public import Silmaril.Logic.Lem.Datatype.Extension.Defs

/-! # Interpreting a fresh abstract Lem type by a source type

The nominal identities remain distinct. The interpretation equates
pointed carriers in one selected model, at every type assignment.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Carriers
open Core Elaboration
open Datatype (Agrees Supported)
variable {D E : TypeModel} {n m : Nat}

def EqualAt (D : TypeModel) (a b : Ty n) : Prop :=
  ∀ δ, @Ty.denote _ D δ a = @Ty.denote _ D δ b

theorem EqualAt.subst {a b : Ty n} (h : EqualAt D a b) (σ : Fin n → Ty m) :
    EqualAt D (a.subst σ) (b.subst σ) := by
  let _ := D
  intro δ
  rw [Ty.denote_subst, Ty.denote_subst, h]

/-- One equation between a nominal head and a type over its parameters.
Keep the supporting heads to transport the proof through later allocations. -/
structure Binding (D : TypeModel) (heads : List TypeCtor) where
  head : TypeCtor
  known : head ∈ heads
  rhs : Ty head.arity
  dependencies : List TypeCtor
  within : dependencies ⊆ heads
  supported : Supported dependencies rhs
  law : ∀ ν δ, D.interpret head ν δ = @Ty.denote _ D δ rhs

variable {heads more : List TypeCtor}

def Binding.extend (b : Binding D heads) (sub : heads ⊆ more) (h : Agrees heads E D) :
    Binding E more where
  head := b.head
  known := sub b.known
  rhs := b.rhs
  dependencies := b.dependencies
  within _ hc := sub (b.within hc)
  supported := b.supported
  law ν δ := by
    have g : Agrees b.dependencies E D := fun c hc => h c (b.within hc)
    rw [h _ b.known, b.law, g.type_eq b.supported]

theorem Binding.inst (b : Binding D heads) (ν : Fin b.head.numArity → Nat) (args : Fin b.head.arity → Ty n) :
    EqualAt D (.named b.head ν args) (b.rhs.subst args) := by
  let _ := D
  intro δ
  rw [Ty.denote_subst]; exact b.law _ _

/-- Both operands must be well formed in the original scope. The rule
contains an equation on their interpretations, independent of the search
procedure and of any chosen table of substitutions. -/
inductive Site (t : Surface.Target) (D : TypeModel) (s : Scope) : Surface.DeclNode → Key → Prop where
  | mk {dst p xs rhs k ps a b} : (t == dst) → Address s.visible .ty p k →
      typeFormals xs = some ps → ps.Nodup →
      TypeIn s.visible ps (appliedSource p ps) a → TypeIn s.visible ps rhs.val b →
      EqualAt D a b → Site t D s (.directive (.typeRep dst p xs rhs)) k

def rules (t : Surface.Target) : Rules where
  target := t
  declaration w s d p v := ∃ k, Site t w.types s d.val k ∧ p = annotateKey k ∧ v = w

/-- The carrier of a fresh head is computed only from the preceding model. -/
@[instance_reducible] def assign (D : TypeModel) (c : TypeCtor) (rhs : Ty c.arity) : TypeModel :=
  D.bind c fun _ δ => @Ty.denote _ D δ rhs

theorem assign_agrees {c rhs} (fresh : c ∉ heads) : Agrees heads (assign D c rhs) D :=
  fun d h => TypeModel.bind_other D (c := c) (d := d) (fun eq => fresh (eq.symm ▸ h)) _

def Binding.fresh {c : TypeCtor} (a : Ty c.arity) (fresh : c ∉ heads) (safe : Supported heads a) :
    Binding (assign D c a) (c :: heads) where
  head := c
  known := .head _
  rhs := a
  dependencies := heads
  within _ := List.mem_cons_of_mem _
  supported := safe
  law ν δ := by
    rw [(assign_agrees (D := D) (rhs := a) fresh).type_eq safe]
    simp only [TypeModel.bind_self]

end Silmaril.Logic.Lem.Directives.Linker.Carriers
