module

public import Silmaril.Logic.Lem.Directives.Linker.Sized.Semantics

/-! # Whole-source contracts for numeric specifications and definitions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole
open Elaboration (Frame World Extension Scope Publication bindingRhs selected)
open Reconstruction.Whole (Plan Contract Installation operands)

variable {t : Surface.Target} {T : Core.TypeModel} {s : Scope}
  {w v : Frame} {d : Surface.Decl} {p : Publication}

/-- Sites owned by the numeric linker, distinct from sized nominal
constructor publications and foreign representations. -/
def site (d : Surface.Decl) (p : Publication) : Bool :=
  match d.val with
  | .spec .. => p.pendingFamily.isSome
  | .value (.plain ..) => !p.families.isEmpty
  | .directive (.termRep _ .function _ _ (.replacement _)) => p.metadata.isEmpty && !p.families.isEmpty
  | _ => false

abbrev Rule (t : Surface.Target) (T : Core.TypeModel) (w : Frame) (s : Scope)
    (d : Surface.Decl) (p : Publication) (v : Frame) : Prop :=
  Adapter.Declaration t T w s d.val p v ∨ Adapter.Constrained.Declaration t T w s d.val p v

/-- A specification can describe an empty domain. A definition must
separately produce a witness. -/
def WrittenDomain (ty : Surface.Scheme) (sig : Signature) : Prop :=
  ∀ ν, Satisfies sig.scheme.ranges ν ↔
    ∀ r ∈ (ty.quant.getD ⟨[], [], []⟩).ranges, rangeHolds (Meaning.named sig.params.sizes ν) r

abbrev Forest (w : Frame) (s : Scope) (plan : Plan d) :=
  ∀ i, Trees w s.visible ((operands d.val).get i).val (plan i)

abbrev Equation (w v : Frame) (s : Scope) (plan : Plan d) :=
  Forest w s plan → @Core.Model w.types w.frag → @Core.Model v.types v.frag → Prop

/-- The header determines both the entire operand plan and its semantic
obligation. In particular, one cannot choose a weaker law for the same
binding. Specification rules retain their exact alias and note transition. -/
inductive Clause (t : Surface.Target) (T : Core.TypeModel) (w v : Frame) (s : Scope) :
    (d : Surface.Decl) → Publication → (plan : Plan d) → Equation w v s plan → Prop where
  | spec {l x ascii ty p} : Rule t T w s ⟨l, .spec x ascii ty⟩ p v →
      Clause t T w v s ⟨l, .spec x ascii ty⟩ p Fin.elim0
        (fun _ _ _ => ∃ sig, p.pendingFamily = some (x.val, ascii, sig) ∧ WrittenDomain ty sig)
  | representation {l dst path xs e x} (a : Directives.Linker.Sized.Definition t dst T w v s path xs e x) :
      Clause t T w v s ⟨l, .directive (.termRep dst .function path xs (.replacement e))⟩ {families := [x]}
        (fun _ => a.family) (fun ys => a.Computes (ys (0 : Fin 1)))
  | binding {l ts b x rhs} (g : Binding T s x.val b rhs v w) :
      selected t ts = true → bindingRhs b = some (x, rhs) →
      s.visible.constructorAt [x.val] = none → w.lookup (s.key x.val) = none → w.familyAt (s.key x.val) = none →
      Clause t T w v s ⟨l, .value (.plain ts b)⟩ {families := [x.val]}
        (fun _ => g.family) (fun ys => g.Computes (ys (0 : Fin 1)))

def contract (t : Surface.Target) (T : Core.TypeModel) : Contract :=
  fun {w v} _ s d p plan => ∃ law, Clause t T w.frame v.frame s d p plan law

/-- Keep the same trees in a larger profile, for example one built
with `Contract.union`. The primitive assignment is restricted along
the actual extension homomorphism. -/
def Matches (t : Surface.Target) (T : Core.TypeModel) {C : Contract} : Contract.Law C :=
  fun {w v f s d p} a =>
    @Core.Model.reduct w.types _ _ f.hom (v.runtimeAt f.types_eq) = w.runtime ∧
      ∃ law, Clause t T w.frame v.frame s d p a.plan law ∧ law a.trees w.runtime v.runtime

def Ready (t : Surface.Target) (T : Core.TypeModel) {w v : World} (f : Extension w v)
    (s : Scope) (d : Surface.Decl) (p : Publication) : Prop :=
  ∃ a : Installation (contract t T) f s d p, Matches t T a

end Silmaril.Logic.Lem.Numeric.Source.Whole
