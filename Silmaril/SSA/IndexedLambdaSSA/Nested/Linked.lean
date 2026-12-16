module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Institution
public import Silmaril.SSA.IndexedLambdaSSA.Nested.Traces

/-!
# A trace institution that retains local operation names

Signature arrows may identify opcodes. To observe nominal requests,
keep the sentence's local vocabulary and compose its link into the
interpreting signature. Both sides run in the reduct along that link.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested.Linked

open CategoryTheory Opposite Silmaril.Isotope
open Isotope.Institution (InstrSig)
open Isotope.Institution.Acyclic
open LambdaSSA.Semantics (Env)
open CalculusInstitution (Language Equation Sentence Semantics)
open IndexedProducts (TermPresentation)
open IndexedLambdaSSA.Institution (regionSplit)
open Typed (Model)

universe v w
variable {τ ε : Type} [TypeFormers τ] {P Q : InstrSig τ ε} {i : Native.NativeIndex τ}
  {α : Type v} {σ : Type w}

def language (τ ε : Type) [TypeFormers τ] : Language (InstrSig τ ε) where
  Judgment _ := Native.NativeIndex τ
  Term {P} i := Native.RegionSide P i

def presentation (p : Profile) : TermPresentation (language τ ε) where
  Raw {P} i := Institution.RegionSide p P i
  split {P} i := regionSplit p P i

abbrev Histories (α : Type v) (σ : Type w) (P : InstrSig τ ε) :=
  Env α → Trace.Observation P.Instr α σ → Prop

def written {p : Profile} (M : Model α σ P) (r : Region p P.Instr) : Histories α σ P :=
  fun env => Trace.written (fun f x => (M.call f x).returns)
    (fun f x => (M.call f x).faults) (fun f x => (M.call f x).diverges) env r

def native (M : Model α σ P) (r : LambdaSSA.Region P.Instr) : Histories α σ P :=
  fun env => Trace.binary (fun f x => (M.call f x).returns)
    (fun f x => (M.call f x).faults) (fun f x => (M.call f x).diverges) env r

omit [TypeFormers τ] in
theorem written_eq {p : Profile} (M : Model α σ P) (r : Region p P.Instr) :
    written M r = native M r.expand :=
  funext fun env => funext fun o => propext (Trace.lower_iff _ _ _ env r o)

def classTrace {p : Profile} (M : Model α σ P) :
    (regionSplit p P i).Classes → Histories α σ P :=
  Quotient.lift (fun a => written M a.val) fun a b h =>
    (written_eq M a.val).trans
      ((congrArg (fun x : Native.RegionSide P i => native M x.val) h).trans (written_eq M b.val).symm)

theorem classTrace_eq {p : Profile} (M : Model α σ P) (a : (regionSplit p P i).Classes) :
    classTrace M a = native M ((regionSplit p P i).equiv a).val :=
  Quotient.inductionOn a (fun a => written_eq M a.val)

variable (α σ)

def models : (InstrSig τ ε)ᵒᵖ ⥤ Cat where
  obj P := Cat.of (Model α σ P.unop)
  map g := (Typed.reductFunctor α σ g.unop).toCatHom

def binary : CalculusInstitution.Semantics (language τ ε) where
  models := models α σ
  Den {P} _ _ := Histories α σ P
  eval M _ a := native M a.val

def indexed (p : Profile) :
    CalculusInstitution.Semantics (presentation (τ := τ) (ε := ε) p).language where
  models := models α σ
  Den {P} _ _ := Histories α σ P
  eval M _ a := classTrace M a

theorem holds (p : Profile) (M : Model α σ P) (e : Equation (presentation p).language P) :
    (indexed α σ p).Holds M e ↔ (binary α σ).Holds M ((presentation p).equations P e) :=
  iff_of_eq (congrArg₂ Eq (classTrace_eq M e.lhs) (classTrace_eq M e.rhs))

def iso (p : Profile) :
    (indexed (τ := τ) (ε := ε) α σ p).institution ≅ (binary α σ).institution :=
  IndexedProducts.equationIso _ _ (presentation p).equations (Iso.refl _)
    (fun _ M e => (holds α σ p M e).symm)

theorem satisfaction (p : Profile) (M : Model α σ P) (s : Sentence (presentation p).language P) :
    ((indexed α σ p).room P).Sat M s ↔
      ((binary α σ).room P).Sat M (s.translate (fun X => (presentation p).equations X)) :=
  holds α σ p (Typed.reduct s.link M) s.equation

theorem model_reduct (p : Profile) (g : P ⟶ Q) :
    (indexed α σ p).reduct g = Typed.reductFunctor α σ g := rfl

def compare {κ : Type} (p q : Profile) :
    Signatures.reindex p (indexed (τ := Ty κ) (ε := ε) α σ p).institution ≅
      ((Signatures.equivalence p κ ε).trans (Signatures.equivalence q κ ε).symm).functor ⋙
        Signatures.reindex q (indexed α σ q).institution :=
  Signatures.compare p q (iso α σ p ≪≫ (iso α σ q).symm)

end Silmaril.SSA.IndexedLambdaSSA.Nested.Linked
