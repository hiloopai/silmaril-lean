module

public import Silmaril.Logic.Lem.Pattern.Source.Whole.Thms
public import Silmaril.Logic.Lem.Pattern.Source.Standard
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union

/-! # Verify every installed pattern projection against a common initializer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source.Whole
open Core Elaboration Reconstruction.Whole Reconstruction.Expression

variable {w v : World} {s : Scope} {sp : Surface.Span} {ts : Surface.Targets}
    {b : Surface.Binding Surface.Expr} {pub : Publication} {V : Linker.Profile}
    {P : Profile} {A : Alignment P}

def original? (f : Extension w v) (k : Key) {sig : Scheme} (u : Body w.frag sig) :
    Option (PLift (Original f k u)) :=
  match h : (v.bodyAt k).map SavedBody.expansion with
  | none => none
  | some ⟨ty,t⟩ =>
    if hs : ty = sig then do
      let ⟨ht⟩ ← Read.same? v (hs ▸ t) (u.map f.hom)
      return ⟨by cases hs; cases ht; exact h⟩
    else none

def annotation? (ns : Namespace) (a : Ty 0) (fuel : Nat) (ann : Option Surface.Ty) :
    Option (PLift (∀ ty ∈ ann, TypeIn ns [] ty.val a)) :=
  match ann with
  | none => some ⟨by simp⟩
  | some ty => do
    let .ok ⟨t,h⟩ := lowerTypeIn ns [] fuel ty | none
    if eq : t = a then return ⟨by simpa [← eq] using h⟩ else none

theorem lhs_annotated {ns : Namespace} {src e}
    (ok : Linker.lhs? ns (.value (.plain ts b)) = some (src,e)) :
    Linker.lhs? ns (.value (.plain ts b)) = some (src,annotate b.annotation b.body) := by
  rw [ok]
  cases b with | mk k ann u => cases k <;> simp [Linker.lhs?] at ok <;> grind

/-- Rechecking supplies a candidate only. Authorization needs a typed
tree of the actual written operand and exact comparisons at all keys. -/
def read? (i : CheckedInstallation w s ⟨sp,.value (.plain ts b)⟩ pub)
    (lib : Linker.Imports w.frame) (ev : V.Evidence w.frame)
    (go : Recur w s.visible []) (read : Read.Reader w s.visible (A.code w s.visible []) (A.ok w s.visible []))
    (fuel : Nat) :
    Option (PLift (∃ x : Reconstruction.Whole.Installation (contract V P) i.extension s ⟨sp,.value (.plain ts b)⟩ pub,
      law V A x)) :=
  letI := w.frame.types
  letI := V.observations ev
  let view := V.resolver ev lib s.visible []
  match lhs : Linker.lhs? s.visible (.value (.plain ts b)) with
  | none => none
  | some (src,_) => do
    let rhs := annotate b.annotation b.body
    let hint := Linker.domainWith? view (Linker.constructorDomain? view s.visible []) (Linker.pendingType s) src
    let .ok ⟨⟨a,u⟩,checked⟩ := Linker.recur go [] rhs hint | none
    let ann ← annotation? s.visible a fuel b.annotation
    let .ok ar := TupleArity.check src.span (TupleArity.ofPattern src) | none
    match resolved : view.resolve [] src a with
    | .error _ => none
    | .ok ⟨p,hp⟩ => do
      let .isTrue eq := (inferInstance : Decidable (pub = Linker.publication p)) | none
      let .isTrue cov := (inferInstance : Decidable (Linker.total? p = true)) | none
      let .isTrue fresh := (inferInstance : Decidable (∀ x ∈ pub.values, (w.lookup (s.key x)).isNone)) | none
      let h : Header V w s ts b pub :=
        ⟨lib,ev,src,lhs_annotated lhs,a,ann.down,p,hp,resolved,ar.down,Linker.total_sound p cov,eq,by simpa using fresh⟩
      let l := p.scope []
      let .ok groups := Linker.Keys.checkBindings view s src rhs a l | none
      let .isTrue grouped := (inferInstance : Decidable (∀ j : Fin l.length,
        i.world.inferred.lookup (Linker.key s l j) =
          (groups j).group.map (fun k => ⟨_,Linker.binderKey l j k⟩))) | none
      let some x := read [] Fin.elim0 b.body.val u | none
      let all ← gather fun j => original? i.extension (Linker.key s (p.scope []) j) (Linker.project p u j)
      have reg : h.Registered i.world := fun j =>
        let found := (all j).down.exported
        ⟨found.choose, groups j, found.choose_spec.1, grouped j⟩
      have met : h.Matches A i.extension x.tree :=
        ⟨reg, x.meets, x.emits.symm ▸ checked, fun j => x.emits.symm ▸ (all j).down⟩
      return ⟨h.pack i.extension reg x.tree,h,x.tree,met,rfl⟩

/-- Extend a composed reader with simultaneous destructuring only.
The expression callback reads the written body in the preceding world. -/
def reader {t r} (a : Standard.Prepared t) (inc : Component a.rules r a.types)
    (hooks : Hooks (some r) a.types) (R : ReaderAt A (some r) a.types) (fuel := 256) :
    InstallReaderAt (law a.patterns A) (some r) a.types :=
  fun {w s d _} hr hd i =>
    match d, i with
    | ⟨_,.value (.plain ..)⟩, i =>
      let imports := a.patternImports inc w hr hd
      read? i imports.1 imports.2 (synthUsing w (hooks.runGroup w hr hd) s.visible [] fuel)
        (R.expression w hr hd s.visible []) fuel
    | _, _ => none

def standard {t} (a : Standard.Prepared t) (R : ReaderAt A (some a.rules) a.types) (fuel := 256) :
    InstallReaderAt (law a.patterns A) (some a.rules) a.types :=
  reader a (.refl _) a.hooks R fuel

end Silmaril.Logic.Lem.Pattern.Source.Whole
