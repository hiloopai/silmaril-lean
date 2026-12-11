module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Defs
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Matrices

/-! # Comparing actual named lemmas and their twelve typed exports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas
open Elaboration Core CrossTarget
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {w : World} {n m : Nat} {Γ : Ctx n m} (e : Exports w)

theorem trimmed_at (δ : TyEnv 1) (ρ : @Env _ _ w.types δ γ) :
    letI := w.types
    let f := functions e
    (trimmed e).eval w.runtime δ ρ = true ↔
      f.write (f.read (ρ 0, ρ 1)) = (ρ 0, f.rev (f.skip (fun x => x == (show Bool from ρ 0)) (f.rev (ρ 1)))) :=
  Proofs.trimmed_at e δ ρ

/-- Compare the original matrix by identity, including the context
of the unused binder in the second inverse. -/
structure Match (e : Exports (world d)) (a : Law) where
  source : Shallow.NamedObligation d.development ["Word",a.name]
  kind : source.claim.kind = .lemma
  same : form d source.claim.sentence = form d (matrix e a)

def match? (e : Exports (world d)) (a : Law) : Option (Match d e a) := do
  let some q := Agreement.Selected.lookup d _ rfl ["Word",a.name] | none
  match h : q.claim.kind with
  | .lemma =>
    let same := ToIsabelle.Tuple.compareMatrix (world d).symbolEq (form d q.claim.sentence) (form d (matrix e a))
    let some ⟨eq⟩ := same | none
    return ⟨q,h,eq⟩
  | _ => none

theorem Match.aligned {e a} (q : Match d e a) :
    Compound.Aligned rfl q.source.claim.sentence (matrix e a) := by
  obtain ⟨u,h,eq⟩ := Proofs.recover d (y := (matrix e a).body) q.same
  exact h.symm ▸ Compound.Aligned.intro eq

theorem Match.iff {e a} (q : Match d e a) : q.source.Holds ↔ (functions e).law a :=
  (q.aligned d).holds_iff.trans (Proofs.matrix_iff e a)

theorem Match.trimmed {e} (q : Match d e .trim) :
    letI := (world d).types
    let f := functions e
    ∃ u : Term (world d).frag γ .bool, q.source.claim.sentence = u.close ∧ ∀ δ ρ,
      u.eval (world d).runtime δ ρ = true ↔
        f.write (f.read (ρ 0, ρ 1)) = (ρ 0, f.rev (f.skip (fun x => x == (show Bool from ρ 0)) (f.rev (ρ 1)))) := by
  obtain ⟨u,eq,read⟩ := Proofs.recover d (y := Schemas.trimmed e) q.same
  exact ⟨u,eq,fun δ ρ => (congrArg (· = true) (read δ ρ)).to_iff.trans (trimmed_at e δ ρ)⟩

variable {l r : World}

def common? (ps : List (Compound.Pair l r)) (k : Key) : Option (PLift (Common l r k)) :=
  match h : l.lookup k with
  | none => none
  | some ⟨s,c⟩ => do
    let z ← ps.findSome? (fun p => p.image? s c)
    match e : r.lookup k with
    | none => none
    | some ⟨u,b⟩ =>
      if same : u = s then do
        let ⟨hz⟩ ← r.symbolEq s z.val (same ▸ b)
        return ⟨by
          intro t x y; cases same
          cases Option.some.inj (h.symm.trans x.property); cases Option.some.inj (e.symm.trans y.property)
          simpa [hz] using z.property⟩
      else none

def methods (ps : List (Compound.Pair l r)) : Check (PLift (∀ k ∈ signature, Common l r k)) :=
  checkAll (fun k => match common? ps k with
    | none => reject default s!"unmatched Word dependency {k}"
    | some ok => .ok ok) signature

theorem project_eq {D} (a : l.types = D) (b : r.types = D)
    (h : ∀ k ∈ signature, Common l r k) (u : Exports l) (v : Exports r) :
    project u (l.runtimeAt a) = project v (r.runtimeAt b) :=
  Proofs.project_eq a b h u v

end Silmaril.Logic.Lem.Library.Word.Schemas
