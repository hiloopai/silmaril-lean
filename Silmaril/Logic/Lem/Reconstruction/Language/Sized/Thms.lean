module

public import Silmaril.Logic.Lem.Reconstruction.Language.Sized.History
public import Silmaril.Logic.Lem.Reconstruction.Language.Emission
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Sized

/-! # Exact size domains and lowering of the chosen claim trees -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Sized
open Core Elaboration
open Numeric (Assignment Satisfies)

variable {g : Store} {ns : Namespace} {kind : Surface.ClaimKind} {e : Surface.Expr}
  {w v : World} {src : Surface.ExprNode} {m : Shallow.Sized.Matrix ns src}

theorem Call.exact_iff (x : Call g m) (ν : Assignment m.params.sizes.length) :
    Satisfies x.constraints ν ↔ x.Possible ν := Proofs.exact_iff x ν

/-- Each observed restriction comes from a resolved occurrence with
a determining ascription, even before the matrix is checked. -/
theorem Observed.admits {rs} (h : Observed g m rs) :
    ∃ calls : List (Call g m), ∀ ν, Satisfies rs ν ↔ ∀ x ∈ calls, x.Possible ν :=
  Proofs.admits h

/-- A checked domain is exact for the observed calls or for typing
the whole lexical matrix. The latter route needs no observations. -/
theorem Schema.admits (s : Schema g ns kind e) (ok : s.Judges) :
    (∃ calls : List (Call g s.closure), ∀ ν, Satisfies s.ranges ν ↔ ∀ x ∈ calls, x.Possible ν) ∨
    (∀ ν, Typable g s.closure ν ↔ Satisfies s.ranges ν) :=
  s.justified.imp Observed.admits (fun h => s.typable_iff h ok)

variable {s : Schema g ns kind e} {ts : s.Terms} {f : Symbols g w}

abbrev Schema.Code (s : Schema g ns kind e) (ts : s.Terms) (f : Symbols g w) :=
  ∀ ν, Emission (ts ν) f

def Schema.Code.ground (a : s.Code ts f) (ν : s.Index) : Sentence w.frag :=
  ⟨_, _, (s.demand ν).ctx, (a ν).code⟩

/-- In any later model the source globals read their original slots,
and the primitives are interpreted in the reduct along the actual suffix. -/
theorem Schema.Code.models_iff (a : s.Code ts f) (i : Extension w v) (M : Interpretation v.frag)
    (I : Inputs M.types) (laws : ∀ ν, (a ν).Realized I (M.reduct i.hom).terms) :
    (∀ ν, ((a.ground ν).map i.hom).holds M) ↔ s.Holds ts I ((f.after i).read M.terms) :=
  forall_congr' fun ν => forall_congr' fun δ => forall_congr' fun ρ =>
    iff_of_eq (congrArg (· = true) ((a ν).eval_after i M.terms (laws ν) δ ρ))

variable {t : Surface.Target} {ss : Sources} {b : Shallow.Sized.History.Linked t ss}
    {key : Key} {i : Extension w b.world} {ground : s.Index → Sentence w.frag}
    {q : Shallow.Sized.History.Goal b.world}

theorem Matches.site (h : Matches b g s key i ground q) :
    q.site = .family key ns kind e w i := by cases h <;> rfl

theorem Matches.sentences (h : Matches b g s key i ground q) :
    q.sentences b = Set.range (fun ν => (ground ν).map i.hom) := Proofs.sentences h

/-- One membership test in the exact claim history locates the original
source, including the selection and enclosing module path. -/
theorem Matches.original (h : Matches b g s key i ground q) (mem : q ∈ b.files.goals) :
    ∃ path targets name, InSources b.parsed.val path (.claim kind targets name e) ∧
      key = path ++ [name.val] ∧ selected t (claimTargets kind targets) = true :=
  b.files.original_iff.mp ⟨q, mem, ns, congrArg Shallow.Sized.History.Site.job h.site⟩

variable {a : s.Code ts f}

/-- Internal HOL, HOL4 and Isabelle/HOL for the actual issued family.
A match checks syntax of every grounding, never its truth. -/
theorem Matches.induced (h : Matches b g s key i a.ground q) (M : Interpretation b.world.frag)
    (I : Inputs M.types) (laws : ∀ ν, (a ν).Realized I (M.reduct i.hom).terms) :
    (∀ p ∈ q.sentences b, Shallow.Sized.Claim.targetTruth M p) ↔ s.Holds ts I ((f.after i).read M.terms) := by
  rw [h.sentences, Set.forall_mem_range]
  exact (forall_congr' fun _ => Shallow.Sized.Claim.targetTruth_iff _ _).trans (a.models_iff i M I laws)

theorem Matches.targets (h : Matches b g s key i a.ground q) (I : Inputs b.world.types)
    (laws : ∀ ν, (a ν).Realized I ((Development.runtime b.world).reduct i.hom).terms) :
    q.Targets b ↔ s.Holds ts I ((f.after i).read b.world.runtime) :=
  h.induced (Development.runtime b.world) I laws

theorem Matches.curried (h : Matches b g s key i a.ground q) (I : Inputs b.world.types)
    (laws : ∀ ν, (a ν).Realized I ((Development.runtime b.world).reduct i.hom).terms) :
    q.curried b ↔ s.Holds ts I ((f.after i).read b.world.runtime) :=
  (q.curried_eq b).to_iff.trans ((q.targets_iff b).symm.trans (h.targets I laws))

end Silmaril.Logic.Lem.Reconstruction.Language.Sized
