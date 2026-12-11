module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms

/-! # Project the actual ordered obligations with their original source trees -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration Core Expression
variable {P : Profile} {A : Alignment P} {v : World}

def matrix (q : Obligation v) : Saved q.origin :=
  Saved.claim q.scope q.source (eraseMatrix q.body)

theorem matrix_type (q : Obligation v) : (matrix q).site.type = .bool := by
  obtain ⟨_, _, _, _, _, b, _⟩ := q; cases b <;> rfl

structure GoalTree (A : Alignment P) (v : World) where
  claim : Obligation v
  tree : (matrix claim).Tree P
  agrees : (matrix claim).Matches A tree

def GoalTree.map {w} (f : Extension w v) (x : GoalTree A w) : GoalTree A v :=
  ⟨x.claim.map f, x.tree, x.agrees⟩

/-- Change only the import map. A binder, form or global instance
chosen in the lexical world is never resolved a second time. -/
def codeGoals {w js v} (c : Code w js v) :
    (x : Trees P (eraseCode c)) → Trees.Match A (eraseCode c) x → List (GoalTree A v) :=
  match c with
  | .done _ => fun _ _ => []
  | .install _ _ tail => fun x h => codeGoals tail (fun i => x i.succ) (fun i => h i.succ)
  | .defn _ _ _ _ tail => fun x h => codeGoals tail (fun i => x i.succ) (fun i => h i.succ)
  | .claim (k := k) (ns := ns) (kind := kind) (e := e) b tail => fun x h =>
    ⟨⟨k, kind, e, ns, w, b, tail.extension⟩, (x 0).down, h 0⟩ ::
      codeGoals tail (fun i => x i.succ) (fun i => h i.succ)

def fileGoals {t reg w fs out v} (c : Files t reg w fs out v) :
    (x : ChainTree P t (eraseFiles c)) → ChainTree.Matches A (eraseFiles c) x → List (GoalTree A v) :=
  match c with
  | .nil .. => fun _ _ => []
  | .cons a tail => fun x h =>
    (codeGoals a.code x.1.trees h.1).map (GoalTree.map tail.extension) ++ fileGoals tail x.2 h.2

def goals {t reg w fs} (b : Build t reg w fs) (x : BatchTree P t fs (eraseBuild b)) (h : x.Matches A) :=
  fileGoals b.files x.files h

namespace GoalTree
variable (x : GoalTree A v)
abbrev saved := matrix x.claim

abbrev Meaning (D : TypeModel) :=
  letI := D
  ∀ δ : TyEnv x.saved.params.length, Handler (P.forms x.claim.origin x.saved.ns x.saved.params) (Site.Value δ)

def Realized (N : Interpretation x.claim.origin.frag) (μ : x.Meaning N.types) : Prop :=
  letI := N.types
  N.terms.reduct x.claim.origin.data = Data.model ∧ N.terms.reduct x.claim.origin.lists = Lists.model ∧
    ∀ δ, Realizes N.terms δ (A.code _ _ _) (A.ok _ _ _) (μ δ)

/-- For each type assignment, justify the forms and child terms used by
this tree. The reader's licensing checks remain in `agrees`. -/
def LocallyRealized (N : Interpretation x.claim.origin.frag) (μ : x.Meaning N.types) : Prop :=
  letI := N.types
  N.terms.reduct x.claim.origin.data = Data.model ∧ N.terms.reduct x.claim.origin.lists = Lists.model ∧
    ∀ δ, ∃ ok, x.tree.Meets (A.code _ _ _) ok ∧ Realizes N.terms δ (A.code _ _ _) ok (μ δ)

/-- Evaluate the *source tree*, with universal closure over every
pointed type assignment and every displayed local. -/
def Holds (N : Interpretation x.claim.origin.frag) (μ : x.Meaning N.types) : Prop :=
  letI := N.types
  ∀ δ ρ, cast (congrArg (Val δ) (matrix_type x.claim)) (x.tree.denote N.terms δ (μ δ) ρ) = true

end GoalTree
end Silmaril.Logic.Lem.Reconstruction.Whole
