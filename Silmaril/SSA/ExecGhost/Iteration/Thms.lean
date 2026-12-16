module

public import Silmaril.SSA.ExecGhost.Iteration.Defs
import Silmaril.Proofs.SSA.ExecGhost.Iteration

/-! # Sequencing and unguarded iteration for Neel Krishnaswami's *ssa-v2* -/

public section

namespace SSA.ExecGhost

variable {𝔸 X : Type} {S : ActSig} {p : S.Kind → Kind}
  {R Q : Thread 𝔸 S X → Thread 𝔸 S X → Prop} {t u : Thread 𝔸 S X} {n : ℕ}

theorem stage_mono (h : Stage p R n t u) (f : ∀ c d, R c d → Q c d) :
    Stage p Q n t u :=
  Proofs.stage_mono h f

theorem projects_stage (h : Projects p t u) : Stage p (Projects p) (delay p t u) t u :=
  Proofs.projects_stage h

theorem stage_projects (h : Stage p (Projects p) n t u) : Projects p t u :=
  Proofs.stage_projects h

theorem projects_cases (h : Projects p t u) :
    Head p (Projects p) t u ∨
    ∃ (k : S.Kind) (v : S.Arg k) (f : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Thread 𝔸 S X),
      t = Tree.node ⟨.inl k, v⟩ f ∧ p k = .observe ∧
      ∀ b, Projects p (f b) u ∧ (delay p (f b) u < delay p t u ∨ u = ⊥) :=
  Proofs.projects_cases h

theorem projects_of_erases (h : Erases p t u) : Projects p t u :=
  Proofs.projects_of_erases h

variable {Y : Type} {f g : X → Thread 𝔸 S Y}

theorem projects_bind (h : Projects p t u) (hk : ∀ x, Projects p (f x) (g x)) :
    Projects p (Tree.bind t f) (Tree.bind u g) :=
  Proofs.projects_bind h hk

variable {a b : X → Thread 𝔸 S (Y ⊕ X)}

/-- The least solution of an unguarded system respects projection.
A silent back edge needs no productivity or termination premise. -/
theorem projects_dagger (h : ∀ x, Projects p (a x) (b x)) (x : X) :
    Projects p (Tree.dagger a x) (Tree.dagger b x) :=
  Proofs.projects_dagger h x

theorem delay_bot (h : Projects p t ⊥) : delay p t ⊥ = 0 :=
  Proofs.delay_bot h

variable {Z : Type} {q : Z → Prop} {c : Z → Thread 𝔸 S X}

theorem uniform_projects (h : Uniform p q c u) (i : Z) (hi : q i) : Projects p (c i) u :=
  Proofs.uniform_projects h i hi

theorem uniform_bind {d : Z → X → Thread 𝔸 S Y}
    (h : Uniform p q c u) (hk : ∀ x, Uniform p q (fun i => d i x) (g x)) :
    Uniform p q (fun i => Tree.bind (c i) (d i)) (Tree.bind u g) :=
  Proofs.uniform_bind h hk

/-- A productive target has a single finite sequence of silent back
edges. Its prefix bound is therefore uniform in the hidden environment. -/
theorem uniform_dagger {d : Z → X → Thread 𝔸 S (Y ⊕ X)}
    (h : ∀ x, Uniform p q (fun i => d i x) (b x)) (x : X) :
    Uniform p q (fun i => Tree.dagger (d i) x) (Tree.dagger b x) :=
  Proofs.uniform_dagger h x

end SSA.ExecGhost
