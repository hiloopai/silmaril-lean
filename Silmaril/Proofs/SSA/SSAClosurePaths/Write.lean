module

public import Silmaril.Proofs.SSA.SSAClosurePaths.File

/-! After a visit, all fields of the extended scope have their global register values. -/

@[expose] public section

namespace SSA.Closure.Paths.Proofs

open SSA.Ord Registers

variable {M : Schema} {I : Runtime M} {Γ L Δ E F : Ctx M.sig} {Q : Iface M.sig Γ L}

def Kept (γ : I.ctx Δ) (δ : I.ctx (ext Δ E)) :=
  ∀ ⦃A⦄ (x : Var Δ A), I.model.var (Var.extL (Δ := E) x) δ = I.model.var x γ

theorem Kept.cons {A} {γ : I.ctx Δ} {a : I.val A} {δ : I.ctx (ext (A :: Δ) E)}
    (h : Kept (I := I) (Δ := A :: Δ) (E := E) (γ, a) δ) :
    Kept (I := I) (E := A :: E) γ δ := fun _ x => h (.s x)

theorem ren_push (n : Q.Node) (ρ : Ren E Δ) (a : Arg I Q n) (δ : I.ctx Δ) :
    I.model.ren (Ren.appLift (ent n) ρ) (push n a δ) = push n a (I.model.ren ρ δ) := by
  cases n with
  | none => rfl
  | some b => erw [I.model.ren_lift]; rfl

private theorem var_push (n : Q.Node) (a : Arg I Q n) (δ : I.ctx Δ) {A} (x : Var Δ A) :
    I.model.var (Var.appR (ent n) x) (push n a δ) = I.model.var x δ := by
  cases n <;> rfl

variable (s : File I Q) (n : Q.Node) (τ : Ren (Q.use n) Δ)
    (v : I.ctx (ext (ent n ++ Δ) (Q.bnd n)))

def projected : Frame I Q n := I.model.ren (extLift (Q.bnd n) (Ren.appLift (ent n) τ)) v

private theorem param_read {A} (x : Var (ent n) A) :
    (s.write n (projected n τ v)).read (Q.entName n x) =
      some (I.model.var (Var.extL (Δ := Q.bnd n) (x.appL (L := Δ))) v) := by
  let _ := Classical.decEq Q.Node
  cases n with
  | none => cases x
  | some b =>
    obtain ⟨B, j⟩ := b
    cases x with
    | s x => cases x
    | z =>
      simp only [Iface.entName, File.read, File.write, Function.update_self]
      erw [Option.map_some, projected, var_ren, extLift_extL]
      rfl

theorem scope_read (μ : Names Q Δ) (a : Arg I Q n) (δ : I.ctx Δ)
    (h : Reads (s.write n (projected n τ v)) μ δ)
    (hv : Kept (I := I) (E := Q.bnd n) (push n a δ) v) :
    Reads (s.write n (projected n τ v)) (Q.scopeName n μ) v := by
  let _ := Classical.decEq Q.Node
  intro A x
  rcases Var.ext_cases _ x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [Iface.scopeName, Var.extSplit_extL]
    cases y using Var.appCases (ent n)
    · simp only [Var.appCases_appL]
      exact param_read s n τ v _
    · simp only [Var.appCases_appR]
      rw [hv, var_push]
      exact h _
  · rw [Iface.scopeName, Var.extSplit_extR]
    simp only [File.read, File.write, Function.update_self]
    erw [Option.map_some, projected, var_ren, extLift_extR]
    rfl

end SSA.Closure.Paths.Proofs
