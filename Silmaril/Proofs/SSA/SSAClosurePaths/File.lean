module

public import Silmaril.SSA.SSAClosurePaths.Registers.Defs

/-! Global reads of an older activation survive writes in its strict descendants. -/

@[expose] public section

namespace SSA.Closure.Paths.Proofs

open SSA.Ord Registers

variable {M : Schema} {I : Runtime M} {Γ L Δ E : Ctx M.sig} {Q : Iface M.sig Γ L}
    {keep : Lab Q.N → Prop} {D : Q.KLab keep → Option (Q.KLab keep)}

abbrev Names (Q : Iface M.sig Γ L) (Δ : Ctx M.sig) := ∀ ⦃A⦄, Var Δ A → Q.VarName A

def Reads (s : File I Q) (μ : Names Q Δ) (δ : I.ctx Δ) :=
  ∀ ⦃A⦄ (x : Var Δ A), s.read (μ x) = some (I.model.var x δ)

variable {s : File I Q} {μ : Names Q Δ} {δ : I.ctx Δ} {m n : Option (Q.KLab keep)}

theorem Reads.load (h : Reads s μ δ) : s.load Δ μ = some δ := by
  induction Δ with
  | nil => cases δ; rfl
  | cons a Δ ih =>
    obtain ⟨d, v⟩ := δ
    have ht : Reads s (fun _ x => μ (.s x)) d := fun _ x => h (.s x)
    have hz : s.read (μ .z) = some v := h .z
    rw [File.load, ih ht, hz]
    rfl

theorem var_ren (ρ : Ren E Δ) (d : I.ctx Δ) {A} (x : Var E A) :
    I.model.var x (I.model.ren ρ d) = I.model.var (ρ x) d := by
  rw [← I.model.ren_var ρ x]
  rfl

theorem Reads.ren (h : Reads s μ δ) (ρ : Ren E Δ) (μ' : Names Q E)
    (hs : ∀ ⦃A⦄ (x : Var E A), μ (ρ x) = μ' x) : Reads s μ' (I.model.ren ρ δ) := by
  intro A i
  rw [← hs i, var_ren]
  exact h _

def OwnedBefore (D : Q.KLab keep → Option (Q.KLab keep)) (n : Option (Q.KLab keep)) (p : Q.Node) :=
  ∃ a, a.map Subtype.val = p ∧ Flow.SAnc D a n

def Earlier (D : Q.KLab keep → Option (Q.KLab keep)) (n : Option (Q.KLab keep))
    {A} : Q.VarName A → Prop
  | .inp _ => True
  | .param x => OwnedBefore D n (some ⟨_, x⟩)
  | .bnd p _ => OwnedBefore D n p

def Older (D : Q.KLab keep → Option (Q.KLab keep)) (n : Option (Q.KLab keep)) (μ : Names Q Δ) :=
  ∀ ⦃A⦄ (x : Var Δ A), Earlier D n (μ x)

theorem Older.trans (h : Older D m μ) (e : Flow.SAnc D m n) : Older D n μ := by
  intro A x
  have hx := h x
  generalize μ x = v at *
  cases v with
  | inp => trivial
  | param _ | bnd _ _ =>
    obtain ⟨a, hp, ha⟩ := hx
    exact ⟨a, hp, ha.trans e⟩

private theorem OwnedBefore.ne (r : Flow.Rooted D) {p : Q.Node} (h : OwnedBefore D n p) :
    p ≠ n.map Subtype.val := by
  obtain ⟨a, rfl, ha⟩ := h
  exact fun he => r.sanc_ne ha (Option.map_injective Subtype.val_injective he)

theorem Reads.write (h : Reads s μ δ) (r : Flow.Rooted D) (o : Older D n μ)
    (v : Frame I Q (n.map Subtype.val)) : Reads (s.write _ v) μ δ := by
  let _ := Classical.decEq Q.Node
  intro A x
  rw [← h x]
  have hx := o x
  generalize μ x = y at *
  cases y with
  | inp => rfl
  | param _ | bnd _ _ =>
    simp only [File.read, File.write]
    erw [Function.update_of_ne (OwnedBefore.ne r hx) (some v) s.last]

private theorem ent_earlier (e : Flow.SAnc D m n) {A} (x : Var (ent (m.map Subtype.val)) A) :
    Earlier D n (Q.entName (m.map Subtype.val) x) := by
  cases m with
  | none => cases x
  | some b =>
    obtain ⟨⟨B, j⟩, hb⟩ := b
    cases x with
    | z => exact ⟨_, rfl, e⟩
    | s x => cases x

theorem Older.scope (h : Older D m μ) (e : Flow.SAnc D m n) :
    Older D n (Q.scopeName (m.map Subtype.val) μ) := by
  intro A x
  unfold Iface.scopeName
  cases Var.extSplit _ x with
  | inr => exact ⟨_, rfl, e⟩
  | inl y =>
    cases y using Var.appCases (ent (m.map Subtype.val))
    · simp only [Var.appCases_appL]; exact ent_earlier e _
    · simp only [Var.appCases_appR]; exact h.trans e _

end SSA.Closure.Paths.Proofs
