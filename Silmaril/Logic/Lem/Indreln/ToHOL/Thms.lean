module

public import Silmaril.Logic.Lem.Core.Institution.Thms
public import Silmaril.Logic.Lem.Indreln.ToHOL.Defs
public import Silmaril.Logic.Lem.Indreln.Compile.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.ToHOL

/-! # Soundness in the induced sorted HOL model -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.ToHOL

open Core

variable {n m d : Nat} {F : Fragment} {σ : Signature n m} {Γ : Ctx n d} {a : Ty n}

theorem typed (t : Term (Compile.language F) Γ a) :
    HOL.HasType (Core.ToHOL.ctx _ Γ) (term t.erase) (Core.ToHOL.ty _ a) :=
  Proofs.typed t.erase (Core.ToHOL.typed t.erase_typed)

def checked (t : Term (Compile.language F) Γ a) :
    HOL.Checked (sig F n) (Core.ToHOL.ctx _ Γ) (Core.ToHOL.ty _ a) :=
  ⟨term t.erase, typed t⟩

def declaration (B : Block F σ) (i : Fin m) :=
  checked (Compile.declaration B i)

def query (B : Block F σ) (q : Atom F σ Γ) :
    HOL.HolProp (Core.ToHOL.ctx (Compile.language F) Γ) :=
  checked (Compile.query B q)

variable {T : TypeModel}

variable (M : Model F) (Q : Model ⟨Compile.Quantifier⟩) (δ : TyEnv n)
  (ν : @HOL.FreeEnv _ (Core.ToHOL.families (Compile.language F) δ))

/-- Exact evaluation after quantifier expansion, independent of the
interpretation Q of the unused quantifier primitive. -/
theorem eval_iff (t : Term (Compile.language F) Γ a) (ρ : Env δ Γ)
    (y : @HOL.DenoteTy _ (Core.ToHOL.families (Compile.language F) δ) (Core.ToHOL.ty _ a)) :
    @HOL.Eval _ _ (Core.ToHOL.families _ δ) (Core.ToHOL.primitives (model M Q) δ)
      _ (Core.ToHOL.ctx _ Γ) ν (Core.ToHOL.env _ δ ρ) (checked t).tm (Core.ToHOL.ty _ a) y ↔
      y = Core.ToHOL.encode _ δ a (t.eval (Compile.model M) δ ρ) := by
  let _ := Core.ToHOL.families (Compile.language F) δ
  let _ := Core.ToHOL.primitives (model M Q) δ
  have h := Proofs.eval M Q δ ν _ t.erase ((Core.ToHOL.eval_iff (Compile.model M) δ ν t ρ _).mpr rfl)
  exact ⟨fun hy => hy.unique h, fun e => e.symm ▸ h⟩

variable (B : Block F σ)

theorem eval_declaration_iff (i : Fin m)
    (y : @HOL.DenoteTy _ (Core.ToHOL.families (Compile.language F) δ)
      (Core.ToHOL.ty _ (predicateTypes σ i))) :
    @HOL.Eval _ _ (Core.ToHOL.families _ δ) (Core.ToHOL.primitives (model M Q) δ)
      _ _ ν (Core.ToHOL.env (Γ := Fin.elim0) _ δ (fun j => j.elim0)) (declaration B i).tm
      (Core.ToHOL.ty _ (predicateTypes σ i)) y ↔
      y = Core.ToHOL.encode _ δ (predicateTypes σ i) (characteristic (B.denotes M δ) i) := by
  rw [← Compile.value_eq M δ B i]
  exact eval_iff M Q δ ν (Compile.declaration B i) _ y

theorem eval_query_iff (q : Atom F σ Γ) (ρ : Env δ Γ) :
    @HOL.Eval _ _ (Core.ToHOL.families _ δ) (Core.ToHOL.primitives (model M Q) δ)
      _ (Core.ToHOL.ctx _ Γ) ν (Core.ToHOL.env _ δ ρ) (query B q).tm .boolTy true ↔
      (q.fact M δ ρ).holds (B.denotes M δ) :=
  (eval_iff M Q δ ν (Compile.query B q) ρ true).trans
    (eq_comm.trans (Compile.eval_query M δ B q ρ))

theorem hyps_iff (ps : List (Atom F σ Γ)) (ρ : Env δ Γ) :
    @HOL.HypsTrue _ _ (Core.ToHOL.families _ δ) (Core.ToHOL.primitives (model M Q) δ)
      _ _ ν (Core.ToHOL.env _ δ ρ) (HOL.PropCtx.terms (ps.map (query B))) ↔
      ∀ p ∈ ps, (p.fact M δ ρ).holds (B.denotes M δ) := by
  simp only [HOL.HypsTrue, HOL.PropCtx.terms, List.forall_mem_map, eval_query_iff]

/-- Internal kernel derivations of expanded calls transfer to the least
source relations. The premise list consists of expanded calls in the same context. -/
theorem sound {ps : List (Atom F σ Γ)} {q : Atom F σ Γ}
    (proof : HOL.Intrinsic.Proves _ (ps.map (query B)) (query B q))
    (ρ : Env δ Γ) (hp : ∀ p ∈ ps, (p.fact M δ ρ).holds (B.denotes M δ)) :
    (q.fact M δ ρ).holds (B.denotes M δ) := by
  let _ := Core.ToHOL.families (Compile.language F) δ
  let _ := Core.ToHOL.primitives (model M Compile.quantifierModel) δ
  exact (eval_query_iff M _ δ HOL.defaultFreeEnv B q ρ).mp
    (proof.sound _ _ ((hyps_iff M Compile.quantifierModel δ _ B ps ρ).mpr hp))

/-- Transfer a kernel certificate for expanded calls to universally closed
Core assertions using the declared globals in the generated interpretation. -/
theorem holds_of_proves {ps : List (Atom F σ Γ)} {q : Atom F σ Γ}
    (proof : HOL.Intrinsic.Proves _ (ps.map (query B)) (query B q))
    (hp : ∀ p ∈ ps, (Compile.invoke p).close.holds ⟨T, Compile.extend B M⟩) :
    (Compile.invoke q).close.holds ⟨T, Compile.extend B M⟩ := by
  intro τ ρ
  apply (Compile.eval_invoke M τ B q ρ).mpr (sound M τ B proof ρ ?_)
  exact fun p h => (Compile.eval_invoke M τ B p ρ).mp (hp p h τ ρ)

end Silmaril.Logic.Lem.Indreln.ToHOL
