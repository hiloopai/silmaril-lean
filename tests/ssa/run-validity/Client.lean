module

import Silmaril.SSA.Refinement.RunValidity.Examples

/-! Using Neel Krishnaswami's indexed judgments with decision 67.
The program and its typing are from the standard model. -/

namespace SSA.Refinement.RunValidity

open Nom Ref Pool SepAlg
open scoped ProdAlg

/-- Read a label contract without any assumptions on the primitives. -/
example {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
    {I : ModelD16 A S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    (L : LTyRD16 T.parts Γ l) : Institution.Label (ξ := ξ) L .stoup L :=
  Institution.label_iff.mpr (Ref.SafeRel.ValidLab.stoup (R := runPart T) ret L)

variable {A : Type} [DecidableEq A] [Infinite A] {t : A}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "E" => Pool.Env.still (Val A) (emp : Outbox.N5.Resources A)
local notation "σ₀" => Cfg.one Tbl.nil t (CTm9BA.den (Std.prog19BA (𝔸 := A)) PUnit.unit) emp none

/-- An inhabited starting configuration. At every prefix, no thread
faults, the principal cannot stop and only it can return, with value 1. -/
example :
    (sys M sem E).Reach ({t}, σ₀, .unit) ({t}, σ₀, .unit) ∧
    ∀ K σ q, (sys M sem E).Reach ({t}, σ₀, .unit) (K, σ, q) →
      ¬ LocalOutcomes.LocalFault M sem K σ ∧
      (∀ r y, ¬ StopStep M sem E t r (K, σ, q) y) ∧
      (∀ i x r, σ.out.val i = some (x, r) → i = t ∧ x = Val.num 1) := by
  have he : Start E {t} Tbl.nil t emp none .unit :=
    ⟨Pool.Env.still_named (by simp [supp_emp]), by simp, Tbl.supports_nil,
      by simp [supp_emp], by simp, fun _ _ => rfl⟩
  have hf : Fits sem σ₀ emp := ⟨_, fitsAt_one (join_emp _)⟩
  have ho : StopOk sem (fun _ => ∅) (none : Option (Std.Fml A)) := by simp [StopOk]
  have h := Examples.program_runs ({t} : Finset A)
  refine ⟨.refl _, fun K σ q hr => ?_⟩
  obtain ⟨hn, hs⟩ := h.prefixes E _ _ _ _ _ (Finset.Subset.refl _) he ho hf _ hr
  refine ⟨hn, fun r y hy => hs r y y hy (.refl y), fun i x r hi => ?_⟩
  obtain ⟨ht, _, _, b, _, hb, _⟩ :=
    h.returns E _ _ _ _ _ (Finset.Subset.refl _) he ho hf _ _ _ hr i x r hi
  have hv : b.1.1 ∈ (Std.isNumD16 (.var .z) 1).sat
      ((PUnit.unit, x) : (Std.modelD16 A).env [Ty.base Std.SBase.val]) := hb.1
  rw [Std.mem_isNumD16, Std.val_var_zD16] at hv
  exact ⟨ht, hv.1⟩

open Outbox.N5

/-- A semantic invariant for an actual fork–join, despite the imprecise
value information in the two precise ownership annotations. -/
example {l : A} {D : Finset A} (hl : l ∈ D) :
    ValidRuns M sem (fun _ => {z | z.2 ∈ (zero l).sem ∧ z.2 = part l (.num 0)})
      (fun _ => ∅) D (wide l) (part l (.num 0)) :=
  (Examples.n5 hl).1.ro_inv (Outbox.N5.read_only hl) monotone_const

end SSA.Refinement.RunValidity
