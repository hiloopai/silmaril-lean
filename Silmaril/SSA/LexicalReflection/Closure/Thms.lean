module

public import Silmaril.SSA.LexicalReflection.Substitution.Thms
import Silmaril.Proofs.SSA.LexicalReflection.Closure

/-! Label substitution and renaming preserve independent lexical region derivations. -/

public section

namespace SSA.LexicalReflection

open Rgn LexEquations LexicalComparison

variable {S : Sig} {Γ K L M N : Ctx S} {A B : S.Ty}

/-- Rename arbitrary exits throughout an independent paper derivation. -/
theorem region_lren {r s : Rgn S Γ L} (h : RegionEq r s) (κ : Ren L K) :
    RegionEq (r.lren κ) (s.lren κ) :=
  Proofs.region_lren h κ

/-- Pointwise proofs suffice to rewrite a family of label images. -/
theorem lsubst_congr {r : Rgn S Γ K} (hr : IsPaper r) {f g : LSubst S Γ K L}
    (h : ∀ ⦃A : S.Ty⦄ (x : Var K A), RegionEq (f x) (g x)) :
    RegionEq (r.lsubst f) (r.lsubst g) :=
  Proofs.lsubst_congr hr h

/-- CFG η on admissible endpoints. -/
theorem cfg_eta (r : Rgn S Γ (N ++ L)) (W : Blocks S Γ L N) (hr : IsPaper r)
    (hw : ∀ ⦃A : S.Ty⦄ (x : Var N A), IsPaper (W x)) :
    RegionEq (.wh N r W) (r.lsubst (cfgs W)) :=
  Proofs.cfg_eta r W hr hw

/-- Entering a block unfolds its body at the supplied pure argument. -/
theorem enter (W : Blocks S Γ L N) (hw : ∀ ⦃A : S.Ty⦄ (x : Var N A), IsPaper (W x))
    (x : Var N A) (v : Tm S .pure Γ A) :
    RegionEq (.wh N (.br x.appL v) W) (.wh N ((W x).subst₁ v) W) :=
  Proofs.enter W hw x v

/-- An unused ambient binder below a parameter cancels with parameter substitution. -/
theorem wk_var (r : Rgn S (A :: Γ) L) :
    (r.ren Ren.wk.lift).subst₁ (.var .z) = r :=
  Proofs.wk_var r

/-- Explicit nonrecursive exit binding realizes simultaneous label substitution. -/
theorem sletWh_eq {r : Rgn S Γ K} (hr : IsPaper r) (f : LSubst S Γ K L)
    (hf : ∀ ⦃A : S.Ty⦄ (x : Var K A), IsPaper (f x)) :
    RegionEq (sletWh K f r) (r.lsubst f) :=
  Proofs.sletWh_eq hr f hf

/-- Compose a paper derivation with pointwise related parameterized continuations.
This is a derived rule, including when the proof uses uniformity. -/
theorem region_lsubst {r s : Rgn S Γ K} (h : RegionEq r s) {f g : LSubst S Γ K L}
    (e : ∀ ⦃A : S.Ty⦄ (x : Var K A), RegionEq (f x) (g x)) :
    RegionEq (r.lsubst f) (s.lsubst g) :=
  Proofs.region_lsubst h e

end SSA.LexicalReflection
