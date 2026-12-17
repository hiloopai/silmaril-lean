module

public import Silmaril.SSA.RestrictiveExits.Divergence.Defs
public import Silmaril.SSA.RestrictiveExits.ReadOnly.Thms
public import Silmaril.SSA.RestrictiveExits.Uniform.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.Divergence.Labels

/-! # The divergent inputs of threaded S8

New Silmaril proofs for Neel Krishnaswami's *ssa-v2*. See
`NOTICES/KrishnaswamiSSA`, `notes/concurrent/theorems.md` §6.1,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
-/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Divergence
open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
local notation "I" => model N
local notation "T" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)
local notation "M" => Model.Mt (model N)

variable {L : LTyR (thr N).parts Γ l} {P : CAssn (thr N) Γ} {ε : Fx}
  {γ : (model N).env Γ} {g : Owned (thr N)}

section Regions
variable {r s : Reg sig Γ l}

/-- Exact specification-domain identity at any fixed exclusion sort.
The exit family must be given by a label refinement. No typing is a premise. -/
theorem twp_iff (B : sig.Ty) (L : LTyR (thr N).parts Γ l) (r : Reg sig Γ l) (γ : (I).env Γ) (g : Owned T) :
    g ∈ Terminating.twp (specs N) B (r.emb T) γ (L.at γ) () ↔
      g ∈ wp (specs N) B (r.emb T) γ (L.at γ) () ∧ ¬ MayDiverge r γ g :=
  Arguments.twp_iff B L r γ g

/-- A partial region typing upgrades to total with exactly the same
grade iff no admitted input allows unframed divergence. -/
theorem total_reg_iff :
    D (.reg .tot L (r.emb T) P ε) ↔
      D (.reg .part L (r.emb T) P ε) ∧ ∀ γ g, g ∈ P.sat γ → ¬ MayDiverge r γ g :=
  Arguments.total_reg_iff

/-- Full λ_lab equality preserves the possibility of divergence on
the original input. A typing of just the first region suffices. -/
theorem agree_reg (e : LEqv r s) (d : D (.reg .part L (r.emb T) P ε)) (i : g ∈ P.sat γ) :
    MayDiverge r γ g ↔ MayDiverge s γ g :=
  Arguments.agree e d i

/-- The original region comparison holds exactly when it holds on
the divergent inputs. Both endpoints diverge there by `agree_reg`. -/
theorem equation_reg_iff {b : Bool} (e : LEqv r s) (d : D (.reg .part L (r.emb T) P ε)) :
    D (.eqReg b L (r.emb T) (s.emb T) P) ↔ D (.eqReg b L (r.emb T) (s.emb T) (region r P)) :=
  Arguments.equation_reg_iff e d

end Regions

variable {s t : Lbl sig Γ l k} {K : LTyR (thr N).parts Γ k}

/-- The restriction tests the original denotation on each individual entry. -/
theorem label_at (s : Lbl sig Γ l k) (K : LTyR (thr N).parts Γ k) (γ : (I).env Γ) (x : (I).lab k) :
    (label s K).at γ x = {g | g ∈ K.at γ x ∧ (M).Diverges (Tree.cut ((s.emb T).den γ x)) g.1.1} :=
  Arguments.label_at s K γ x

/-- Either partial typing can be restricted to the selected entries. -/
theorem sub_label (s : Lbl sig Γ l k) (K : LTyR (thr N).parts Γ k) : SubD K (label s K) :=
  Arguments.sub_label s K

/-- Operational characterization of total label typing with all the
original entry promises intact. -/
theorem total_lab_iff :
    D (.lab .tot L (s.emb T) K) ↔ D (.lab .part L (s.emb T) K) ∧
      ∀ γ x g, g ∈ K.at γ x → ¬ (M).Diverges (Tree.cut ((s.emb T).den γ x)) g.1.1 :=
  Arguments.total_lab_iff

/-- Preservation of may-divergence at a particular admitted label entry. -/
theorem agree_lab (e : LEqv s t) (d : D (.lab .part L (s.emb T) K)) (x : (I).lab k) (i : g ∈ K.at γ x) :
    (M).Diverges (Tree.cut ((s.emb T).den γ x)) g.1.1 ↔
      (M).Diverges (Tree.cut ((t.emb T).den γ x)) g.1.1 :=
  Arguments.agree_lab e d x i

/-- Reduce the entire label equation to the divergent inputs of its
entries. This is an equivalence for either flag and arbitrary effects. -/
theorem equation_lab_iff {b : Bool} (e : LEqv s t)
    (d : D (.lab .part L (s.emb T) K)) (f : D (.lab .part L (t.emb T) K)) :
    D (.eqLab b L (s.emb T) (t.emb T) K) ↔ D (.eqLab b L (s.emb T) (t.emb T) (label s K)) :=
  Arguments.equation_lab_iff e d f

end Silmaril.SSA.RestrictiveExits.Divergence
