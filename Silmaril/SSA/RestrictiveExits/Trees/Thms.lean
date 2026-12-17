module

public import Silmaril.SSA.RestrictiveExits.Trees.Defs
public import Silmaril.SSA.Krishnaswami.Conc.EqPool.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms
import Silmaril.Proofs.SSA.RestrictiveExits.Trees.Embedding

/-! # S8 on original thread trees

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/theorems.md` §6.1,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `NOTICES/KrishnaswamiSSA`. These new proofs concern semantic
equality, including under a ghost or concurrent region context.
-/

public section
namespace Silmaril.SSA.RestrictiveExits.Trees
open _root_.SSA _root_.SSA.Ref
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type} [NomSepAlg N W]
  {I : Ref.Model N S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k m n : S.LTy} {p : S.CTy}

/-- Syntactic purity gives an immediate exit for every input. -/
theorem pure_returns {u : LTm S Γ l p} (hu : u.Pure) (γ : I.env Γ) : Returns γ (u.emb T) :=
  Arguments.pure_returns hu γ

/-- Uniformity of the original threaded trees at one environment. The
body and exit adapter may contain ghosts and threads. Only the entry
map must return immediately. The premise is equality of the two trees
in the commuting square, including every incoming entry. -/
theorem fix_unif (s : CTm T Γ l (.lab k)) (h : CTm T Γ n (.lab m))
    (t : CTm T Γ (.prod k m) (.lab m)) (u : CTm T Γ (.prod k n) (.lab n))
    (γ : I.env Γ) (hh : Returns γ h)
    (sq : (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))).den γ = (h.ssubst u).den γ) :
    (CTm.fix s t).den γ = (h.ssubst (.fix s u)).den γ :=
  Arguments.fix_unif s h t u γ hh sq

/-- Full λ_lab equality gives identical formula-bearing trees at every
environment, for both regions and labels. There are no typing premises. -/
theorem den_eq (T : ThrModel I) {u v : LTm S Γ l p} (h : LEqv u v) (γ : I.env Γ) :
    (u.emb T).den γ = (v.emb T).den γ :=
  Arguments.den_eq T h γ

/-- Every region context respects pointwise equality of trees, even when
the hole is in a child or loop body. No context typing is required. -/
theorem plug_eq {T : ThrModel I} (C : CCtx T Γ l Δ k p) {r s : CTm T Γ l .reg}
    (h : ∀ γ, r.den γ = s.den γ) (δ : I.env Δ) : (C.plug r).den δ = (C.plug s).den δ :=
  Arguments.plug_eq C h δ

variable {r s : Reg S Γ l} {t u : Lbl S Γ l k} {P : CAssn T Γ}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}

/-- Every original open pool observation agrees in both directions,
at any precondition for the plugged program. This makes no safety claim. -/
theorem plug_pool (C : CCtx T Γ l Δ k .reg) (h : LEqv r s) (Q : CAssn T Δ) :
    PoolEqAt (C.plug (r.emb T)) (C.plug (s.emb T)) Q := by
  intro δ q _ D _ _
  rw [plug_eq C (den_eq T h) δ]
  exact ⟨Pool.ShowsLeS.refl .., Pool.ShowsLeS.refl ..⟩

/-- For λ_lab equals, the semantic region equation in *any* EqSem is
equivalent to validity of the first side. -/
theorem semantic_reg_iff (E : EqSem T) (he : I.mach.Equivariant) (hw : NomSepAlg.W1 N W)
    (h : LEqv r s) : CEqReg E L (r.emb T) (s.emb T) P ↔ CValidReg L (r.emb T) P :=
  ⟨CEqReg.left, fun v => CEqReg.of_eq he hw v (fun γ _ => den_eq T h γ)⟩

/-- The corresponding equivalence for a label at prescribed entries. -/
theorem semantic_lab_iff (E : EqSem T) (he : I.mach.Equivariant) (hw : NomSepAlg.W1 N W)
    (h : LEqv t u) : CEqLab E L (t.emb T) (u.emb T) K ↔ CValidLab L (t.emb T) K :=
  ⟨CEqLab.left, fun v => CEqLab.of_eq he hw v (den_eq T h)⟩

section Heap

open _root_.SSA.Std
local notation "M" => thr N
local notation "D" => CDer (specs N) (eff N) (ax N)
variable {G : Ctx sig} {a b : sig.LTy} {U : LTyR (thr N).parts G a}

/-- Unrestricted semantic S8 on the heap with just one partial typing,
even at an input which also allows divergence. -/
theorem heap_reg (E : EqSem M) {r s : Reg sig G a} {Q : CAssn M G} {ε : Fx}
    (h : LEqv r s) (d : D (.reg .part U (r.emb M) Q ε)) :
    CEqReg E U (r.emb M) (s.emb M) Q :=
  (semantic_reg_iff E equivariant Heap.w1 h).mpr
    (CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid
      (teqEq N) sat_teqEq_inner keepsEff_teqEq d).1

/-- Semantic S8 on labels with the original promises, under the same
one-sided hypothesis. -/
theorem heap_lab (E : EqSem M) {t u : Lbl sig G a b} {V : LTyR (thr N).parts G b}
    (h : LEqv t u) (d : D (.lab .part U (t.emb M) V)) :
    CEqLab E U (t.emb M) (u.emb M) V :=
  (semantic_lab_iff E equivariant Heap.w1 h).mpr
    (CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid
      (teqEq N) sat_teqEq_inner keepsEff_teqEq d).1

end Heap
end Silmaril.SSA.RestrictiveExits.Trees
