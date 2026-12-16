module

public import Silmaril.SSA.ContextsComparison.Reindex.Defs
import Silmaril.Proofs.SSA.ContextsComparison.Reindex.Inline

/-! # Inlining an owned read into every pinned program -/

public section

namespace SSA.ContextsComparison.Reindex.Proofs

open Nom Ref SepAlg SSA.Std Observed
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {G : Ctx sig} {k : sig.LTy}
  {b : Selector A G} {K L : LTyR (thr A).parts G k} {P U : CAssn (thr A) G}

local notation "M" => Model.Mt (model A)
local notation "T" => thr A

variable {γ : (model A).env G} {D : Finset A}

private theorem addr_known (hγ : supp γ ⊆ D) : b.addr γ ∈ D := by
  have h : supp (𝔸 := A) (b.addr γ) ⊆ supp γ := supp_subset (fun π h => by
    rw [← b.addr_perm, smul_eq_of_fixes_supp h])
  rw [supp_name] at h
  exact hγ (h (Finset.mem_singleton_self _))

private theorem token_known (hγ : supp γ ⊆ D) (o : Obs) :
    FunSupports (↑D : Set A) (b.token γ o) := by
  intro π h v
  have eq := b.token_perm π γ o v
  rw [smul_eq_of_fixes_supp (fun x hx => h x (hγ hx))] at eq
  rw [Obs.smul_eq, eq]

private theorem adapt_support (s : Finset A) (r : RegionFill A G k) (hr : Pool.Fill.Supports s r) :
    Pool.Fill.Supports s (adapt b r) := by
  intro i π h ⟨γ, o⟩
  change π • readCall (b.addr γ) γ (b.token γ o) r =
    readCall (b.addr (π • γ)) (π • γ) (b.token (π • γ) o) r
  erw [readCall, readCall, Tree.smul_bind, Tree.smul_thrF, Model.smul_act, b.addr_perm]
  congr 1
  funext x
  have e := hr .unit π h (γ, b.token γ o (π⁻¹ • x))
  have eq := b.token_perm π γ o (π⁻¹ • x)
  rw [smul_inv_smul] at eq
  exact e.trans (congrArg (fun t => invoke (π • γ) t r) eq.symm)

variable (hb : Accepts b K P L U)
include hb

private theorem call (i : (regHoles (model A) G k).Kind)
    (z : (regHoles (model A) G k).Arg i) (E : Finset A) (p : Part A (Heap A) (thr A).Fml)
    (hz : supp z ⊆ E) (hp : supp p ⊆ E) (hm : p ∈ (regTy L U).pre i z) :
    Pool.Holed M (T).sem (regTy K P) (fun r => adapt b r i z)
      ((regTy L U).post i z) (fun _ => ∅) E p :=
  read_holed (addr_known (supp_env_subset hz)) (supp_env_subset hz)
    (token_known (supp_env_subset hz) _) ⟨hp, hb _ _ _ hm⟩

variable {X : Type} [Nominal A X] {Φ : RegionFill A G k → (thr A).Tr X}
  {Q : Finset A → Set (X × Part A (Heap A) (thr A).Fml)}
  {Sp : Finset A → Set (Part A (Heap A) (thr A).Fml)} {p : Part A (Heap A) (thr A).Fml}

theorem holed (h : Pool.Holed M (T).sem (regTy L U) Φ Q Sp D p) :
    Pool.Holed M (T).sem (regTy K P) (fun r => Φ (adapt b r)) Q Sp D p :=
  inline adapt_support (call hb) h

theorem has {s : Finset A} {r : RegionFill A G k}
    (hr : Pool.Fill.Has M (T).sem (regTy K P) s r) :
    Pool.Fill.Has M (T).sem (regTy L U) s (adapt b r) :=
  ⟨adapt_support _ _ hr.1, fun i z E v hs hz hv hm => (call hb i z E v hz hv hm).safe hr hs⟩

variable {r t : ContextHoles.Filling (thr A) G k}

theorem valid (hr : Pool.Fill.Has M (T).sem (regTy K P) ∅ r.toFill) :
    Pool.Fill.Has M (T).sem (regTy L U) ∅ r.toFill := by
  refine ⟨hr.1, fun i z E p hs hz hp hm => ?_⟩
  obtain ⟨v, _, he, post⟩ := hb _ _ _ hm
  have known : supp (𝔸 := A) (z.1, b.token z.1 z.2 v) ⊆ E := by
    rw [supp_prod, Obs.supp_eq, Finset.union_empty]
    exact supp_env_subset hz
  exact (hr.2 i (z.1, b.token z.1 z.2 v) E p hs known hp he).conseq (fun _ => post) (fun _ => subset_rfl)

theorem equiv (hr : Pool.Fill.Has M (T).sem (regTy K P) ∅ r.toFill)
    (h : Pool.Holed M (T).sem (regTy L U) Φ Q Sp D p) :
    Pool.EquivS M (T).sem Sp D (Φ (adapt b r.toFill)) (Φ r.toFill) p := by
  have he : Pool.Fill.Equiv M (T).sem (regTy L U) ∅ (adapt b r.toFill) r.toFill := by
    intro i z E v hs hz hv hm
    obtain ⟨x, hx, pre, _⟩ := hb _ _ _ hm
    exact read_equiv (addr_known (supp_env_subset hz)) (supp_env_subset hz)
      (token_known (supp_env_subset hz) _) hv hx pre hr hs
  exact Pool.Holed.equiv Heap.w1 (Model.mt_persAct localAct Heap.w1) mt_equivariant mt_noInvent
    (T).sem_smul (has hb hr) (valid hb hr) he h (Finset.empty_subset _)

variable {u g w : Heap A}

theorem out (hr : Pool.Fill.Has M (T).sem (regTy K P) ∅ r.toFill)
    (h : Pool.Holed M (T).sem (regTy L U) Φ Q (fun _ => ∅) D (u, emp))
    (hu : supp u ⊆ D) (hg : supp g ⊆ D) (hj : Join u g w) :
    (M).withSched.out (run (St.init (Tree.forget (Φ (adapt b r.toFill))))) w =
      (M).withSched.out (run (St.init (Tree.forget (Φ r.toFill)))) w :=
  (Pool.Equiv.out_closed mt_equivariant mt_noInvent Heap.w1 (equiv hb hr h) hu hg hj).1

theorem ctxEq (eq : Pool.Fill.CtxEq M (T).sem (regTy K P) ∅ r.toFill t.toFill) :
    Pool.Fill.CtxEq M (T).sem (regTy L U) ∅ r.toFill t.toFill := by
  refine ⟨valid hb eq.1, valid hb eq.2.1, ?_⟩
  intro Y _ Ψ Q D u g w h hs hu hg hj
  have e := eq.2.2 Y (fun r => Ψ (adapt b r)) Q D u g w (holed hb h) hs hu hg hj
  exact (out hb eq.1 h hu hg hj).symm.trans (e.trans (out hb eq.2.1 h hu hg hj))

theorem represents {H : Ctx sig} {l : sig.LTy} {δ : (model A).env H} {o : Obs}
    {C : CCtx T G k H l .reg} {J : LTyR (thr A).parts H l}
    {Ψ : RegionFill A G k → (thr A).Tr ((model A).lab l)}
    (rep : Represents L U C J δ o D u Ψ) (hu : supp u ⊆ D) :
    Represents K P C J δ o D u (fun r => Ψ (adapt b r)) := by
  refine ⟨holed hb rep.1, fun r hr g w hg hj => ?_⟩
  exact (out hb hr rep.1 hu hg hj).trans (rep.2 r (valid hb hr) g w hg hj)

end SSA.ContextsComparison.Reindex.Proofs
