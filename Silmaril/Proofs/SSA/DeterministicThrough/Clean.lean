module

public import Silmaril.SSA.DeterministicThrough.Defs
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms
import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms

/-! Comparing the two §7.14 formulations of Neel Krishnaswami. -/

public section

universe u

namespace SSA.Pool.DeterministicThroughProofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}

variable {c c' : Tree (thrSigF A F S).R X}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {K L : Finset A} {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q} {σ : Cfg A S W F X}

private theorem return_smul {π : FinPerm A} (st : Start E K T t p o q)
    (fix : ∀ a ∈ K, π a = a) (z : X) (r : Part A W F) :
    π • Cfg.oneRet (S := S) T t z r o = Cfg.oneRet T t (π • z) (π • r) o := by
  have tok := supports_tokOne (Finset.mem_coe.mpr st.id)
    (fun Q hQ => supports_iff_supp.mpr (st.tok Q hQ)) π fix
  change (⟨π • T, π • FMap.empty, π • tokOne t o, π • FMap.single t (z, r),
    π • SepAlg.emp⟩ : Cfg A S W F X) = _
  rw [st.tbl π fix, FMap.smul_empty, tok, FMap.smul_single, fix t st.id, NomSepAlg.smul_emp]
  rfl

/-- Every autonomous empty endpoint under the revised predicate is a single return
with the original table, id and token. No machine law is required. -/
theorem DetThruDone.clean (h : DetThruDone M sem D c p)
    (sub : D ⊆ K) (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (run : (sys M sem E).SReach (K, Cfg.one T t c p o, q) (L, σ, q)) (empty : σ.pool.dom = ∅) :
    ∃ z r, σ = Cfg.oneRet T t z r o := by
  have frozen : (sys M sem E.noMv).SReach (K, Cfg.one T t c p o, q) (L, σ, q) := run
  obtain ⟨existsRet, replay⟩ := h E.noMv K q t T o sub st.noMv fit
  obtain ⟨B, z, r, ret⟩ := existsRet ⟨σ, q, empty, L, frozen.reach⟩
  obtain ⟨u, path, ⟨π, fix, eq⟩, _⟩ := (replay B z r ret).fin (fun x => x = (σ, q)) false
    ⟨fun _ _ e => Or.inl (by rw [(Prod.mk.inj e).1]; exact empty), fun e => nomatch e⟩
    ⟨_, frozen.reach, rfl, fun e => nomatch e⟩
  rcases Relation.ReflTransGen.cases_head (noMv_sreach path) with rfl | ⟨_, step, _⟩
  · exact ⟨π • z, π • r, (Prod.mk.inj eq).1.symm.trans (return_smul st fix z r)⟩
  · exact (not_step_oneRet step).elim

/-- The revised predicate implies the historical one even for endpoints whose
table and outbox were left unspecified. -/
theorem DetThruDone.thru (h : DetThruDone M sem D c p) : DetThru M sem D c p := by
  intro E _ K q t T o sub st fit L σ run empty
  obtain ⟨z, r, rfl⟩ := DetThruDone.clean h sub st fit run empty
  exact (h E K q t T o sub st fit).2 L z r run

end SSA.Pool.DeterministicThroughProofs
