module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms
import Silmaril.Proofs.SSA.Refinement.Context.Reserve
import Silmaril.Proofs.SSA.Refinement.Context.Heads

/-! Joint SC observations for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Context.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {E : Pool.Env 𝔸 W Fml Y}

variable {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A)} {σ τ : Cfg 𝔸 S W Fml Y}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem root_budget (h : PRel (Bnd (Tree.dagger c)) InlRel σ₀ σ) (nb : ¬ σ.AtBot) :
    ∃ k : ℕ, ∀ (d : A → Tree (thrSigF 𝔸 Fml S).R Y) τ, PRel (CutGE c d k) InlRel σ₀ τ →
      PRel (Head (fun _ _ => True) Eq) Eq τ σ := by
  have budget (i : 𝔸) : ∃ j : ℕ, ∀ a p, σ₀.pool.val i = some (a, p) →
      ∀ d y x, CutGE c d j a y → Bnd (Tree.dagger c) a x → Head (fun _ _ => True) Eq y x := by
    cases ent : σ₀.pool.val i with
    | none => exact ⟨0, fun _ _ e => nomatch e⟩
    | some e =>
      obtain ⟨a, p⟩ := e
      obtain ⟨x, hx, rfl⟩ := h.thr ent
      have nonbot : a.bind (Sum.elim Tree.ret (Tree.dagger c)) ≠ ⊥ :=
        fun eq => nb ⟨i, p, by rwa [eq] at hx⟩
      obtain ⟨j, b, notbot, nr, same, cut⟩ := Tree.dagger_norm a nonbot
      refine ⟨j, fun a' p' eq d y x hy hx => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      obtain ⟨m, hm, rfl⟩ := hy
      obtain rfl := hx
      have e := cut d (m - j)
      rw [Nat.add_sub_cancel' hm] at e
      rw [e, ← same]
      exact bind_heads _ _ notbot nr
  choose j hj using budget
  refine ⟨σ₀.pool.dom.sup j, fun d τ r => common_shadow r h ?_⟩
  rintro i a p y x ent ⟨m, lower, eq⟩ bnd
  exact hj i a p ent d y x ⟨m, (Finset.le_sup (FMap.mem_dom_of_eq_some ent)).trans lower, eq⟩ bnd

theorem cut_heads {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (run : (sys M sem E).Reach u v) (shadow : PRel (Bnd (Tree.dagger c)) InlRel σ₀ u.2.1)
    (nb : ¬ v.2.1.AtBot) :
    ∃ n : ℕ, ∀ (d : A → Tree (thrSigF 𝔸 Fml S).R Y) τ, PRel (CutGE c d n) InlRel σ₀ τ →
      ∃ τ', (sys M sem E).Reach (u.1, τ, u.2.2) (v.1, τ', v.2.2) ∧
        PRel (Head (fun _ _ => True) Eq) Eq τ' v.2.1 := by
  obtain ⟨ρ, n, h, replay⟩ := cut_reserve run _ shadow
  obtain ⟨k, enough⟩ := root_budget h nb
  refine ⟨n + k, fun d τ cut => ?_⟩
  obtain ⟨τ', path, rel⟩ := replay k d τ cut
  exact ⟨τ', path, enough d τ' rel⟩

variable {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A}
  {p : Part 𝔸 W Fml} {o : Option Fml} {q q' : E.Q}

theorem cut_stuck (obs : StuckAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    ∃ n : ℕ, ∀ (m : ℕ), n ≤ m → ∀ d, StuckAt M sem E D (Cfg.one T t (Tree.cutOff c d m a) p o) q q' := by
  obtain ⟨K, σ, run, live, hd⟩ := obs
  let pre := Cfg.one T t (Tree.ret (Sum.inr a) : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) p o
  have init : PRel (Bnd (Tree.dagger c)) InlRel pre (Cfg.one T t (Tree.dagger c a) p o) :=
    ⟨rfl, rfl, MRel.single t ⟨(Tree.ret_bind (Sum.inr a : Y ⊕ A) (Sum.elim Tree.ret (Tree.dagger c))).symm, rfl⟩,
      MRel.empty, rfl⟩
  obtain ⟨n, replay⟩ := cut_heads run init hd.1
  refine ⟨n, fun m hm d => ?_⟩
  have cut : PRel (CutGE c d n) InlRel pre (Cfg.one T t (Tree.cutOff c d m a) p o) :=
    ⟨rfl, rfl, MRel.single t ⟨⟨m, hm, (Tree.ret_bind (Sum.inr a : Y ⊕ A) (Sum.elim Tree.ret (Tree.cutOff c d m))).symm⟩,
      rfl⟩, MRel.empty, rfl⟩
  obtain ⟨τ, path, rel⟩ := replay d _ cut
  exact ⟨K, τ, path, rel.pool.dom_eq ▸ live, same_dead rel hd⟩

end SSA.Refinement.Context.Proofs
