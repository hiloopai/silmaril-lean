module

public import Silmaril.SSA.Refinement.Context.Cut.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Finite.Thms

/-! Reflection from bottom cuts, using Neel Krishnaswami’s `BotCut`. See `NOTICES/KrishnaswamiSSA`. -/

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
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A}
  {p : Part 𝔸 W Fml} {o : Option Fml} {q q' : E.Q}

theorem botCut_stuck (n : ℕ)
    (hit : StuckAt M sem E D (Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n a) p o) q q') :
    StuckAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q' := by
  obtain ⟨B, σ, run, live, hd⟩ := hit
  obtain ⟨ρ, path, r⟩ := botCut_reach (c := c) run (Cfg.one T t (Tree.dagger c a) p o)
    ⟨rfl, rfl, MRel.single t ⟨⟨Tree.ret (Sum.inr a), n,
      (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.cutOff c (fun _ => ⊥) n))).symm,
      (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.dagger c))).symm⟩, rfl⟩, MRel.empty, rfl⟩
  have roots : PRel (Head (fun _ _ => True) Eq) Eq ρ σ := by
    refine ⟨r.tbl.symm, r.rest.symm, ?_, ?_, r.tok.symm⟩
    · intro i
      rcases r.pool i with ⟨e, e'⟩ | ⟨⟨x, p⟩, ⟨y, p'⟩, hx, hy, cut, part⟩
      · exact .inl ⟨e', e⟩
      refine .inr ⟨_, _, hy, hx, ?_, part.symm⟩
      have nb : x ≠ ⊥ := fun eq => hd.1 ⟨i, p, by rwa [eq] at hx⟩
      cases head_botCut cut nb with
      | ret e => exact .ret e.symm
      | node _ => exact .node fun _ => trivial
    · intro i
      rcases r.out i with ⟨e, e'⟩ | ⟨x, y, hx, hy, val, part⟩
      · exact .inl ⟨e', e⟩
      · exact .inr ⟨y, x, hy, hx, val.symm, part.symm⟩
  exact ⟨B, ρ, path, roots.pool.dom_eq ▸ live, Context.same_dead roots hd⟩

end SSA.Refinement.Context.Proofs
