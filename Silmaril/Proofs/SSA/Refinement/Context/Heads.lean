module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms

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

variable {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A)} {σ τ : Cfg 𝔸 S W Fml Y}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
    [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem common_shadow
    {L R : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A) → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {H : Tree (thrSigF 𝔸 Fml S).R Y → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (l : PRel L InlRel σ₀ σ) (r : PRel R InlRel σ₀ τ)
    (agrees : ∀ i a p x y, σ₀.pool.val i = some (a, p) → L a x → R a y → H x y) :
    PRel H Eq σ τ := by
  refine ⟨r.tbl.trans l.tbl.symm, r.rest.trans l.rest.symm, ?_, ?_, r.tok.trans l.tok.symm⟩
  · intro i
    rcases l.pool i with ⟨e, e'⟩ | ⟨⟨a, p⟩, x, ha, hx, left, part⟩
    · exact .inl ⟨e', r.pool.none_left e⟩
    obtain ⟨y, hy, right, part'⟩ := r.pool.left ha
    exact .inr ⟨x, y, hx, hy, agrees i a p _ _ ha left right, part'.trans part.symm⟩
  · intro i
    rcases l.out i with ⟨e, e'⟩ | ⟨a, x, ha, hx, left, part⟩
    · exact .inl ⟨e', r.out.none_left e⟩
    obtain ⟨y, hy, right, part'⟩ := r.out.left ha
    exact .inr ⟨x, y, hx, hy, Sum.inl.inj (left.symm.trans right), part'.trans part.symm⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem bind_heads (d e : A → Tree (thrSigF 𝔸 Fml S).R Y)
    {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (nb : a ≠ ⊥) (nr : ∀ z, a ≠ Tree.ret (.inr z)) :
    Head (fun _ _ => True) Eq (a.bind (Sum.elim Tree.ret d)) (a.bind (Sum.elim Tree.ret e)) := by
  rcases Tree.cases a with rfl | ⟨v, rfl⟩ | ⟨α, κ, rfl⟩
  · exact (nb rfl).elim
  · cases v with
    | inl y => rw [Tree.ret_bind, Tree.ret_bind]; exact .ret rfl
    | inr z => exact (nr z rfl).elim
  · rw [Tree.bind_node, Tree.bind_node]
    exact .node fun _ => trivial

theorem same_dead {D : Finset 𝔸} {q : E.Q}
    (h : PRel (Head (fun _ _ => True) Eq) Eq τ σ) (hd : (sys M sem E).Dead (D, σ, q)) :
    (sys M sem E).Dead (D, τ, q) := by
  apply dead_rel (h.mono (Rt' := fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ e => e)) _ hd
  intro i x y p hx hy
  obtain ⟨y', hy', hh⟩ := h.thr hx
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (hy'.symm.trans hy))
  exact hh

end SSA.Refinement.Context.Proofs
