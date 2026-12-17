module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankRead

/-!
# Comparing terminating primitive prefixes before an arbitrary continuation

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

namespace Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Z : Type u} [Nominal 𝔸 Z] {M : Machine 𝔸 S W} {D : Finset 𝔸}

/-- A base tree whose every branch returns, independently of the
observer and of the machine's choice of fresh names. -/
inductive ReturnsTree {Act : Type u} {R : Act → Type u} {X : Type u} : Tree R X → Prop
  | ret (x : X) : ReturnsTree (Tree.ret x)
  | node (a : Act) (κ : R a → Tree R X) (next : ∀ r, ReturnsTree (κ r)) :
      ReturnsTree (Tree.node a κ)

namespace ReturnsTree

theorem op {Act : Type u} {R : Act → Type u} (a : Act) : ReturnsTree (Tree.op (R := R) a) :=
  .node a _ .ret

theorem bind {Act : Type u} {R : Act → Type u} {X V : Type u} {c : Tree R X}
    (h : ReturnsTree c) {k : X → Tree R V} (hk : ∀ x, ReturnsTree (k x)) :
    ReturnsTree (Tree.bind c k) := by
  induction h with
  | ret => rw [Tree.ret_bind]; exact hk _
  | node _ _ _ ih => rw [Tree.bind_node]; exact .node _ _ ih

variable {c c' : Tree S.R Z} {F : SSA.Env 𝔸 W} {v w : W} {x y : F.Q}

theorem step (h : ReturnsTree c) (s : M.Step c v D c' w) : ReturnsTree c' := by
  cases h with
  | ret => exact (M.not_step_ret s).elim
  | node _ _ next =>
    obtain ⟨_, b, _, _, _, _, _, rfl⟩ := s.node_inv
    exact next b

theorem not_div (h : ReturnsTree c) : ¬ M.ADiv F D c w x := by
  induction h generalizing D w with
  | ret => exact Machine.ADiv.not_ret
  | node a κ _ ih =>
    intro div
    rcases div.unfold with bot | ⟨_, _, _, _, _, _, s, _, _, more⟩
    · exact Tree.bot_ne_node a κ bot.symm
    obtain ⟨_, b, _, _, _, _, _, rfl⟩ := s.node_inv
    exact ih b more

theorem not_at (h : ReturnsTree c) : ¬ M.ADivAt F D c w x y := by
  have keep {z} (r : (M.asys F).Reach (D, c, w, x) z) : ReturnsTree z.2.1 := by
    induction r with
    | refl => exact h
    | tail _ edge ih =>
      rcases edge with ⟨_, _, _, _, s, _⟩ | ⟨_, _, _, _, _, _, _, _, tree, _⟩
      · exact ih.step s
      · rwa [tree]
  rintro ⟨_, _, _, path, div⟩
  exact (keep path).not_div div

end ReturnsTree

end Proofs

end SSA.Pool.UniformSwap

namespace SSA.Designated.SC

open _root_.SSA.Designated.Ref
open Nom Pool Pool.UniformSwap SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (T : ThrModel I.toInterpretation N)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a)

open Pool.UniformSwap.Proofs

namespace MarkProofs

variable {T} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- Krishnaswami's `AgreeAt` with an explicit termination witness for
one prefix. Its shared continuation may spawn, block or diverge. -/
@[expose] def ReturnsAt (s s' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
    ∃ (X : Type) (_ : Nominal A X) (a a' : I.T X) (k : X → T.Tr (I.lab l)),
      ReturnsTree a' ∧ s.den γ = Tree.bind (Tree.thrF a) k ∧ s'.den γ = Tree.bind (Tree.thrF a') k ∧
      Supports (↑D : Set A) a ∧ Supports (↑D : Set A) a' ∧ FunSupports (↑D : Set A) k ∧
      (SafeRetRev I.Mt T.sem D (Tree.thrF a) q.1 →
        SafeRetRev I.Mt T.sem D (Tree.thrF a') q.1 → I.Mt.AgreeNom D a a' q.1.1)

include he hi hw hl in
theorem ReturnsAt.marks
    (branch : ∀ (X : Type) [Nominal A X], LocalDivergence.FiniteBranching I.Mt T.sem X)
    (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {γ : I.env Γ} {D : Finset A}
    {q : LPart A W T.Fml} (h : ReturnsAt s s' P) (m : q ∈ P.sat γ) (sd : supp γ ⊆ D) (hp : supp q.1 ⊆ D)
    (l : SafeRetRev I.Mt T.sem D (s.den γ) q.1) (r : SafeRetRev I.Mt T.sem D (s'.den γ) q.1) :
    ReturnsEq I.Mt T.sem D (s.den γ) (s'.den γ) q.1 := by
  obtain ⟨X, _, a, b, k, ends, u, v, sa, sb, sk, agree⟩ := h γ q m D sd hp
  rw [u] at l ⊢
  rw [v] at r ⊢
  have left := Machine.SafeDRev.thrF_of_bind sa l
  have right := Machine.SafeDRev.thrF_of_bind sb r
  have H := Model.mt_equivariant he
  have J := Model.mt_noInvent hi hw
  have P := Model.mt_persAct hl hw
  apply same_tail hw P H J T.sem_smul sk l r
  apply mark_ends hw P H J T.sem_smul branch (Model.mt_localAct hl hw) (Model.mt_not_blocked h0) left right
  · rw [Tree.cut_thrF, Tree.cut_thrF]
    exact Machine.AgreeNom.bind H J hw sa sb (supp_state_sub hp)
      (Tree.funSupports_ret_inl _) (Tree.funSupports_ret_inl _) (agree left right) (fun _ _ _ => .refl ..)
  · intro F act U x sub named state fit y
    rw [Tree.cut_thrF]
    exact (ends.bind fun z => .ret (Sum.inl z)).not_at

end MarkProofs

end SSA.Designated.SC
