module

public import Silmaril.Proofs.SSA.BasePreservation.Parallel.Cut

/-! The blocked test excludes all three effect promises at a parallel
head, even with effect transfer. See Neel Krishnaswami, `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.BasePreservation.Parallel.Proofs
open Ref Nom SSA.Std BaseStructure Escape Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy}
  {A B : sig.Ty}

open SepAlg
open scoped ProdAlg

theorem valid {j : Site.J N} (d : Proven j) : j.Valid :=
  Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ h => h.elim) d

theorem no_exit (γ : (model N).env Γ) (w : Heap N) (o) :
    ¬ (model N).M.ExitsTo ((stuck N Γ l).den γ) w o := by
  rintro ⟨D, x, w', he, _⟩
  obtain ⟨_, y, _⟩ := he.of_bind (Machine.withGhost_equivariant equivariant) (supports_inhale (A := .zero) .bot γ) ∅
  exact y.elim

private theorem no_divergence (γ : (model N).env Γ) (w : Heap N) :
    ¬ (model N).M.Diverges ((stuck N Γ l).den γ) w := by
  apply Machine.not_diverges_op_bind (Machine.withGhost_equivariant equivariant) _ w
  intro x
  exact x.elim

private theorem no_one (γ : (model N).env Γ) (w : Heap N) :
    ¬ (model N).M.OneOut ((stuck N Γ l).den γ) w := by
  rintro ⟨_, ⟨hd, _⟩ | ⟨o, he, _⟩⟩
  · exact no_divergence γ w hd
  · exact no_exit γ w o he

private theorem no_effect (γ : (model N).env Γ) {w : Heap N} {P : Assn (model N) Γ} (hw : w ∈ P.sat γ)
    {π : Pred} :
    ¬ (model N).M.Psi π (supp γ) ((stuck N Γ l).den γ) (P.sat γ) := by
  cases π <;> intro h
  case ro => exact no_one γ w (h w hw _ _ (join_emp w)).oneOut
  case det => exact no_one γ w (h w hw _ _ (join_emp w))
  case nb =>
    obtain hd | ⟨o, he⟩ := (h w hw _ _ (join_emp w)).2.1
    · exact no_divergence γ w hd
    · exact no_exit γ w o he

variable {x : RTm (model N) Γ (.arr A) .reg} {y : RTm (model N) Γ (.arr B) .reg}
  {r : RTm (model N) (B :: A :: Γ) l .reg}
  {m : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}

theorem head_grade (d : Proven (.reg m L (.par x y r) P ε)) (hp : ∃ γ w, w ∈ P.sat γ) :
    m = .part ∧ ε = Fx.none := by
  obtain ⟨γ, w, hw⟩ := hp
  have h : ValidReg m L (stuck N Γ l) P ε := valid (test_der .all d)
  have hv := h γ
  constructor
  · cases m
    · rfl
    · have hf := (hv.1.1 w hw _ _ (join_emp w)).1
      obtain ⟨hd, hb⟩ := hv.1.2 w hw _ _ (join_emp w)
      obtain ⟨B, a, u, he⟩ := Machine.exists_exit (Machine.withGhost_noInvent noInvent Heap.w1) ((stuck N Γ l).supports_den γ) hf hb hd
      exact (no_exit γ w _ ⟨B, a, u, he, rfl⟩).elim
  · have hn (π) : ¬ ε.has π := fun hπ => no_effect γ hw (hv.2 π hπ).1
    cases ε with
    | mk a b c =>
      have ha : ¬ a := hn .ro
      have hb : ¬ b := hn .det
      have hc : ¬ c := hn .nb
      simp [Fx.none, ha, hb, hc]

end SSA.BasePreservation.Parallel.Proofs
