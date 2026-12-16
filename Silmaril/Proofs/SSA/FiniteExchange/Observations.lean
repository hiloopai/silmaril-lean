module

public import Silmaril.Proofs.SSA.FiniteExchange.Node

/-! Every successful exit and every fault occurs at finite depth. -/

@[expose] public section
namespace SSA.FiniteExchange

open Nom Machine SepAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {D B : Finset 𝔸} {w v : W} {c d : Tree S.R X} {x : X} {o : Res 𝔸 (X × W)}

theorem step_cut (h : M.Step c w B d v) (n : ℕ) : M.Step (cut (n + 1) c) w B (cut n d) v := by
  obtain ⟨a, f, O, y, rfl, i, j, k, ⟨D, s, m⟩, l, rfl⟩ := h
  have t := cut_support s (n + 1)
  rw [cut_node] at t ⊢
  exact ⟨a, _, O, y, rfl, i, j, k, ⟨D, t, m⟩, l, rfl⟩

theorem exit_cut (h : M.Exits c w B x v) : ∃ n, M.Exits (cut n c) w B x v := by
  induction h with
  | ret => exact ⟨1, by rw [cut_ret]; exact .ret ..⟩
  | step p _ ih =>
    obtain ⟨n, j⟩ := ih
    exact ⟨n + 1, .step (step_cut p n) j⟩

theorem fault_cut (h : M.Faults c w) : ∃ n, M.Faults (cut n c) w := by
  obtain ⟨d, v, a, f, r, t, i⟩ := h
  induction r with
  | refl =>
    rw [t]
    exact ⟨1, by rw [cut_node]; exact ⟨_, _, _, _, .refl .., rfl, i⟩⟩
  | step p _ ih =>
    obtain ⟨n, _, _, _, _, q, r, j⟩ := ih t i
    exact ⟨n + 1, _, _, _, _, .step (step_cut p n) q, r, j⟩

theorem no_exit (h : M.ExitsTo (⊥ : Tree S.R X) w o) : False := by
  obtain ⟨_, _, _, k, _⟩ := h
  exact M.not_exits_bot k

theorem exit_real (e : M.Equivariant) (s : Supports (↑D : Set 𝔸) c) (n : ℕ)
    (h : M.ExitsTo (cut n c) w o) : M.ExitsTo c w o := by
  induction n generalizing c w o D with
  | zero => exact (no_exit h).elim
  | succ n ih =>
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, f, rfl⟩
    · rwa [cut_bot] at h
    · rwa [cut_ret] at h
    have t := cut_support s (n + 1)
    rw [cut_node] at h t
    obtain ⟨B, y, v, p, i, j, r⟩ := (exit_node e t o).mp h
    obtain ⟨_, u⟩ := (i.step s).fs s
    exact (exit_node e s o).mpr ⟨B, y, v, p, i, ih u j, r⟩

theorem fault_real (e : M.Equivariant) (s : Supports (↑D : Set 𝔸) c) (n : ℕ)
    (h : M.Faults (cut n c) w) : M.Faults c w := by
  induction n generalizing c w D with
  | zero => exact (M.not_faults_bot h).elim
  | succ n ih =>
    rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, f, rfl⟩
    · rwa [cut_bot] at h
    · rwa [cut_ret] at h
    have t := cut_support s (n + 1)
    rw [cut_node] at h t
    rw [fault_node e s]
    rcases (fault_node e t).mp h with j | ⟨B, y, v, i, j⟩
    · exact .inl j
    obtain ⟨_, u⟩ := (i.step s).fs s
    exact .inr ⟨B, y, v, i, ih u j⟩

theorem div_cut (n : ℕ) (h : M.Diverges c w) : M.Diverges (cut n c) w := by
  induction n generalizing c w with
  | zero => exact M.diverges_bot
  | succ n ih =>
    rcases h.unfold with rfl | ⟨_, _, _, i, j⟩
    · rwa [cut_bot]
    exact (ih j).step (step_cut i n)

end SSA.FiniteExchange
