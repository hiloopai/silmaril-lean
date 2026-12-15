module

public import Silmaril.SSA.Krishnaswami.Run.Div.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Div.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem DivOnly.proof_of_out_eq {c : Tree S.R X} {c' : Tree S.R X} {w w' : W} (h' : M.DivOnly c' w')
    (h : M.out c w = M.out c' w') : M.DivOnly c w := by
  obtain ⟨hF, hrest⟩ := out_eq_iff'.1 h
  have hnf : ¬ M.Faults c w := fun hf => h'.1 (hF.1 hf)
  obtain ⟨hX, hD⟩ := hrest hnf
  exact ⟨hnf, hD.2 h'.2.1, fun o ho => h'.2.2 o ((hX o).1 ho)⟩

theorem DivOnly.proof_bind (hE : M.Equivariant) {c : Tree S.R X}
    {d : X → Tree S.R Y} {s sd : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) {w : W} (h : M.DivOnly c w) :
    M.DivOnly (Tree.bind c d) w := by
  refine ⟨fun hf => ?_, Diverges.bind_left hE hd h.2.1, ?_⟩
  · rcases Halts.of_bind hE hE.fault hs hf ∅ with h1 | ⟨B, x, w', hex, -, -⟩
    · exact h.1 h1
    · exact h.2.2 _ ⟨B, x, w', hex, rfl⟩
  · rintro o ⟨B, y, w'', hex, rfl⟩
    obtain ⟨B₁, x, w', -, -, -, h1, -⟩ := hex.of_bind hE hs ∅
    exact h.2.2 _ ⟨B₁, x, w', h1, rfl⟩

theorem RoOut.proof_cases {c : Tree S.R X} {w : W} (h : M.RoOut c w) :
    M.DivOnly c w ∨ ∃ x, ¬ M.Faults c w ∧ ¬ M.Diverges c w ∧ M.ExitsTo c w (Res.mk ∅ (x, w)) ∧
      ∀ o', M.ExitsTo c w o' → o' = Res.mk ∅ (x, w) := by
  obtain ⟨hnf, ⟨hd, hne⟩ | ⟨x, hex, hnd, huniq⟩⟩ := h
  · exact Or.inl ⟨hnf, hd, hne⟩
  · exact Or.inr ⟨x, hnf, hnd, hex, huniq⟩

section Ro

variable {Z : Type u} [Nominal 𝔸 Z]

theorem RoOut.proof_out_dup (hE : M.Equivariant) (hI : M.NoInvent) {c : Tree S.R X}
    {k : X → X → Tree S.R Y} {s sd sd' : Finset 𝔸} {sk : X → Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hk : ∀ x, FunSupports (↑(sk x) : Set 𝔸) (k x))
    (hd : FunSupports (↑sd : Set 𝔸) fun x => Tree.bind c (k x))
    (hd' : FunSupports (↑sd' : Set 𝔸) fun x => k x x) {w : W} (h : M.RoOut c w) :
    M.out (Tree.bind c fun x => Tree.bind c (k x)) w = M.out (Tree.bind c fun x => k x x) w := by
  rcases h.proof_cases with hdiv | ⟨x, hnf, hnd, hex, huniq⟩
  · exact (hdiv.proof_bind hE hs hd).out_eq (hdiv.proof_bind hE hs hd')
  · rw [out_bind_uniq hE hI hs hd hnf hnd hex huniq, out_bind_uniq hE hI hs hd' hnf hnd hex huniq,
      out_bind_uniq hE hI hs (hk x) hnf hnd hex huniq]

theorem RoOut.proof_out_comm (hE : M.Equivariant) (hI : M.NoInvent) {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {k : X → Y → Tree S.R Z} {s₁ s₂ sd sd' : Finset 𝔸} {sk : X → Finset 𝔸}
    {sk' : Y → Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hk : ∀ x, FunSupports (↑(sk x) : Set 𝔸) (k x))
    (hk' : ∀ y, FunSupports (↑(sk' y) : Set 𝔸) fun x => k x y)
    (hd : FunSupports (↑sd : Set 𝔸) fun x => Tree.bind c₂ (k x))
    (hd' : FunSupports (↑sd' : Set 𝔸) fun y => Tree.bind c₁ fun x => k x y) {w : W}
    (h₁ : M.RoOut c₁ w) (h₂ : M.RoOut c₂ w) :
    M.out (Tree.bind c₁ fun x => Tree.bind c₂ (k x)) w =
      M.out (Tree.bind c₂ fun y => Tree.bind c₁ fun x => k x y) w := by
  rcases h₁.proof_cases with hdiv₁ | ⟨x, hnf₁, hnd₁, hex₁, huniq₁⟩
  · refine (hdiv₁.proof_bind hE hs₁ hd).out_eq ?_
    rcases h₂.proof_cases with hdiv₂ | ⟨y, hnf₂, hnd₂, hex₂, huniq₂⟩
    · exact hdiv₂.proof_bind hE hs₂ hd'
    · exact (hdiv₁.proof_bind hE hs₁ (hk' y)).proof_of_out_eq
        (out_bind_uniq hE hI hs₂ hd' hnf₂ hnd₂ hex₂ huniq₂)
  · rw [out_bind_uniq hE hI hs₁ hd hnf₁ hnd₁ hex₁ huniq₁]
    rcases h₂.proof_cases with hdiv₂ | ⟨y, hnf₂, hnd₂, hex₂, huniq₂⟩
    · exact (hdiv₂.proof_bind hE hs₂ (hk x)).out_eq (hdiv₂.proof_bind hE hs₂ hd')
    · rw [out_bind_uniq hE hI hs₂ (hk x) hnf₂ hnd₂ hex₂ huniq₂,
        out_bind_uniq hE hI hs₂ hd' hnf₂ hnd₂ hex₂ huniq₂,
        out_bind_uniq hE hI hs₁ (hk' y) hnf₁ hnd₁ hex₁ huniq₁]

theorem proof_out_eq_of_refines {c c' : Tree S.R X} {w : W} (hnf : ¬ M.Faults c w)
    (hnb : M.Diverges c w ∨ ∃ o, M.ExitsTo c w o) (h' : M.OneOut c' w)
    (hex : ∀ o, M.ExitsTo c w o → M.ExitsTo c' w o) (hdiv : M.Diverges c w → M.Diverges c' w) :
    M.out c w = M.out c' w := by
  obtain ⟨hnf', ⟨hd', hne'⟩ | ⟨o, ho, hnd', huniq⟩⟩ := h'
  · have hne : ∀ o, ¬ M.ExitsTo c w o := fun o ho => hne' o (hex o ho)
    have hd : M.Diverges c w := hnb.elim id fun ⟨o, ho⟩ => (hne o ho).elim
    exact DivOnly.out_eq ⟨hnf, hd, hne⟩ ⟨hnf', hd', hne'⟩
  · have hnd : ¬ M.Diverges c w := fun hd => hnd' (hdiv hd)
    obtain ⟨o₁, ho₁⟩ := hnb.elim (fun hd => (hnd hd).elim) id
    obtain rfl := huniq o₁ (hex o₁ ho₁)
    exact out_eq_of_exits hnf hnf' hnd hnd' fun o₂ =>
      ⟨hex o₂, fun h₂ => by rw [huniq o₂ h₂]; exact ho₁⟩

end Ro

end Machine

end SSA
