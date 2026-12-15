module

public import Silmaril.SSA.Krishnaswami.Thread.DetTotal.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.DetTotal

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/DetTotal.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]

section Trees

variable {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

/-! ## A divergence beside an environment is a divergence from the part alone -/

/-- A tree that diverges at a state of an environment diverges from its part alone, if it does not
fault from the part alone and the actions of the machine keep the frame.  Uses (W1). -/
theorem ADiv.diverges_alone (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {E : Env 𝔸 W}
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q} (hnf : ¬ M.Faults c h)
    (hd : M.ADiv E D c h q) : M.Diverges c h :=
  ADiv.proof_diverges_alone hW hP hnf hd

/-- A run beside an environment, to a configuration that diverges at a state of an environment, is a
divergence from the part alone. -/
theorem ARuns.div_alone (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {E E' : Env 𝔸 W}
    {D D' : Finset 𝔸} {c c₁ : Tree S.R X} {h h₁ : W} {q q₁ : E.Q} {q' : E'.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c₁ h₁ q₁) :
    ¬ M.Faults c h → M.ADiv E' D' c₁ h₁ q' → M.Diverges c h :=
  ARuns.proof_div_alone hW hP r

/-- **A tree that does not diverge from its part alone does not diverge beside any environment**,
at any state that it comes to. -/
theorem ADivAt.diverges_alone (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {E : Env 𝔸 W}
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.Q} (hnf : ¬ M.Faults c h)
    (hd : M.ADivAt E D c h q q') : M.Diverges c h :=
  ADivAt.proof_diverges_alone hW hP hnf hd

/-! ## `ret` goes through the moves of the environment that its part fits -/

/-- Let the part `h₁` fit the frame of every state that a run of `c` comes to.  Then the moves of
the environment in a run of `c` are a run of `ret x` with the part `h₁`. -/
theorem ARuns.ret_along {E : Env 𝔸 W} {x : X} {h₁ : W} {D : Finset 𝔸} {c c₁ : Tree S.R X}
    {h h' : W} {q q₁ : E.Q} {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c₁ h' q₁) :
    ∀ {Dx : Finset 𝔸}, Dx ⊆ D → supp h₁ ⊆ Dx →
      (∀ {B₂ N₂ : Finset 𝔸} {c₂ : Tree S.R X} {h₂ : W} {q₂ : E.Q},
        M.ARuns E D c h q B₂ N₂ c₂ h₂ q₂ → E.Fits h₁ q₂) →
      M.ARuns E Dx (Tree.ret x : Tree S.R X) h₁ q ∅ N (Tree.ret x) h₁ q₁ :=
  @ARuns.proof_ret_along 𝔸 _ _ S W _ _ _ M X _ E x h₁ D c c₁ h h' q q₁ B N r

/-- The same for an infinite run: if the part `h₁` fits the frame of every state that a run of `c`
comes to, and `c` has an infinite run, then `ret x` with the part `h₁` has one. -/
theorem AInfs.ret_along {E : Env 𝔸 W} {x : X} {h₁ : W} {D Dx : Finset 𝔸} {c : Tree S.R X}
    {h : W} {q : E.Q} (hDx : Dx ⊆ D) (hh : supp h₁ ⊆ Dx)
    (hfit : ∀ {B₂ N₂ : Finset 𝔸} {c₂ : Tree S.R X} {h₂ : W} {q₂ : E.Q},
      M.ARuns E D c h q B₂ N₂ c₂ h₂ q₂ → E.Fits h₁ q₂)
    (hi : M.AInfs E D c h q) : M.AInfs E Dx (Tree.ret x : Tree S.R X) h₁ q :=
  AInfs.proof_ret_along hDx hh hfit hi

/-! ## The exit of the left side, and the frames that its part fits -/

section Det

variable {s : Finset 𝔸} {c c' : Tree S.R X} {h : W}

/-- **The part of the one outcome fits every frame that the right side passes.**  Let `c'` have
`Ψ_det`, be not blocked, and not diverge from its part alone.  If `(x, h₁)` is an exit of `c'` beside
`E` from the state `q`, with no move of `E`, and its names `B` are not known, then `h₁` fits the frame
of every state that a run of `c'` from `q` comes to, with the names `B` known. -/
theorem fits_of_exit (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D₀ : Finset 𝔸} (hdet : psiDet M X D₀ c' h) (hnb' : M.NbAt D₀ c' h)
    (htot : ¬ M.Diverges c' h) {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
    {q : E.Q} (k : AKnown E D c' h q) (hD₀ : D₀ ⊆ D) (hf : E.Fits h q) {B : Finset 𝔸} {x : X}
    {h₁ : W} (ho : M.AExitsTo E D c' h q ∅ q (Res.mk B (x, h₁))) (hB : Disjoint B D)
    {B' N : Finset 𝔸} {c₁ : Tree S.R X} {h' : W} {q₁ : E.Q}
    (r : M.ARuns E (D ∪ B) c' h q B' N c₁ h' q₁) : E.Fits h₁ q₁ :=
  proof_fits_of_exit hE hW hP hdet hnb' htot k hD₀ hf ho hB r

variable (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hP : ∀ a, M.PersAct a) {D₀ : Finset 𝔸} (hc : Supports (↑s : Set 𝔸) c)
  (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s) (hD₀ : D₀ ⊆ s)
  (href : M.RefNom s c c' h) (hnb : psiNb M X D₀ c h) (hdet : psiDet M X D₀ c' h)
  (hnb' : psiNb M X D₀ c' h) (htot : ¬ M.Diverges c' h)

include hE hI hW hP hc hc' hh hD₀ href hnb hdet hnb' htot

/-- **The left side exits first.**  Beside an environment at a state `q` whose frame fits `h`, the
left side has an exit `(x, h₁)` with no move of the environment, with names apart from any finite
set `F`.  The part `h₁` fits the frame of every state that a run of the right side comes to, and
`(x, h₁)` is the outcome of every exit of the right side. -/
theorem exit_first (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (D : Finset 𝔸) (q : E.Q)
    (hs : s ⊆ D) (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q)
    (F : Finset 𝔸) :
    ∃ (B : Finset 𝔸) (x : X) (h₁ : W), M.AExits E D c h q B ∅ x h₁ q ∧ Disjoint B (D ∪ F) ∧
      supp h₁ ⊆ D ∪ B ∧
      (∀ {B₂ N₂ : Finset 𝔸} {c₂ : Tree S.R X} {h₂ : W} {q₂ : E.Q},
        M.ARuns E (D ∪ B) c' h q B₂ N₂ c₂ h₂ q₂ → E.Fits h₁ q₂) ∧
      ∀ {N : Finset 𝔸} {q'' : E.Q} {o : Res 𝔸 (X × W)},
        M.AExitsTo E D c' h q N q'' o → o = Res.mk B (x, h₁) :=
  proof_exit_first hE hI hW hP hc hc' hh hD₀ href hnb hdet hnb' htot E D q hs hN hq hf F

/-- **The rule `det`, for trees of the machine, with a right side that does not diverge.**  If `c`
refines `c'` along frames at `h`, `c` is not blocked, and `c'` has one outcome in each frame, is not
blocked, and does not diverge from `h` alone, then `c` and `c'` agree along frames at `h`.  The
actions of the machine keep the frame. -/
theorem RefNom.agreeNom_of_det_total : M.AgreeNom s c c' h :=
  RefNom.proof_agreeNom_of_det_total hE hI hW hP hc hc' hh hD₀ href hnb hdet hnb' htot

end Det

end Trees

namespace DetCounter

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem smul_freeRet (π : FinPerm 𝔸) : π • freeRet.{u} = freeRet :=
  proof_smul_freeRet π

theorem freeRet_step : (mach 𝔸).Step freeRet Tok.held ∅ (Tree.ret PUnit.unit) Tok.absent :=
  proof_freeRet_step

theorem step_freeRet {w w₁ : Tok.{u}} {B : Finset 𝔸} {c₁ : Tree sig.{u}.R PUnit.{u + 1}}
    (hs : (mach 𝔸).Step freeRet w B c₁ w₁) :
    w = Tok.held ∧ c₁ = Tree.ret PUnit.unit ∧ w₁ = Tok.absent :=
  proof_step_freeRet hs

/-- `free; ret ()` does not diverge from the token. -/
theorem not_diverges_freeRet : ¬ (mach 𝔸).Diverges freeRet Tok.held :=
  proof_not_diverges_freeRet

/-- `free; ret ()` has one outcome from the token: no token. -/
theorem oneOut_freeRet : (mach 𝔸).OneOut freeRet Tok.held :=
  proof_oneOut_freeRet

/-- `free; ret ()` has `Ψ_det` at the token. -/
theorem psiDet_freeRet (D : Finset 𝔸) : (mach 𝔸).psiDet PUnit D freeRet Tok.held := by
  refine psiDet_iff.2 fun g w hj => ?_
  obtain ⟨-, rfl⟩ := join_held hj
  exact oneOut_freeRet

/-- The configurations of `free; ret ()` beside an environment: the tree with the token, at a
state whose frame fits the token; or `ret ()`. -/
theorem runs_freeRet_inv {E : Env 𝔸 Tok.{u}} {D B N : Finset 𝔸}
    {c c₁ : Tree sig.{u}.R PUnit.{u + 1}} {h h₁ : Tok.{u}} {q q₁ : E.Q}
    (r : (mach 𝔸).ARuns E D c h q B N c₁ h₁ q₁) :
    (c = freeRet ∧ h = Tok.held ∧ E.Fits Tok.held q) ∨ c = Tree.ret PUnit.unit →
      (c₁ = freeRet ∧ h₁ = Tok.held ∧ E.Fits Tok.held q₁) ∨ c₁ = Tree.ret PUnit.unit :=
  proof_runs_freeRet_inv r

/-- `free; ret ()` has `Ψ_nb` at the token: at each state that it comes to, it has an exit. -/
theorem psiNb_freeRet (D : Finset 𝔸) : (mach 𝔸).psiNb PUnit D freeRet Tok.held :=
  proof_psiNb_freeRet D

/-- **The three hypotheses on the right side hold of a tree that changes the state**: `free; ret ()`
at the part that holds the token has `Ψ_det` and `Ψ_nb`, and does not diverge from the part. -/
theorem det_total_freeRet (D : Finset 𝔸) :
    (mach 𝔸).psiDet PUnit D freeRet Tok.held ∧ (mach 𝔸).psiNb PUnit D freeRet Tok.held ∧
      ¬ (mach 𝔸).Diverges freeRet Tok.held :=
  ⟨psiDet_freeRet D, psiNb_freeRet D, not_diverges_freeRet⟩

/-- The rule at this tree: a tree that is not blocked and refines `free; ret ()` along frames, at
the part that holds the token, agrees with it along frames. -/
theorem agreeNom_freeRet {s : Finset 𝔸} {c : Tree sig.{u}.R PUnit.{u + 1}}
    (hc : Supports (↑s : Set 𝔸) c) (href : (mach 𝔸).RefNom s c freeRet Tok.held)
    (hnb : (mach 𝔸).psiNb PUnit s c Tok.held) : (mach 𝔸).AgreeNom s c freeRet Tok.held :=
  RefNom.agreeNom_of_det_total mach_equivariant mach_noInvent tok_w1 mach_persAct hc
    (fun π _ => smul_freeRet π) ((supp_tok _).subset.trans (Finset.empty_subset _)) subset_rfl
    href hnb (psiDet_freeRet s) (psiNb_freeRet s) not_diverges_freeRet

end DetCounter

end Machine

end SSA
