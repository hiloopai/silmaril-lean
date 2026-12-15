module

public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PsiNb

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiNb.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y Z Z' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Z']

variable {M}

/-! ## Runs that end, and `;` -/

section Ends

variable {E : Env 𝔸 W} {sd : Finset 𝔸} {d : Z → Tree S.R Z'}

/-- A run of `c` to an exit, and then what `d x` has, is what `c ; d` has. -/
theorem AEnds.bind (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R Z}
    {h h₁ : W} {q q₁ q' : E.Q} {B₁ N₁ : Finset 𝔸} {x : Z} (hsd : sd ⊆ D)
    (e₁ : M.AExits E D c h q B₁ N₁ x h₁ q₁) (he : M.AEnds E (D ∪ B₁ ∪ N₁) (d x) h₁ q₁ q') :
    M.AEnds E D (Tree.bind c d) h q q' :=
  AEnds.proof_bind hd hsd e₁ he

/-- A run of `c` that diverges at `q'` is a run of `c ; d` that diverges at `q'`. -/
theorem AEnds.bind_left (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c : Tree S.R Z}
    {h : W} {q q' : E.Q} (hsd : sd ⊆ D)
    (he : ∃ B N c' h', M.ARuns E D c h q B N c' h' q' ∧ M.ADiv E.still (D ∪ B ∪ N) c' h' q') :
    M.AEnds E D (Tree.bind c d) h q q' :=
  AEnds.proof_bind_left hd hsd he

end Ends

/-! ## Safety, `ret`, the frame -/

theorem psiNb_safe {D : Finset 𝔸} {c : Tree S.R Z} {h : W} (hΨ : psiNb M Z D c h) :
    ¬ M.Faults c h :=
  proof_psiNb_safe hΨ

theorem psiNb_ret (D : Finset 𝔸) (z : Z) (h : W) : psiNb M Z D (Tree.ret z) h :=
  proof_psiNb_ret D z h

theorem psiNb_frame {D : Finset 𝔸} {c : Tree S.R Z} {h g w : W} (hΨ : psiNb M Z D c h)
    (hj : Join h g w) : psiNb M Z D c w :=
  proof_psiNb_frame hΨ hj

/-- More names known: fewer environments. -/
theorem NbAt.mono {D D' : Finset 𝔸} {c : Tree S.R Z} {w : W} (hnb : M.NbAt D c w)
    (hD : D ⊆ D') : M.NbAt D' c w :=
  fun E _ D₁ q q' hD₁ => hnb E D₁ q q' ((Finset.union_subset_union_left hD).trans hD₁)

theorem psiNb_mono {D D' : Finset 𝔸} {c : Tree S.R Z} {h : W} (hΨ : psiNb M Z D c h)
    (hD : D ⊆ D') : psiNb M Z D' c h :=
  fun g w hj => ⟨(hΨ g w hj).1, (hΨ g w hj).2.mono hD⟩

/-- `Ψ_nb` gives the property of the base note in each frame: the tree does not fault, and it has
an outcome, an exit or `⊥`. -/
theorem psiNb_out {D : Finset 𝔸} {c : Tree S.R Z} {h g w : W} (hΨ : psiNb M Z D c h)
    (hj : Join h g w) : ¬ M.Faults c w ∧ (M.Diverges c w ∨ ∃ o, M.ExitsTo c w o) :=
  proof_psiNb_out hΨ hj

/-! ## Equivariance -/

theorem NbAt.smul (hE : M.Equivariant) (π : FinPerm 𝔸) {D : Finset 𝔸} {c : Tree S.R Z} {w : W}
    (hnb : M.NbAt D c w) : M.NbAt (D.map π.toEmbedding) (π • c) (π • w) :=
  NbAt.proof_smul hE π hnb

/-- `Ψ_nb` is equivariant. -/
theorem psiNb_smul (hE : M.Equivariant) (π : FinPerm 𝔸) {D : Finset 𝔸} {c : Tree S.R Z}
    {h : W} (hΨ : psiNb M Z D c h) : psiNb M Z (D.map π.toEmbedding) (π • c) (π • h) :=
  proof_psiNb_smul hE π hΨ

/-! ## An exit beside an environment is an end of the segment -/

/-- An exit of a run beside an environment, from the part `h · g`, is an end of the segment from
`h`.  The tree does not fault from `h` alone, and the actions of the machine keep the frame.
The names known at the end are among those known after the run. -/
theorem AExits.segEnd (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {g : W} {D₁ : Finset 𝔸} {c : Tree S.R Z}
    {w w₁ : W} {q q₁ : E.Q} {B N : Finset 𝔸} {z : Z} (e : M.AExits E D₁ c w q B N z w₁ q₁) :
    ∀ {D : Finset 𝔸} {h : W}, AKnown E D₁ c w q → D ⊆ D₁ → Supports (↑D : Set 𝔸) c →
      ¬ M.Faults c h → Join h g w →
      ∃ D' h₁, M.SegEnd D c h D' z h₁ ∧ Join h₁ g w₁ ∧ D' ⊆ D₁ ∪ B ∪ N :=
  @AExits.proof_segEnd 𝔸 _ _ S W _ _ _ M Z _ hI hW hP E _ g D₁ c w w₁ q q₁ B N z e

/-! ## `;` -/

/-- A fault is a run beside the environment that does nothing, whose names avoid those known,
to a node whose step is a fault. -/
theorem Faults.runs_triv (hE : M.Equivariant) {c : Tree S.R Z} {w : W} (hf : M.Faults c w)
    (D : Finset 𝔸) (q : (Env.triv 𝔸 W).Q) :
    ∃ B c' w' a κ, M.ARuns (Env.triv 𝔸 W) D c w q B ∅ c' w' q ∧ c' = Tree.node a κ ∧
      M.step a w' = none :=
  Faults.proof_runs_triv hE hf D q

/-- `;` keeps `Ψ_nb`: the second tree has it at each end of the first. -/
theorem psiNb_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {D : Finset 𝔸} {c : Tree S.R Z} {k : Z → Tree S.R Z'} {h : W}
    (hc : Supports (↑D : Set 𝔸) c) (hk : FunSupports (↑D : Set 𝔸) k) (hΨ : psiNb M Z D c h)
    (hΨk : ∀ D' z h', M.SegEnd D c h D' z h' → psiNb M Z' D' (k z) h') :
    psiNb M Z' D (Tree.bind c k) h :=
  proof_psiNb_bind hE hI hW hP hc hk hΨ hΨk

section Dagger

variable {f : X → Tree S.R (Y ⊕ X)} {I : Finset 𝔸 → X → W → Prop} {D₀ : Finset 𝔸} {g : W}

local notation "res" e:max => Tree.bind e (Sum.elim Tree.ret (Tree.dagger f))

variable (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
  (hf : FunSupports (↑D₀ : Set 𝔸) f)
  (H : ∀ D x h, D₀ ⊆ D → I D x h → Supports (↑D : Set 𝔸) (f x) ∧ psiNb M (Y ⊕ X) D (f x) h ∧
    ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → I D' x' h')

section

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {x : X} {w : W} {q : E.Q}

omit [Nominal 𝔸 X] in
theorem LoopAt.sub (hl : LoopAt I D₀ g E D₁ x w q) : D₀ ⊆ D₁ :=
  LoopAt.proof_sub hl

omit [Nominal 𝔸 X] in
/-- The same state, beside the environment standing still. -/
theorem LoopAt.still (hl : LoopAt I D₀ g E D₁ x w q) : LoopAt I D₀ g E.still D₁ x w q :=
  LoopAt.proof_still hl

include H in
theorem LoopAt.known (hl : LoopAt I D₀ g E D₁ x w q) : AKnown E D₁ (f x) w q :=
  LoopAt.proof_known H hl

include H in
/-- At a state of the loop the round does not fault and is not blocked. -/
theorem LoopAt.nb (hl : LoopAt I D₀ g E D₁ x w q) :
    ¬ M.Faults (f x) w ∧ ∀ (q' : E.Q) (B N : Finset 𝔸) (c' : Tree S.R (Y ⊕ X)) (h' : W),
      M.ARuns E D₁ (f x) w q B N c' h' q' → M.AEnds E D₁ (f x) w q q' :=
  LoopAt.proof_nb H hl

include hI hW hP H in
/-- A round that returns to the loop ends at a state of the loop. -/
theorem LoopAt.next (hl : LoopAt I D₀ g E D₁ x w q) {B N : Finset 𝔸} {x' : X} {w₁ : W}
    {q₁ : E.Q} (e : M.AExits E D₁ (f x) w q B N (Sum.inr x') w₁ q₁) :
    LoopAt I D₀ g E (D₁ ∪ B ∪ N) x' w₁ q₁ :=
  LoopAt.proof_next hI hW hP H hl e

include hI hW hP H in
/-- Rounds that do nothing lead to a state of the loop. -/
theorem LoopAt.silent {x'' : X} (hs : Tree.Silent f x x'') (hl : LoopAt I D₀ g E D₁ x w q) :
    LoopAt I D₀ g E D₁ x'' w q :=
  LoopAt.proof_silent hI hW hP H hs hl

end

include hI hW hP hf H in
/-- A loop beside an environment that stands still, from a state of the loop: it exits, or it
diverges.  If no run of rounds exits or diverges, then every round returns to the loop, and
these rounds are a divergence. -/
theorem LoopAt.ends_still {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {x : X}
    {w : W} {q : E.still.Q} (hl : LoopAt I D₀ g E.still D₁ x w q) :
    (∃ B N y w₂ q₂, M.AExits E.still D₁ (Tree.dagger f x) w q B N y w₂ q₂) ∨
      M.ADiv E.still D₁ (Tree.dagger f x) w q :=
  LoopAt.proof_ends_still hI hW hP hf H hl

include hI hW hP hf H in
/-- A run of rounds to a state `q'` of the environment: the loop exits at `q'`, or diverges
there. -/
theorem ARRuns.ends {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸}
    {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y} {w h' : W} {q q' : E.Q} {B N : Finset 𝔸}
    (r : M.ARRuns f E D₁ e w q B N t' h' q') :
    ∀ x, e = f x → LoopAt I D₀ g E D₁ x w q → M.AEnds E D₁ (Tree.dagger f x) w q q' :=
  ARRuns.proof_ends hI hW hP hf H r

include hI hW hP H in
/-- A run of rounds, alone, does not come to a fault. -/
theorem ARRuns.not_faults {D₁ : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y} {w w' : W}
    {q q' : (Env.triv 𝔸 W).Q} {B N : Finset 𝔸}
    (r : M.ARRuns f (Env.triv 𝔸 W) D₁ e w q B N t' w' q') :
    ∀ x, e = f x → LoopAt I D₀ g (Env.triv 𝔸 W) D₁ x w q →
      ∀ (a : S.Act) (κ : S.R a → Tree S.R Y), t' = Tree.node a κ → M.step a w' ≠ none :=
  ARRuns.proof_not_faults hI hW hP H r

end Dagger

/-- Loops keep `Ψ_nb`: each round has it from the invariant, and its ends that return to the
loop are in the invariant. -/
theorem psiNb_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {f : X → Tree S.R (Y ⊕ X)} {I : Finset 𝔸 → X → W → Prop}
    {D₀ : Finset 𝔸} (hf : FunSupports (↑D₀ : Set 𝔸) f)
    (H : ∀ D x h, D₀ ⊆ D → I D x h → Supports (↑D : Set 𝔸) (f x) ∧
      psiNb M (Y ⊕ X) D (f x) h ∧
      ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → I D' x' h')
    (D : Finset 𝔸) (x : X) (h : W) (hD₀ : D₀ ⊆ D) (hIx : I D x h) :
    psiNb M Y D (Tree.dagger f x) h :=
  proof_psiNb_dagger hE hI hW hP hf H D x h hD₀ hIx

/-! ## The laws -/

/-- `Ψ_nb` has the laws of a predicate on segments, in an equivariant machine that invents no
name and whose actions keep the frame, with (W1). -/
theorem segLaws_nb (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) : M.SegLaws (psiNb M) :=
  proof_segLaws_nb hE hI hW hP

end Machine

end SSA
