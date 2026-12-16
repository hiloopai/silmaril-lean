module

public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolAdvanceRun.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStageSound.Thread.PoolAdvanceRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolAdvanceRun.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X}

omit [Infinite 𝔸] in
/-- A pool whose renaming has no thread at an action of the model has none. -/
theorem Cfg.NoAct.of_smul {π : FinPerm 𝔸} {σ : Cfg 𝔸 S W Fml X} (h : (π • σ).NoAct) :
    σ.NoAct :=
  Cfg.NoAct.proof_of_smul h

variable [MulAction (FinPerm 𝔸) E.Q]

/-! ## The pool of the thread, beside the others -/

/-! ## What a run shows, after the step -/

section Shows

variable {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸} {k₀ : S.Kind}
  {v₀ : S.Arg k₀} {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-- **What a finite run shows, after a step of a local thread.**  The thread `s` of a pool with the
invariant (`Sound`: none of its runs comes to a fault) is at an action that does not consult the frame and always has an outcome.  If a run of the pool
comes to a state in `Φ`, and diverges there if `d`, then after some step of `s` a run comes to a state
that is in `Φ` when renamed, and diverges there if `d`.  The renaming fixes the names known.  `Φ` is
of states with no thread at an action of the model (`Cfg.NoAct`: so of states with no thread, and
of the dead states of a model in which no action is blocked), or of the states of the environment
only; if the run is to diverge, it is of the states of the environment only. -/
theorem advance_fin_sound_noAct (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅)
    {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {d : Bool}
    (hΦ : ∀ σ' q', Φ (σ', q') → σ'.NoAct ∨ ∀ σ'', Φ (σ'', q'))
    (hd : d = true → ∀ σ' σ'' q', Φ (σ', q') → Φ (σ'', q'))
    (h : (sys M sem E).Fin (fun w => Φ w.2) d (D, σ, q)) :
    ∃ u', SStep M sem E s (D, σ, q) u' ∧
      (sys M sem E).Fin (fun w => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • w.2)) d u' :=
  proof_advance_fin_sound_noAct hW hE hI hP hsem hL hK hG hs htot hΦ hd h

/-- **What a finite run shows, after a step of a local thread**, for a good pool. -/
theorem advance_fin_via_sound_noAct (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅)
    {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {d : Bool}
    (hΦ : ∀ σ' q', Φ (σ', q') → σ'.NoAct ∨ ∀ σ'', Φ (σ'', q'))
    (hd : d = true → ∀ σ' σ'' q', Φ (σ', q') → Φ (σ'', q'))
    (h : (sys M sem E).Fin (fun w => Φ w.2) d (D, σ, q)) :
    ∃ u', SStep M sem E s (D, σ, q) u' ∧
      (sys M sem E).Fin (fun w => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • w.2)) d u' :=
  advance_fin_sound_noAct hW hE hI hP hsem hL hK (GoodRev.sound (u := (D, σ, q)) hG) hs htot hΦ hd h

end Shows

end Pool

end SSA
