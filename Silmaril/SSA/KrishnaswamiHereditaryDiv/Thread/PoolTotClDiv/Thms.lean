module

public import Silmaril.SSA.KrishnaswamiHereditaryDiv.Thread.PoolTotClDiv.Defs
public import Silmaril.SSA.KrishnaswamiHereditaryEnd.Thread.PoolTotClEnd.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiHereditaryDiv.Thread.PoolTotClDiv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolTotClDiv.lean
   Revision 0a48f25ba051d6a242a71b95bc0ab562d7694c2e. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

/-- One unfolding accounts for removal, continuation or fork. It tracks surviving
run tokens and gives the child its formula, stop post and level. -/
theorem Step.safeDTF_tok {tot : Prop} {R : SafeRelDT 𝔸 S W Fml X} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
    {B N : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (h : Step M sem σ g t B N σ') (hF : M.SafeDTFRev tot sem lvl R Q Sp D₀ c p m O)
    (ht : σ.pool.val t = some (c, p)) (hfit : FitsAt sem σ g z) (hd : Disjoint B D₀) :
    (σ'.pool = σ.pool.erase t ∧ ∀ s, s ≠ t → σ'.tok.val s = σ.tok.val s) ∨
    (∃ c' p' D₁ m' O', D₁ ⊆ D₀ ∪ N ∧ σ'.pool = σ.pool.insert t (c', p') ∧ σ'.tok = σ.tok ∧
      R Q Sp D₁ c' p' m' O') ∨
    ∃ a cc pc c' p' Qf, a ∉ σ.pool.dom ∧ insert a D₀ ⊆ D₀ ∪ N ∧
      σ'.pool = (σ.pool.insert a (cc, pc)).insert t (c', p') ∧ σ'.tok = σ.tok.insert a Qf ∧
      R (fun _ _ => ∅) (stopPost tot sem Qf) (insert a D₀) cc pc (lvl Qf) ∅ ∧
      R Q Sp (insert a D₀) c' p' m O :=
  Step.proof_safeDTF_tok h hF ht hfit hd

variable {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {Rk : 𝔸 → Ordinal.{u}}

/-- Enlarging the pool reservation preserves a thread’s stage. -/
theorem StageAt.mono {o : Option Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {α : Ordinal.{u}} (h : StageAt M sem lvl D o c p α) (hD : D ⊆ D') :
    StageAt M sem lvl D' o c p α :=
  StageAt.proof_mono h hD

/-- Enlarging the reservation preserves every live stage. -/
theorem StageCl.mono (hG : StageCl M sem lvl D σ Rk) (hD : D ⊆ D') :
    StageCl M sem lvl D' σ Rk :=
  StageCl.proof_mono hG hD

/-- The closed-pool invariant implies the stage and stop-token conditions. -/
theorem GoodCl.stageCl (hG : GoodCl M sem lvl D σ Rk) : StageCl M sem lvl D σ Rk :=
  GoodCl.proof_stageCl hG

/-- A known, fitting pool with hereditary stages is sound beside the observer. -/
theorem StageCl.sound (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    (hG : StageCl M sem lvl D σ Rk) (hK : Known E D σ q) (hfit : Fits sem σ (E.part q)) :
    Sound M sem E (D, σ, q) :=
  StageCl.proof_sound hW hM hE hI hsem hG hK hfit

/-- Updating one live thread at a smaller stage, with run tokens unchanged,
decreases the multiset of live stages. -/
theorem StageCl.goOn {t : 𝔸} {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 W Fml}
    {β : Ordinal.{u}} (hG : StageCl M sem lvl D σ Rk) (htm : t ∈ σ.pool.dom) (hD : D ⊆ D')
    (hpool : σ'.pool = σ.pool.insert t (c', p')) (htok : σ'.tok = σ.tok) (hβ : β < Rk t)
    (hc : StageAt M sem lvl D' (σ.tok.val t) c' p' β) :
    StageCl M sem lvl D' σ' (Function.update Rk t β) ∧
      Relation.CutExpand (· < ·) (σ'.pool.dom.val.map (Function.update Rk t β))
        (σ.pool.dom.val.map Rk) :=
  StageCl.proof_goOn hG htm hD hpool htok hβ hc

/-- After a thread step justified by a total unfolding, every thread has a
stage and the multiset decreases. A fork can replace one stage by two. -/
theorem StageCl.step {g z : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Q : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {D₀ : Finset 𝔸} {m : WithTop ℕ} {O : Finset ℕ} {β : Ordinal.{u}}
    (hG : StageCl M sem lvl D σ Rk) (hfit : FitsAt sem σ g z) (h : Step M sem σ g t B N σ')
    (hd : Disjoint B D) (ht : σ.pool.val t = some (c, p)) (hD₀ : D₀ ⊆ D) (hβ : β < Rk t)
    (hF : M.SafeDTFRev True sem lvl (TotClO M sem lvl β) Q Sp D₀ c p m O)
    (hSp : StopOk sem (fun D' => {r | ∃ O', r ∈ Sp O' D'}) (σ.tok.val t)) :
    ∃ Rk' : 𝔸 → Ordinal.{u}, StageCl M sem lvl (D ∪ N) σ' Rk' ∧
      Relation.CutExpand (· < ·) (σ'.pool.dom.val.map Rk') (σ.pool.dom.val.map Rk) :=
  StageCl.proof_step hG hfit h hd ht hD₀ hβ hF hSp

/-- An observer move preserves all live stages. A collected run token
belongs to a thread that has already returned. -/
theorem StageCl.move {g g' z : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hG : StageCl M sem lvl D σ Rk) (hfit : FitsAt sem σ g z) (h : Move sem σ g l σ' g') :
    StageCl M sem lvl D σ' Rk :=
  StageCl.proof_move hG hfit h

/-- Replace a prefix by its upper witness at a smaller multiset of stages.
A possible divergence transfers to the new pool, possibly at a different observer endpoint. -/
theorem StageCl.below_divAt (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    (hG : StageCl M sem lvl D σ Rk) (hK : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hb : AtBelow M sem lvl D σ Rk) :
    ∃ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml X) (Rk' : 𝔸 → Ordinal.{u}),
      StageCl M sem lvl D' σ' Rk' ∧ Known E D' σ' q ∧ Fits sem σ' (E.part q) ∧
      Relation.CutExpand (· < ·) (σ'.pool.dom.val.map Rk') (σ.pool.dom.val.map Rk) ∧
      ∀ q', DivAt M sem E D σ q q' → ∃ q'', DivAt M sem E D' σ' q q'' :=
  StageCl.proof_below_divAt hW hM hE hI hsem hG hK hfit hb

/-- If no thread admits a prefix replacement, every live thread has a
total unfolding with smaller residual stage. -/
theorem StageCl.unfold_of_not_atBelow (hG : StageCl M sem lvl D σ Rk)
    (hb : ¬ AtBelow M sem lvl D σ Rk) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) :
    ∃ (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml) (D₀ : Finset 𝔸) (m : WithTop ℕ)
      (O : Finset ℕ) (β : Ordinal.{u}), D₀ ⊆ D ∧ β < Rk t ∧
        M.SafeDTFRev True sem lvl (TotClO M sem lvl β) Q Sp D₀ c p m O ∧
        StopOk sem (fun D' => {r | ∃ O', r ∈ Sp O' D'}) (σ.tok.val t) :=
  StageCl.proof_unfold_of_not_atBelow hG hb ht

/-- No finite interaction from a known, fitting pool with hereditary stages
can lead to a thread at bottom or an infinite run of internal steps. -/
theorem StageCl.not_divAt (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    (hG : StageCl M sem lvl D σ Rk) (hK : Known E D σ q) (hfit : Fits sem σ (E.part q)) :
    ∀ q', ¬ DivAt M sem E D σ q q' :=
  StageCl.proof_not_divAt hW hM hE hI hsem hG hK hfit

/-- At a named, fitting start with a compatible stop post, a hereditarily
total thread excludes autonomous divergence at every observer endpoint. -/
theorem TotCl.not_divAt (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : TotCl M sem lvl Q Sp D c p m O) {D₁ : Finset 𝔸} (hD : D ⊆ D₁) {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {o : Option Fml} {q : E.Q} (hS : Start E D₁ T t p o q)
    (hSp : StopOk sem (fun D' => {r | ∃ O', r ∈ Sp O' D'}) o)
    (hF : Fits sem (Cfg.one T t c p o) (E.part q)) (q' : E.Q) :
    ¬ DivAt M sem E D₁ (Cfg.one T t c p o) q q' :=
  TotCl.proof_not_divAt hW hM hE hI hsem hs hD hS hSp hF q'

/-- Given a fitting start, a hereditarily total tree with empty stop post
cannot refine bottom on runs. -/
theorem TotCl.not_le_bot (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : PostT 𝔸 W Fml X} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hst : HasStart S X sem D p)
    (hs : TotCl M sem lvl Q (fun _ _ => ∅) D c p m O) : ¬ LeRet M sem D c ⊥ p :=
  TotCl.proof_not_le_bot hW hM hE hI hsem hst hs

/-- At a fitting start, read-only refinement and hereditary totality
with empty stop post give a return bound in the original reservation. -/
theorem TotCl.ends_of_ro (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : PostT 𝔸 W Fml X} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hst : HasStart S X sem D p)
    (hs : TotCl M sem lvl Q (fun _ _ => ∅) D c p m O) (hro : RoR M sem D c p) :
    ∃ e : X, LeRet M sem D c (Tree.ret e) p :=
  TotCl.proof_ends_of_ro hW hM hE hI hsem hst hs hro

end SC.Pool

end SSA
