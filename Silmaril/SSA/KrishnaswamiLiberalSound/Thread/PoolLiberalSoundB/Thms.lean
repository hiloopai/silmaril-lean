module

public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundB.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundB

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalSoundB.lean
   Revision e4af7af9c2c80e8a1127c424e6398732ed3f78bd. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Ve4af7af9.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr stripTok markHeld stripTok_smul stripTok_empty markHeld_empty)
open _root_.SSA.V6807f849.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- **A step of the one pool, from the names `s`**, gives the step from the target and the relation. -/
theorem LibJoinF.of_step (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X} {s : Finset 𝔸}
    {w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : LibJoinF M sem E G π v u m) (hGs : G ⊆ s) (hsm : Supports (↑s : Set 𝔸) m)
    (hsq : Supports (↑s : Set 𝔸) v.2.2.env)
    (hT : (sys M sem E).step (s, m, v.2.2.env) w) (hw : w.2.2 = v'.2.2.env)
    (hA : LibAfter M sem E G v' w.2.1) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q),
      (sys M sem E).step u u' ∧ LibJoinF M sem E G π' v' u' w.2.1 :=
  LibJoinF.proof_of_step hW hE hsem hN h hGs hsm hsq hT hw hA

/-- **A move of `E` beside the one pool, from the names `s`**, gives the move from the target and the
relation. -/
theorem LibJoinF.of_move
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X} {s : Finset 𝔸} {acc : Bool}
    {w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : LibJoinF M sem E G π v u m) (hGs : G ⊆ s) (hsm : Supports (↑s : Set 𝔸) m)
    (hsq : Supports (↑s : Set 𝔸) v.2.2.env)
    (hT : (sys M sem E).move (s, m, v.2.2.env) acc w) (hw : w.2.2 = v'.2.2.env)
    (hA : LibAfter M sem E G v' w.2.1) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q),
      (sys M sem E).move u acc u' ∧ LibJoinF M sem E G π' v' u' w.2.1 :=
  LibJoinF.proof_of_move hsem hN h hGs hsm hsq hT hw hA

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

variable {P : Finset 𝔸} {σ₂ ρ m : Cfg 𝔸 S W Fml X}

theorem MgRel.setThrR (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : ρ.pool.val t = none)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    MgRel P (σ₂.setThr t c p) ρ (m.setThr t c p) :=
  MgRel.proof_setThrR h ht c p

theorem MgRel.dropThrR (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : ρ.pool.val t = none) :
    MgRel P (σ₂.dropThr t) ρ (m.dropThr t) :=
  MgRel.proof_dropThrR h ht

theorem MgRel.setTokR (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : ρ.tok.val t = none) (Q : Fml) :
    MgRel P (σ₂.setTok t Q) ρ (m.setTok t Q) :=
  MgRel.proof_setTokR h ht Q

theorem MgRel.dropTokR (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : ρ.tok.val t = none) :
    MgRel P (σ₂.dropTok t) ρ (m.dropTok t) :=
  MgRel.proof_dropTokR h ht

theorem MgRel.putOutR (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : ρ.out.val t = none) (x : X)
    (p : Part 𝔸 W Fml) : MgRel P (σ₂.putOut t x p) ρ (m.putOut t x p) :=
  MgRel.proof_putOutR h ht x p

theorem MgRel.dropOutR (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : ρ.out.val t = none) :
    MgRel P (σ₂.dropOut t) ρ (m.dropOut t) :=
  MgRel.proof_dropOutR h ht

theorem MgRel.setRestR (h : MgRel P σ₂ ρ m) {r r' : Part 𝔸 W Fml} (hr : Join ρ.rest r r') :
    MgRel P (σ₂.setRest r) ρ (m.setRest r') :=
  MgRel.proof_setRestR h hr

theorem MgRel.withTblR (h : MgRel P σ₂ ρ m) {P' : Finset 𝔸} {T Tm : Tbl 𝔸 W Fml}
    (hT : TblMg P' T ρ.toTbl Tm) : MgRel P' (σ₂.withTbl T) ρ (m.withTbl Tm) :=
  MgRel.proof_withTblR h hT

theorem MgRel.withTblL (h : MgRel P σ₂ ρ m) {T Tm : Tbl 𝔸 W Fml}
    (hT : TblMg P σ₂.toTbl T Tm) : MgRel P σ₂ (ρ.withTbl T) (m.withTbl Tm) :=
  MgRel.proof_withTblL h hT

end

end SSA.Ve4af7af9.SC.Pool
