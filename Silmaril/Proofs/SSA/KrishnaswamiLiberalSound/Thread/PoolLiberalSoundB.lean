module

public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundB.Defs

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

theorem LibJoinF.proof_of_step (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X} {s : Finset 𝔸}
    {w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : LibJoinF M sem E G π v u m) (hGs : G ⊆ s) (hsm : Supports (↑s : Set 𝔸) m)
    (hsq : Supports (↑s : Set 𝔸) v.2.2.env)
    (hT : (sys M sem E).step (s, m, v.2.2.env) w) (hw : w.2.2 = v'.2.2.env)
    (hA : LibAfter M sem E G v' w.2.1) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q),
      (sys M sem E).step u u' ∧ LibJoinF M sem E G π' v' u' w.2.1 := by
  have hb := h.base.base
  obtain ⟨π', u', hπ', hT', hu1, hu2⟩ :=
    transfer_step hE hsem hN (U := u.1) (π := π) hGs hsm hsq hb.fixG hT
  have hfm : Fits sem w.2.1 (E.part w.2.2) := by
    cases hT with
    | mk hF hs _ => exact hs.fits ⟨_, hF⟩
  have eu : (u.1, π • m, π • v.2.2.env) = u := by
    obtain ⟨u1, u2, u3⟩ := u
    rw [show u2 = π • m from hb.pool, show u3 = π • v.2.2.env from hb.env]
  rw [eu] at hT'
  refine ⟨π', u', hT', ⟨⟨⟨hπ', hA.mg, hu1, by rw [hu2, hw], hA.fitS, by rw [← hw]; exact hfm,
    hA.libProd, hA.knownS, hb.knownT.step hW hT', ?_, hA.old⟩, hA.freeX, hA.privIds⟩,
    hA.loose, hA.tokApart⟩⟩
  obtain ⟨s', -, -, h1, h2, h3, h4⟩ := hA.freeX
  exact ⟨s', h1, h2, h3, h4⟩

theorem LibJoinF.proof_of_move
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X} {s : Finset 𝔸} {acc : Bool}
    {w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : LibJoinF M sem E G π v u m) (hGs : G ⊆ s) (hsm : Supports (↑s : Set 𝔸) m)
    (hsq : Supports (↑s : Set 𝔸) v.2.2.env)
    (hT : (sys M sem E).move (s, m, v.2.2.env) acc w) (hw : w.2.2 = v'.2.2.env)
    (hA : LibAfter M sem E G v' w.2.1) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q),
      (sys M sem E).move u acc u' ∧ LibJoinF M sem E G π' v' u' w.2.1 := by
  have hb := h.base.base
  obtain ⟨π', u', hπ', hT', hu1, hu2⟩ :=
    transfer_move hsem hN (U := u.1) (π := π) hGs hsm hsq hb.fixG hT
  have hfm : Fits sem w.2.1 (E.part w.2.2) := by
    cases hT with
    | mk _ _ _ hfit _ => exact hfit
  have eu : (u.1, π • m, π • v.2.2.env) = u := by
    obtain ⟨u1, u2, u3⟩ := u
    rw [show u2 = π • m from hb.pool, show u3 = π • v.2.2.env from hb.env]
  rw [eu] at hT'
  refine ⟨π', u', hT', ⟨⟨⟨hπ', hA.mg, hu1, by rw [hu2, hw], hA.fitS, by rw [← hw]; exact hfm,
    hA.libProd, hA.knownS, hb.knownT.move hT', ?_, hA.old⟩, hA.freeX, hA.privIds⟩,
    hA.loose, hA.tokApart⟩⟩
  obtain ⟨s', -, -, h1, h2, h3, h4⟩ := hA.freeX
  exact ⟨s', h1, h2, h3, h4⟩

end

theorem MgRel.proof_setThrR {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : ρ.pool.val t = none)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    MgRel P (σ₂.setThr t c p) ρ (m.setThr t c p) :=
  { h with pool := h.pool.insert_right ht _ }

theorem MgRel.proof_dropThrR {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : ρ.pool.val t = none) :
    MgRel P (σ₂.dropThr t) ρ (m.dropThr t) :=
  { h with pool := h.pool.erase_right ht }

theorem MgRel.proof_setTokR {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : ρ.tok.val t = none) (Q : Fml) :
    MgRel P (σ₂.setTok t Q) ρ (m.setTok t Q) :=
  { h with tok := h.tok.insert_right ht _ }

theorem MgRel.proof_dropTokR {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : ρ.tok.val t = none) :
    MgRel P (σ₂.dropTok t) ρ (m.dropTok t) :=
  { h with tok := h.tok.erase_right ht }

theorem MgRel.proof_putOutR {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : ρ.out.val t = none) (x : X)
    (p : Part 𝔸 W Fml) : MgRel P (σ₂.putOut t x p) ρ (m.putOut t x p) :=
  { h with out := h.out.insert_right ht _ }

theorem MgRel.proof_dropOutR {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : ρ.out.val t = none) :
    MgRel P (σ₂.dropOut t) ρ (m.dropOut t) :=
  { h with out := h.out.erase_right ht }

theorem MgRel.proof_setRestR {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {r r' : Part 𝔸 W Fml} (hr : Join ρ.rest r r') :
    MgRel P (σ₂.setRest r) ρ (m.setRest r') :=
  { h with rest := hr }

theorem MgRel.proof_withTblR {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {P' : Finset 𝔸} {T Tm : Tbl 𝔸 W Fml}
    (hT : TblMg P' T ρ.toTbl Tm) : MgRel P' (σ₂.withTbl T) ρ (m.withTbl Tm) :=
  { h with tbl := hT }

theorem MgRel.proof_withTblL {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {T Tm : Tbl 𝔸 W Fml}
    (hT : TblMg P σ₂.toTbl T Tm) : MgRel P σ₂ (ρ.withTbl T) (m.withTbl Tm) :=
  { h with tbl := hT }

end SSA.Ve4af7af9.SC.Pool
