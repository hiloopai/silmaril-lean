module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyNames.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolSloppyNames

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyNames.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

section Names

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- A run is a run from fewer names known. -/
theorem gfewer_sim :
    Sys.Sim (gsys M sem E F) (gsys M sem E F) (fun u v => v.1 ⊆ u.1 ∧ v.2 = u.2) :=
  proof_gfewer_sim

/-- **A run of the pool with exchanges, with more names known.**  It is, renamed, a run with the
names `s` known besides.  The renaming fixes the names known at the start. -/
theorem gmore_sim (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) (hFm : E.Marks F D₀) (s : Finset 𝔸) :
    Sys.Sim (gsys M sem E F) (gsys M sem E F) (GMore M sem E D₀ s) :=
  proof_gmore_sim hW hE hsem hN hFm s

/-- A state of a run of the pool with exchanges, renamed, has an infinite run if the state has,
whatever the names known.  The renaming fixes `D₀`. -/
theorem gcatch_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) (hFm : E.Marks F D₀)
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q} {Dp : Finset 𝔸} {π : FinPerm 𝔸}
    (hD₀ : D₀ ⊆ u₁.1) (hG : GInv M sem E u₁) (hπ : ∀ a ∈ D₀, π a = a)
    (h : (gsys M sem E F).Inf u₁) : (gsys M sem E F).Inf (Dp, π • u₁.2.1, π • u₁.2.2) :=
  proof_gcatch_inf hW hE hsem hN hFm hD₀ hG hπ h

/-! ## Names known from the start -/

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- A move makes the names known more. -/
theorem gsys_names_mono {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q} {acc : Bool}
    (hm : (gsys M sem E F).move u acc u') : u.1 ⊆ u'.1 :=
  proof_gsys_names_mono hm

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- A move is a move with the names `J` known besides, if the names known after it are apart from
`J`. -/
theorem greserve_move (hB : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N) {J : Finset 𝔸}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q} {acc : Bool}
    (hm : (gsys M sem E F).move u acc u') (hJ : Disjoint J u'.1) :
    (gsys M sem E F).move (u.1 ∪ J, u.2) acc (u'.1 ∪ J, u'.2) :=
  proof_greserve_move hB hm hJ

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- **A finite run is a run with the names `J` known from the start**, if the names known at its
end are apart from `J`. -/
theorem greserve (hB : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N) {J : Finset 𝔸}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q} (hr : (gsys M sem E F).Reach u u')
    (hJ : Disjoint J u'.1) : (gsys M sem E F).Reach (u.1 ∪ J, u.2) (u'.1 ∪ J, u'.2) :=
  proof_greserve hB hr hJ

/-! ## More names for the threads -/

/-- An exchange, with more names of the thread. -/
theorem Exch.mono {K K' : KMap 𝔸} {t : 𝔸} {σ σ₀ : Cfg 𝔸 S W Fml X} (hx : Exch M sem K t σ σ₀)
    (hK : K.get t ⊆ K'.get t) : Exch M sem K' t σ σ₀ :=
  Exch.proof_mono hx hK

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- **A run is a run with more names for the threads.** -/
theorem kle_sim : Sys.Sim (gsys M sem E F) (gsys M sem E F) (KLe E) :=
  proof_kle_sim

end Names

end Pool

end SSA
