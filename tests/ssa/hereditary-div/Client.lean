module

import Silmaril.SSA.KrishnaswamiHereditaryDiv.Thms

/-! Clients of Neel Krishnaswami's open SC pool and read-only theorems.
See `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.HereditaryDivClient

open Nom Pool SepAlg
open scoped Pointwise ProdAlg

section Trees

variable {A W F X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
  (hs : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))

include hw hp he hi hs

/-- Start with the closed-pool invariant and let an arbitrary observer
interact. No need to re-establish that invariant after the interaction. -/
theorem afterInteraction {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
    {D U : Finset A} {σ τ : Cfg A S W F X} {q r : E.Q} {rk : A → Ordinal}
    (good : SC.Pool.GoodCl M sem lvl D σ rk) (kn : Known E D σ q) (fit : Fits sem σ (E.part q))
    (path : (sys M sem E).Reach (D, σ, q) (U, τ, r)) (s : E.Q) : ¬ DivAt M sem E U τ r s := by
  rintro ⟨V, ρ, tail, bad⟩
  exact good.stageCl.not_divAt hw hp he hi hs kn fit s ⟨V, ρ, path.trans tail, bad⟩

/-- One fitting start suffices. Even a proof using larger witness reservations
gives a unique return bound supported by the original names. -/
theorem uniqueBound {D U : Finset A} {p : Part A W F} {Q : PostT A W F X}
    {m : WithTop ℕ} {O : Finset ℕ} {c : Tree (thrSigF A F S).R X}
    (st : HasStart S X sem U p) (h : SC.Pool.TotCl M sem lvl Q (fun _ _ => ∅) D c p m O)
    (ro : RoR M sem D c p) :
    ∃! x, supp x ⊆ D ∧ LeRet M sem D c (Tree.ret x) p :=
  let ⟨x, hx⟩ := h.ends_of_ro hw hp he hi hs st.any ro
  ⟨x, ⟨hx.supp_ret, hx⟩, fun _ hy => LeRet.ret_unique st.any hy.2 hx⟩

end Trees

open Designated Designated.Ref Designated.SC

/-- For each entry holding choose a fitting start at any reservation.
The exit assertion ignores the lockset. The invariant and frame are arbitrary. -/
theorem strengthen {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
    {T : ThrModel I.toInterpretation N} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P J F : CAssn T Γ} {δ : Fx}
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
    (loc : ∀ a, I.mach.LocalAct a) (indep : ∀ γ e, SSA.NoLockset (L.at γ e))
    (fits : ∀ γ q, q ∈ P.sat γ → ∃ D, HasStart I.sig (I.lab l) T.sem D q.1)
    (valid : (SSA.Ref.scTotCl T).ValidReg L r P) (eff : V4b3f8f5b.SC.CEffRegR L r P δ)
    (ro : δ.ro) (φ : Fx) :
    (SSA.Ref.scTotCl T).ValidReg (((L.and J).star F).seq φ) r ((P.and J).star F) :=
  SSA.Ref.scTotCl_roInvAtR he hi hw loc indep
    (fun γ q h _ => let ⟨_, st⟩ := fits γ q h; st.any) valid eff ro φ

end SSA.HereditaryDivClient
