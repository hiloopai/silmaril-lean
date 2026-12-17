module

public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyS4Inv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4Inv.lean
   Revision 96c4f21acce798cf04d904aef15fc5d696b0917c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V96c4f21a.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open _root_.SSA.V79f482db.SC.Pool (GivenChainOk StageOk)
open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp)
open _root_.SSA.SC.Pool (Rd Colours Rounds)
open _root_.SSA.V79f482db.SC.Pool (sdDark)
open _root_.SSA.Vc314fd3e.SC.Pool (sdSys)
open _root_.SSA.Vcf4d4394.SC.Pool
open scoped Pointwise ProdAlg

section Keep

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_fwdRunOk_of {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Y ⊕ A' → Y}
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hK : S4KeepOk M sem E fz own G Rs F Jr J J' sd c c' τ) :
    FwdRunOk M sem E fz own G Rs F Jr J J' sd c c' τ := by
  intro H hPE hGC hS3 hU hprem hJr
  obtain ⟨hinit, hstep, hmove⟩ := hK H hPE hGC hS3 hU hprem hJr
  refine ⟨fun θ pre gh x r l =>
    FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x r l ∧
      S4Inv M sem E own G Rs F Jr J c c' τ sd θ pre x r l, fun _ _ _ _ _ _ h => h.1, ?_, ?_, ?_⟩
  · intro D σr σ g o sn hR htbl hP hKl hlib htk hgf hkf hsf hfs hfit hgp hKr hSt
    exact ⟨fwdStartOk E own G Rs F (Sum.map id τ) (Tree.go c) D σr σ g o sn hR htbl hP hKl hlib
      htk hgf hkf hsf hfs hfit hgp hKr,
      hinit D σr σ g o sn hR htbl hP hKl hlib htk hgf hkf hsf hfs hfit hgp hKr hSt⟩
  · intro θ pre gh x r r' l hR hs hsafe hout
    obtain ⟨hck, hkeep⟩ := hstep θ pre gh x r r' l hR.1 hR.2 hs hsafe hout
    obtain ⟨θ', gh', l', hl, hq, hθ, hat'⟩ :=
      (hS3 E G Rs F Jr).1 H θ pre gh x r r' l hR.1 hs hck hsafe hout
    exact ⟨θ', gh', l', hl, hq, hθ, hat', hkeep θ' gh' l' hl hq hθ hat'⟩
  · intro θ pre gh x r r' l acc hR hm hJ ho hkp ho'
    cases hm with
    | @mk D σr σr' q q' B N lb z hF hmE hmv hfit' hd =>
      obtain ⟨h1, h2, hkeep⟩ := hmove θ pre gh x D σr σr' q q' B N lb z l acc hR.1 hR.2 hF hmE
        hmv hfit' hd hJ ho hkp ho'
      obtain ⟨θ', pre', gh', x', s, l', hl, hrt, hθ, hat'⟩ :=
        (hS3 E G Rs F Jr).2 H θ pre gh x D σr σr' q q' B N lb z l acc hR.1 hF hmE hmv hfit' hd
          h1 h2 hJ ho hkp ho'
      exact ⟨θ', pre', gh', x', s, l', hl, hrt, hθ, hat', hkeep θ' pre' gh' x' s l' hl hrt hθ hat'⟩

end Keep

end SSA.V96c4f21a.SC.Pool
