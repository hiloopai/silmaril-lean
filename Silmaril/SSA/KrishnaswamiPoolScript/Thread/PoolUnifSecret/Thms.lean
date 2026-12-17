module

public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolScript.Thms
public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolNamesMade.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolScript.Thread.PoolUnifSecret

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifSecret.lean
   Revision e305ed935aa76ad0d3cbd30c7c9f76ce48d1cd1f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- Renaming maps the entire set of names in an observer label. -/
theorem MvLbl.names_smul (π : FinPerm 𝔸) (l : MvLbl 𝔸 W Fml X) :
    (π • l).names = l.names.map π.toEmbedding :=
  Proofs.MvLbl.names_smul π l

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- Extract a reachable pre-move pool and the last recorded move, allowing later pool steps. -/
theorem Script.reach_snoc {G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × SHist 𝔸 W Fml X}
    (hr : (sys M sem (Env.script G H)).Reach u u') {h₁ : SHist 𝔸 W Fml X} {r : SRec 𝔸 W Fml X}
    (e : u'.2.2 = h₁.snoc r) (hlen : u.2.2.recs.length ≤ h₁.recs.length) :
    ∃ D₁ σ₁ σ₂ g', (sys M sem (Env.script G H)).Reach u (D₁, σ₁, h₁) ∧
      Move sem σ₁ (SHist.part h₁) r.lbl σ₂ g' :=
  Proofs.Script.reach_snoc hr e hlen

/-- Transfer the observer's restriction on protected names to a script of its histories. -/
theorem Script.hists_apart {E : _root_.SSA.Pool.Env 𝔸 W Fml X} {G U : Finset 𝔸} {q₀ : E.Q}
    {H : Set (SHist 𝔸 W Fml X)} (hH : H ⊆ Script.hists E q₀) (hU : U ⊆ G)
    (hE : ∀ q B N l acc q', E.move q B N l acc q' → ∀ a ∈ l.names, a ∈ U → a ∈ l.given) :
    ∀ q B N l acc q', (Env.script G H).move q B N l acc q' →
      ∀ a ∈ l.names, a ∈ U → a ∈ l.given :=
  Proofs.Script.hists_apart hH hU hE

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- A move reachable on the source cannot give a protected name when the target starts supported away
from it and the observer satisfies the label restriction. -/
theorem LeR.given_apart (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hM : ∀ a, M.PersAct a)
    (hle : LeR M sem Sp D₀ c c' p) {E : _root_.SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D₀ ⊆ D) (hS : Start E D T t p o q)
    (hSp : StopOk sem Sp o) (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    {U s : Finset 𝔸} (hU : U ⊆ D) (hs : Supports (↑s : Set 𝔸) (Cfg.one T t c' p o))
    (hsU : Disjoint s U)
    (hE : ∀ q B N l acc q', E.move q B N l acc q' → ∀ a ∈ l.names, a ∈ U → a ∈ l.given)
    {D₁ : Finset 𝔸} {σ₁ σ₂ : Cfg 𝔸 S W Fml X} {q₁ q₂ : E.Q}
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) (D₁, σ₁, q₁))
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} {z : Part 𝔸 W Fml}
    (hFit : FitsAt sem σ₁ (E.part q₁) z) (hmv : E.move q₁ B N l acc q₂)
    (hmove : Move sem σ₁ (E.part q₁) l σ₂ (E.part q₂)) (hfit₂ : Fits sem σ₂ (E.part q₂))
    (hd : Disjoint B (D₁ ∪ supp z.1)) : Disjoint l.given U :=
  Proofs.LeR.given_apart hW hI hM hle hD hS hSp hfit hU hs hsU hE hr hFit hmv hmove hfit₂ hd

section Round

variable {A A' Y : Type u} [Nominal 𝔸 A'] [Nominal 𝔸 Y] {sd : Finset 𝔸}
  {cr : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {cr' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {τ : A → A'}

/-- Apply non-disclosure to a round using the target code, image, resource and table support bounds. -/
theorem EquivRet.round_given_apart (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hM : ∀ a, M.PersAct a) (hcs' : FunSupports (↑sd : Set 𝔸) cr') {a : A}
    (heq : EquivRet M sem D₀ (Tree.bind (cr a) (Tree.rmap τ)) (cr' (τ a)) p)
    {E : _root_.SSA.Pool.Env 𝔸 W Fml (Y ⊕ A')} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D₀ ⊆ D) (hS : Start E D T t p o q)
    (hSp : StopOk sem (fun _ => ∅) o)
    (hfit : Fits sem (Cfg.one T t (Tree.bind (cr a) (Tree.rmap τ)) p o) (E.part q))
    {U s₀ : Finset 𝔸} (hU : U ⊆ D) (hUa : Disjoint (sd ∪ supp (τ a) ∪ supp p) U)
    (ht : t ∈ s₀) (hT : Supports (↑s₀ : Set 𝔸) T) (ho : ∀ Q, o = some Q → supp Q ⊆ s₀)
    (hs₀ : Disjoint s₀ U)
    (hE : ∀ q B N l acc q', E.move q B N l acc q' → ∀ a ∈ l.names, a ∈ U → a ∈ l.given)
    {D₁ : Finset 𝔸} {σ₁ σ₂ : Cfg 𝔸 S W Fml (Y ⊕ A')} {q₁ q₂ : E.Q}
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.bind (cr a) (Tree.rmap τ)) p o, q)
      (D₁, σ₁, q₁))
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml (Y ⊕ A')} {acc : Bool} {z : Part 𝔸 W Fml}
    (hFit : FitsAt sem σ₁ (E.part q₁) z) (hmv : E.move q₁ B N l acc q₂)
    (hmove : Move sem σ₁ (E.part q₁) l σ₂ (E.part q₂)) (hfit₂ : Fits sem σ₂ (E.part q₂))
    (hd : Disjoint B (D₁ ∪ supp z.1)) : Disjoint l.given U :=
  Proofs.EquivRet.round_given_apart hW hI hM hcs' heq hD hS hSp hfit hU hUa ht hT ho hs₀ hE hr
    hFit hmv hmove hfit₂ hd

end Round

end SSA.SC.Pool

namespace SSA.Pool.MvLbl
export _root_.SSA.SC.Pool.MvLbl (names_smul)
end SSA.Pool.MvLbl

namespace SSA.Pool.Script
export _root_.SSA.SC.Pool.Script (reach_snoc hists_apart)
end SSA.Pool.Script

namespace SSA.Pool.LeR
export _root_.SSA.SC.Pool.LeR (given_apart)
end SSA.Pool.LeR

namespace SSA.Pool.EquivRet
export _root_.SSA.SC.Pool.EquivRet (round_given_apart)
end SSA.Pool.EquivRet
