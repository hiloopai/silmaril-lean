module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRBind.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunEffects.Thread.EffRBind

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRBind.lean
   Revision 94785256fc1e5de0db30162f6e0627b0279c56d8. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

section Inv

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {D₀ : Finset 𝔸}

namespace NbC

variable {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q q' : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
  {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}

theorem estep (hW : NomSepAlg.W1 𝔸 W)
    (hC : NbC M sem E d Mid Sp t D₀ D σ q σ₁ ρ₁ σ₂ g₁)
    (hnr : ∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p))
    (hF : FitsAt sem σ (E.part q) z) (hst : Step M sem σ (E.part q) s B N σ')
    (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ σ₁' ρ₁' σ₂' g₁', NbC M sem E d Mid Sp t D₀ (D ∪ N ∪ supp z.1) σ' q σ₁' ρ₁' σ₂' g₁' ∧
      (s ∈ σ₁.pool.dom → σ₂' = σ₂) ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ B ∧
      σ₁'.pool.dom ⊆ σ₁.pool.dom ∪ B :=
  proof_estep hW hC hnr hF hst hd

theorem emove (hC : NbC M sem E d Mid Sp t D₀ D σ q σ₁ ρ₁ σ₂ g₁)
    {l : MvLbl 𝔸 W Fml Y} {acc : Bool} (hF : FitsAt sem σ (E.part q) z)
    (hmE : E.move q B N l acc q') (hmv : Move sem σ (E.part q) l σ' (E.part q'))
    (hfit' : Fits sem σ' (E.part q')) (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ σ₁' ρ₁' σ₂' g₁', NbC M sem E d Mid Sp t D₀ (D ∪ N ∪ supp z.1) σ' q' σ₁' ρ₁' σ₂' g₁' ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∧ σ₁'.pool = σ₁.pool :=
  proof_emove hC hF hmE hmv hfit' hd

theorem dead (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hC : NbC M sem E d Mid Sp t D₀ D σ q σ₁ ρ₁ σ₂ g₁)
    (hnr : ∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p))
    (hd : (sys M sem E).Dead (D, σ, q)) :
    (sys M sem (E.resume M sem d fun _ => False)).Dead (D, σ₁, (σ₂, g₁, q)) :=
  proof_dead hW hM hC hnr hd

end NbC

variable {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

theorem NbC.noret_gone {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml}
    (hC : NbC M sem E d Mid Sp t D₀ D σ q σ₁ ρ₁ σ₂ g₁) (ht : t ∉ σ₁.pool.dom) :
    ∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p) :=
  NbC.proof_noret_gone hC ht

section Tr

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hk : ∀ D z r, D₀ ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, r) ∈ Mid D →
    NbR M sem Sp D (d z) r)

include hW hM hE hI hsem hk

theorem NbC.switch {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml}
    (hC : NbC M sem E d Mid Sp t D₀ D σ q σ₁ ρ₁ σ₂ g₁)
    (he : σ₂.pool.dom ∪ σ₂.out.dom = ∅) {y : Z} {r : Part 𝔸 W Fml}
    (hs : σ₁.pool.val t = some (Tree.ret y, r)) : NbI M sem E d Mid Sp t D₀ (D, σ, q) :=
  NbC.proof_switch hW hM hE hI hsem hk hC he hs

theorem NbC.inv {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml}
    (hC : NbC M sem E d Mid Sp t D₀ D σ q σ₁ ρ₁ σ₂ g₁)
    (he : σ₂.pool.dom ∪ σ₂.out.dom = ∅) : NbI M sem E d Mid Sp t D₀ (D, σ, q) :=
  NbC.proof_inv hW hM hE hI hsem hk hC he

theorem NbI.tr (h : NbI M sem E d Mid Sp t D₀ u) (ht : (sys M sem E).tr u u') :
    NbI M sem E d Mid Sp t D₀ u' :=
  NbI.proof_tr hW hM hE hI hsem hk h ht

theorem NbI.reach (h : NbI M sem E d Mid Sp t D₀ u) (hr : (sys M sem E).Reach u u') :
    NbI M sem E d Mid Sp t D₀ u' :=
  NbI.proof_reach hW hM hE hI hsem hk h hr

omit hE hI hsem hk in
theorem NbI.not_dead (h : NbI M sem E d Mid Sp t D₀ u) (hne : u.2.1.pool.dom ≠ ∅) :
    ¬ (sys M sem E).Dead u :=
  NbI.proof_not_dead hW hM h hne

end Tr

end Inv

theorem NbC.one (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : ValidRuns M sem Mid Sp D c p)
    (hn : NbR M sem Sp D c p) (hsup : Supports (↑D : Set 𝔸) (Tree.bind c d))
    {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} {q : E.Q} {t : 𝔸}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₀) (hK : Start E D₀ T t p o q)
    (hSp : StopOk sem Sp o) (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q))
    (hG : Sound M sem E (D₀, Cfg.one T t (Tree.bind c d) p o, q)) :
    ∃ (σ₂ : Cfg 𝔸 S W Fml Y) (g₁ : Part 𝔸 W Fml),
      NbC M sem E d Mid Sp t D D₀ (Cfg.one T t (Tree.bind c d) p o) q (Cfg.one T t c p o)
        (Cfg.one T t (Tree.bind c d) p o) σ₂ g₁ ∧ σ₂.pool.dom ∪ σ₂.out.dom = ∅ :=
  NbC.proof_one hW hM hE hI hsem hd hsd hc hn hsup hD hK hSp hF hG

/-- Sequence a nonblocking prefix with nonblocking continuations.
The prefix and composite must be valid for the same stop post. -/
theorem NbR.bind (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : ValidRuns M sem Mid Sp D c p) (hn : NbR M sem Sp D c p)
    (hk : ∀ D' z r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, r) ∈ Mid D' →
      NbR M sem Sp D' (d z) r)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind c d) p) :
    NbR M sem Sp D (Tree.bind c d) p :=
  NbR.proof_bind hW hM hE hI hsem hd hsd hc hn hk hv

theorem NbR.node (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Mid : Finset 𝔸 → Set ((thrSigF 𝔸 Fml S).R a × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D)
    (ha : ValidRuns M sem Mid Sp D (Tree.op a) p) (hn : NbR M sem Sp D (Tree.op a) p)
    (hk : ∀ D' r p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret r : Tree (thrSigF 𝔸 Fml S).R ((thrSigF 𝔸 Fml S).R a)) →
      (r, p') ∈ Mid D' → NbR M sem Sp D' (κ r) p')
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.node a κ) p) :
    NbR M sem Sp D (Tree.node a κ) p :=
  NbR.proof_node hW hM hE hI hsem hκ hsd ha hn hk hv

section ThrF

variable {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem AllThrF.tr {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : AllThrF u.2.1)
    (ht : (sys M sem E).tr u u') : AllThrF u'.2.1 :=
  AllThrF.proof_tr h ht

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem AllThrF.reach {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : AllThrF u.2.1)
    (hr : (sys M sem E).Reach u u') : AllThrF u'.2.1 :=
  AllThrF.proof_reach h hr

/-- Under I0, validity of a lifted base tree suffices for nonblocking. -/
theorem NbR.thrF (hW : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, M.step a w ≠ some ∅)
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D : Finset 𝔸} {c₀ : Tree S.R X} {p : Part 𝔸 W Fml}
    (hv : ValidRuns M sem Post Sp D (Tree.thrF c₀) p) : NbR M sem Sp D (Tree.thrF c₀) p :=
  NbR.proof_thrF hW hnb hv

/-- I0 rules out a blocked branch of the deterministic witness.
Equivariance and support permit forgetting its private reservation. -/
theorem DetR.nbR (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnb : ∀ a w, M.step a w ≠ some ∅) {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hc : Supports (↑D : Set 𝔸) c) (h : DetR M sem D c p) :
    NbR M sem (fun _ => ∅) D c p := by
  obtain ⟨s, c₀, -, -, hle⟩ := h
  exact NbR.forget hW hE hsem hc (NbR.of_leR hle (NbR.thrF hW hnb hle.valid'))

end ThrF

end Pool

end SSA

-- Original SC spellings resolve to the same constants.

namespace SSA.SC.Pool
export _root_.SSA.Pool (AllThrF Free NbC NbI)
end SSA.SC.Pool

namespace SSA.SC.Pool.AllThrF
export _root_.SSA.Pool.AllThrF (reach tr)
end SSA.SC.Pool.AllThrF

namespace SSA.SC.Pool.DetR
export _root_.SSA.Pool.DetR (nbR)
end SSA.SC.Pool.DetR

namespace SSA.SC.Pool.NbC
export _root_.SSA.Pool.NbC (mk rec sub left jl valid free sound known id stop)
export _root_.SSA.Pool.NbC (dead emove estep inv noret_gone one switch thr_ok)
end SSA.SC.Pool.NbC

namespace SSA.SC.Pool.NbI
export _root_.SSA.Pool.NbI (rec before after)
export _root_.SSA.Pool.NbI (not_dead reach tr)
end SSA.SC.Pool.NbI

namespace SSA.SC.Pool.NbR
export _root_.SSA.Pool.NbR (bind node thrF)
end SSA.SC.Pool.NbR
