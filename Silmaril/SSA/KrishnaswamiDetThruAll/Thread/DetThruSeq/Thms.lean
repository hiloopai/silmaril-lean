module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruSeq.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDetThruAll.Thread.DetThruSeq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruSeq.lean
   Revision b0560279ae0041ad8f793478473b08c933f2d774. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vb0560279

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- Removing the singleton thread, its token and table leaves the idle configuration. -/
theorem one_idle {T : Tbl 𝔸 W Fml} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {o : Option Fml} :
    (((Cfg.one T t c p o).dropThr t).dropTok t).withTbl Tbl.nil = (Cfg.idle : Cfg 𝔸 S W Fml X) :=
  Proofs.SC.Pool.one_idle

/-- The observer supplies the entire resource of an idle configuration. -/
theorem idle_prod_self (g : Part 𝔸 W Fml) :
    BigJoin ((Cfg.idle : Cfg 𝔸 S W Fml X).part g) (Cfg.idle : Cfg 𝔸 S W Fml X).slots g :=
  Proofs.SC.Pool.idle_prod_self g

/-- Every total resource for an idle configuration equals the observer part. -/
theorem idle_prod {g g₁ : Part 𝔸 W Fml}
    (h : BigJoin ((Cfg.idle : Cfg 𝔸 S W Fml X).part g) (Cfg.idle : Cfg 𝔸 S W Fml X).slots g₁) :
    g₁ = g :=
  Proofs.SC.Pool.idle_prod h

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-- Every finite renaming fixes the idle configuration. -/
theorem Cfg.smul_idle (π : FinPerm 𝔸) : π • (Cfg.idle : Cfg 𝔸 S W Fml X) = Cfg.idle :=
  Proofs.SC.Pool.Cfg.smul_idle π

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Transport an autonomous path between observers supplying the same part. -/
theorem sreach_part_aux {E₁ E₂ : SSA.Pool.Env 𝔸 W Fml X} {q₁ : E₁.Q} {q₂ : E₂.Q}
    (hq : E₂.part q₂ = E₁.part q₁) {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₁.Q}
    (h : (sys M sem E₁).SReach u u') (hu : u.2.2 = q₁) :
    u'.2.2 = q₁ ∧ (sys M sem E₂).SReach (u.1, u.2.1, q₂) (u'.1, u'.2.1, q₂) :=
  Proofs.SC.Pool.sreach_part_aux hq h hu

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Keep the same endpoints and reservations after changing the passive observer. -/
theorem sreach_part {E₁ E₂ : SSA.Pool.Env 𝔸 W Fml X} {q₁ : E₁.Q} {q₂ : E₂.Q}
    (hq : E₂.part q₂ = E₁.part q₁) {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X}
    (h : (sys M sem E₁).SReach (D, σ, q₁) (D', σ', q₁)) :
    (sys M sem E₂).SReach (D, σ, q₂) (D', σ', q₂) :=
  Proofs.SC.Pool.sreach_part hq h

section Start

variable {E : SSA.Pool.Env 𝔸 W Fml X} {d : Z → Tree (thrSigF 𝔸 Fml S).R X} {D : Finset 𝔸}
  {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [Nominal 𝔸 Z] in
/-- Initialize the sequential simulation with an idle second component. -/
theorem seq_start_idle {c : Tree (thrSigF 𝔸 Fml S).R Z} (htD : t ∈ D)
    (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q)) :
    (∀ I : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop, I (D, Cfg.one T t (Tree.bind c d) p o, q) →
        FRelOf sem E I d (D, Cfg.one T t (Tree.bind c d) p o, q)
          (D, Cfg.one T t c p o, ((Cfg.idle : Cfg 𝔸 S W Fml X), E.part q, q))) ∧
      ∀ c' : Tree (thrSigF 𝔸 Fml S).R Z,
        BRel sem E d (D, Cfg.one T t c' p o, ((Cfg.idle : Cfg 𝔸 S W Fml X), E.part q, q))
          (D, Cfg.one T t (Tree.bind c' d) p o, q) :=
  Proofs.SC.Pool.seq_start_idle htD hF

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [Nominal 𝔸 Z] in
/-- Identify the merged state when a completed prefix resumes its continuation. -/
theorem brel_done {z : Z} {r : Part 𝔸 W Fml} {D₂ Dv : Finset 𝔸} (htD : t ∈ D₂) (hDv : Dv ⊆ D₂)
    (hF : Fits sem (Cfg.one T t (d z) r o) (E.part q)) :
    BRel sem E d (D₂, Cfg.done T t z r o, ((Cfg.idle : Cfg 𝔸 S W Fml X), E.part q, q))
      (Dv, Cfg.one T t (d z) r o, q) :=
  Proofs.SC.Pool.brel_done htD hDv hF

end Start

section Transfer

variable {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R X}
  {G : Finset 𝔸}
  {v₁ v₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
  {u₁ u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

/-- Transfer a finite visit to an observer state through the prefix simulation. -/
theorem ShLe.seq_covers (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : ShLeB387 M sem (E.resume M sem d fun _ => False) G v₁ v₂)
    (hR : FRelOf sem E (Sound M sem E) d u₁ v₁) (hB : BRel sem E d v₂ u₂)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u₁ u') :
    ∃ (u₂' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (π : FinPerm 𝔸),
      (sys M sem E).Reach u₂ u₂' ∧ (∀ a ∈ G, π a = a) ∧ π • u₂'.2.2 = u'.2.2 :=
  Proofs.SC.Pool.ShLe.seq_covers hW hM hle hR hB hr

/-- Transfer a completed observation through the prefix simulation. -/
theorem ShLe.seq_ends (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hNF : (E.resume M sem d fun _ => False).Named G) (hN : E.Named G)
    (hle : ShLeB387 M sem (E.resume M sem d fun _ => False) G v₁ v₂)
    (hR : FRelOf sem E (Sound M sem E) d u₁ v₁)
    (hB : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → BRel sem E d (stSmul π v₂) (stSmul π u₂))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X} {q' : E.Q}
    (hr : (sys M sem E).Reach u₁ (D', σ', q')) (he : σ'.pool.dom = ∅) :
    ∃ (u₂' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (π : FinPerm 𝔸),
      (sys M sem E).Reach u₂ u₂' ∧ (∀ a ∈ G, π a = a) ∧ π • u₂'.2 = (σ', q') :=
  Proofs.SC.Pool.ShLe.seq_ends hW hM hE hsem hNF hN hle hR hB hr he

/-- Transfer an infinite marked interaction through the prefix simulation. -/
theorem ShLe.seq_infs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : ShLeB387 M sem (E.resume M sem d fun _ => False) G v₁ v₂)
    (hR : FRelOf sem E (Sound M sem E) d u₁ v₁) (hB : BRel sem E d v₂ u₂)
    (hi : (sys M sem E).Inf u₁) : (sys M sem E).Inf u₂ :=
  Proofs.SC.Pool.ShLe.seq_infs hW hM hle hR hB hi

/-- Transfer divergence after a finite observation through the prefix simulation. -/
theorem ShLe.seq_div (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (F : E.Q → Prop)
    (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F (π • q) → F q)
    (hle : ShLeB387 M sem (E.resume M sem d F) G v₁ v₂)
    (hR : FRelOf sem E (Sound M sem E) d u₁ v₁) (hB : BRel sem E d v₂ u₂)
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u₁ u') (hFu : F u'.2.2)
    (hd : (sys M sem E).Div u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ F u₂'.2.2 ∧ (sys M sem E).Div u₂' :=
  Proofs.SC.Pool.ShLe.seq_div hW hM F hFπ hle hR hB hmk hstuck hr hFu hd

end Transfer

section Core

variable {D sd : Finset 𝔸} {u : Tree (thrSigF 𝔸 Fml S).R Z}
  {κ : Z → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {E : SSA.Pool.Env 𝔸 W Fml X}
  [MulAction (FinPerm 𝔸) E.Q] {D₁ D₂ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml}
  {o : Option Fml} {z₁ : Z} {r₁ : Part 𝔸 W Fml}

/-- Initialize the resumed observer with an idle configuration at a named start. -/
theorem Start.resume_idle (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D₁) {F : E.Q → Prop}
    (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) → ∀ q, F q → F (π • q))
    (hK : Start E D₁ T t p o q) :
    Start (E.resume M sem κ F) D₁ T t p o ((Cfg.idle : Cfg 𝔸 S W Fml X), E.part q, q) :=
  Proofs.SC.Pool.Start.resume_idle hW hM hE hI hsem hκ hsd hFπ hK

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Z] [MulAction (FinPerm 𝔸) E.Q] in
/-- A quiet prefix return gives an autonomous path to the instantiated continuation. -/
theorem sreach_bind_of_end
    (hend : (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml Z)).SReach (D₁, Cfg.one T t u p o, E.part q)
      (D₂, Cfg.done T t z₁ r₁ o, E.part q)) :
    ∃ Dm : Finset 𝔸, Dm ⊆ D₂ ∧
      (sys M sem E).SReach (D₁, Cfg.one T t (Tree.bind u κ) p o, q)
        (Dm, Cfg.one T t (κ z₁) r₁ o, q) :=
  Proofs.SC.Pool.sreach_bind_of_end hend

/-- Transport the relation for a recorded return along a renaming. -/
theorem brel_done_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D₁) (hK : Start E D₁ T t p o q)
    {Dv : Finset 𝔸} (hD₁₂ : D₁ ⊆ D₂) (hDv : Dv ⊆ D₂)
    (hF : Fits sem (Cfg.one T t (κ z₁) r₁ o) (E.part q)) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ D₁, π a = a) :
    BRel sem E κ
      (stSmul π (D₂, Cfg.done T t z₁ r₁ o, ((Cfg.idle : Cfg 𝔸 S W Fml X), E.part q, q)))
      (stSmul π (Dv, Cfg.one T t (κ z₁) r₁ o, q)) :=
  Proofs.SC.Pool.brel_done_smul hsem hκ hsd hK hD₁₂ hDv hF hπ

/-- Factor a contextual end through a clean autonomous prefix return. -/
theorem DetThru.bind_end (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D) (hdu : DetThru M sem D u p) (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t (Tree.bind u κ) p o) (E.part q))
    (hG : Sound M sem E (D₁, Cfg.one T t (Tree.bind u κ) p o, q))
    (hends : ∃ σ' q', Ends M sem E D₁ (Cfg.one T t (Tree.bind u κ) p o) q σ' q') :
    ∃ (D₂ : Finset 𝔸) (z₁ : Z) (r₁ : Part 𝔸 W Fml),
      (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml Z)).SReach (D₁, Cfg.one T t u p o, E.part q)
        (D₂, Cfg.done T t z₁ r₁ o, E.part q) :=
  Proofs.SC.Pool.DetThru.bind_end hW hM hE hI hsem hκ hsd hdu hD hK hF hG hends

/-- Compare a bind to its continuation at a prescribed prefix return. -/
theorem DetThru.bind_shLe (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D) (hdu : DetThru M sem D u p) (hD : D ⊆ D₁)
    (hK : Start E D₁ T t p o q) (hF : Fits sem (Cfg.one T t (Tree.bind u κ) p o) (E.part q))
    (hG : Sound M sem E (D₁, Cfg.one T t (Tree.bind u κ) p o, q))
    (hend : (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml Z)).SReach (D₁, Cfg.one T t u p o, E.part q)
      (D₂, Cfg.done T t z₁ r₁ o, E.part q)) :
    Fits sem (Cfg.one T t (κ z₁) r₁ o) (E.part q) ∧
      ShLeB387 M sem E D₁ (D₁, Cfg.one T t (Tree.bind u κ) p o, q)
        (D₂, Cfg.one T t (κ z₁) r₁ o, q) :=
  Proofs.SC.Pool.DetThru.bind_shLe hW hM hE hI hsem hκ hsd hdu hD hK hF hG hend

end Core

section Bind

variable {D sd : Finset 𝔸} {u : Tree (thrSigF 𝔸 Fml S).R Z}
  {κ : Z → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {E : SSA.Pool.Env 𝔸 W Fml X}
  [MulAction (FinPerm 𝔸) E.Q] {D₁ D₂ : Finset 𝔸} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml}
  {o : Option Fml} {z₁ : Z} {r₁ : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
/-- Run an autonomous path with fewer names reserved, retaining the endpoint. -/
theorem sreach_fewer {D₀ D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q} (hD : D₀ ⊆ D)
    (h : (sys M sem E).SReach (D, σ, q) (D', σ', q')) :
    ∃ D₀', D₀' ⊆ D' ∧ (sys M sem E).SReach (D₀, σ, q) (D₀', σ', q') :=
  Proofs.SC.Pool.sreach_fewer hD h

/-- Recover the postcondition, a named start and result support from a solo prefix return. -/
theorem ValidRuns.done_start {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} (hW : NomSepAlg.W1 𝔸 W)
    (hu : ValidRuns M sem Mid (fun _ => ∅) D u p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t u p o) (E.part q))
    (hend : (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml Z)).SReach (D₁, Cfg.one T t u p o, E.part q)
      (D₂, Cfg.done T t z₁ r₁ o, E.part q)) :
    D₁ ⊆ D₂ ∧ Supports (↑D₂ : Set 𝔸) z₁ ∧ Start E D₂ T t r₁ o q ∧ (z₁, r₁) ∈ Mid D₂ :=
  Proofs.SC.Pool.ValidRuns.done_start hW hu hD hK hF hend

/-- A contextual end of a bind gives an autonomous clean return. -/
theorem DetThru.bind_sreach_done (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {κ' : Z → Tree (thrSigF 𝔸 Fml S).R X} (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D)
    (hdu : DetThru M sem D u p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.bind u κ) p o) (E.part q))
    (hG : Sound M sem E (D₁, Cfg.one T t (Tree.bind u κ) p o, q))
    (hend : (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml Z)).SReach (D₁, Cfg.one T t u p o, E.part q)
      (D₂, Cfg.done T t z₁ r₁ o, E.part q))
    (hnext : (∃ σ' q', Ends M sem E D₂ (Cfg.one T t (κ z₁) r₁ o) q σ' q') →
      ∃ (D₃ : Finset 𝔸) (y : X) (r : Part 𝔸 W Fml),
        (sys M sem E).SReach (D₂, Cfg.one T t (κ' z₁) r₁ o, q) (D₃, Cfg.done T t y r o, q))
    (hends : ∃ σ' q', Ends M sem E D₁ (Cfg.one T t (Tree.bind u κ) p o) q σ' q') :
    ∃ (D₃ : Finset 𝔸) (y : X) (r : Part 𝔸 W Fml),
      (sys M sem E).SReach (D₁, Cfg.one T t (Tree.bind u κ') p o, q)
        (D₃, Cfg.done T t y r o, q) :=
  Proofs.SC.Pool.DetThru.bind_sreach_done hW hM hE hI hsem hκ hsd hdu hD hK hF hG hend hnext hends

/-- Replay a bind through any prescribed autonomous clean return. -/
theorem DetThru.bind_shLe_done (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {κ' : Z → Tree (thrSigF 𝔸 Fml S).R X} (hκ : FunSupports (↑sd : Set 𝔸) κ)
    (hκ' : FunSupports (↑sd : Set 𝔸) κ') (hsd : sd ⊆ D)
    (hdu : DetThru M sem D u p) (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.bind u κ) p o) (E.part q))
    (hGn : Sound M sem E.noMv (D₁, Cfg.one T t (Tree.bind u κ) p o, q))
    (hG' : Sound M sem E (D₁, Cfg.one T t (Tree.bind u κ') p o, q))
    (hend : (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml Z)).SReach (D₁, Cfg.one T t u p o, E.part q)
      (D₂, Cfg.done T t z₁ r₁ o, E.part q))
    (hKκ : Known E D₂ (Cfg.one T t (κ z₁) r₁ o) q)
    (hnext : ∀ (Dw : Finset 𝔸) (z' : X) (r' : Part 𝔸 W Fml),
      (sys M sem E).SReach (D₂, Cfg.one T t (κ z₁) r₁ o, q) (Dw, Cfg.done T t z' r' o, q) →
      ShLeB387 M sem E D₁ (D₂, Cfg.one T t (κ' z₁) r₁ o, q) (Dw, Cfg.done T t z' r' o, q))
    {D₃ : Finset 𝔸} {z : X} {r : Part 𝔸 W Fml}
    (hsr : (sys M sem E).SReach (D₁, Cfg.one T t (Tree.bind u κ) p o, q)
      (D₃, Cfg.done T t z r o, q)) :
    ShLeB387 M sem E D₁ (D₁, Cfg.one T t (Tree.bind u κ') p o, q) (D₃, Cfg.done T t z r o, q) :=
  Proofs.SC.Pool.DetThru.bind_shLe_done hW hM hE hI hsem hκ hκ' hsd hdu hD hK hF hGn hG' hend hKκ hnext hsr

end Bind

/-- (T4) Compose revised replay along a supported continuation and a valid prefix. -/
theorem DetThru.bind (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Z : Type u} [Nominal 𝔸 Z] {D sd : Finset 𝔸} {u : Tree (thrSigF 𝔸 Fml S).R Z}
    {κ : Z → Tree (thrSigF 𝔸 Fml S).R X} {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {p : Part 𝔸 W Fml} (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D)
    (hu : ValidRuns M sem Mid (fun _ => ∅) D u p) (hdu : DetThru M sem D u p)
    (hk : ∀ D' z r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → supp r ⊆ D' →
      (∃ D'', D' ⊆ D'' ∧ (z, r) ∈ Mid D'') → DetThru M sem D' (κ z) r)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind u κ) p) :
    DetThru M sem D (Tree.bind u κ) p :=
  Proofs.SC.Pool.DetThru.bind hW hM hE hI hsem hκ hsd hu hdu hk hv

end SC.Pool

end SSA.Vb0560279
