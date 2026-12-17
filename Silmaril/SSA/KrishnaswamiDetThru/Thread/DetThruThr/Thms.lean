module

public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruThr.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDetThru.Thread.DetThruThr

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruThr.lean
   Revision 54a6cc9d1e617a33fcd017ce324b6fc3eac4483d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V54a6cc9d

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

open _root_.SSA.Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

theorem Along.refl {D : Finset 𝔸} {c₀ : Tree S.R X} {h₀ : W} (hnf : ¬ M.Faults c₀ h₀) :
    Machine.Along M D c₀ h₀ c₀ h₀ :=
  Proofs.Machine.Along.refl hnf

theorem Along.step {D : Finset 𝔸} {c₀ c c' : Tree S.R X} {h₀ h h' : W} {B : Finset 𝔸}
    (ha : Machine.Along M D c₀ h₀ c h) (hs : M.Step c h B c' h') (hB : Disjoint B D) :
    Machine.Along M D c₀ h₀ c' h' :=
  Proofs.Machine.Along.step ha hs hB

theorem Along.exit {D : Finset 𝔸} {c₀ : Tree S.R X} {h₀ h : W} {x : X}
    (ha : Machine.Along M D c₀ h₀ (Tree.ret x) h) : ∃ B, M.Exits c₀ h₀ B x h ∧ Disjoint B D :=
  Proofs.Machine.Along.exit ha

theorem LocalAct.step_alone (hW : NomSepAlg.W1 𝔸 W) {a : S.Act} (ha : M.LocalAct a)
    {κ : S.R a → Tree S.R X} {h g w w' h' : W} {B : Finset 𝔸} {c' : Tree S.R X}
    (h0 : M.step a h ≠ none) (hj : Join h g w) (hs : M.Step (Tree.node a κ) w B c' w')
    (hj' : Join h' g w') : M.Step (Tree.node a κ) h B c' h' :=
  Proofs.Machine.LocalAct.step_alone hW ha h0 hj hs hj'

variable {Fml : Type u} [Nominal 𝔸 Fml]

theorem safeDTot_thrF (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a)
    (hnb : ∀ a w, M.step a w ≠ some ∅) {tot : Prop} {sem : Fml → Set (Part 𝔸 W Fml)}
    {lvl : Fml → ℕ} (Sp : PostP 𝔸 W Fml) (τ : Tok 𝔸 Fml) (m : WithTop ℕ) (O : Finset ℕ)
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} (hs : Supports (↑D : Set 𝔸) c)
    (hnf : ¬ M.Faults c h) (hnd : ¬ M.Diverges c h) :
    M.SafeDTotRev tot sem lvl (fun _ _ => Set.univ) Sp D (Tree.thrF c) ((h, τ) : Part 𝔸 W Fml) m
      O :=
  Proofs.Machine.safeDTot_thrF hW hL hnb Sp τ m O hs hnf hnd

omit [Nominal 𝔸 X] [Nominal 𝔸 Fml] in
theorem acts_local_thrF (hL : ∀ a, M.LocalAct a) (c : Tree S.R X) :
    Machine.Acts (M.LocalNode Fml) (Tree.thrF c : Tree (thrSigF 𝔸 Fml S).R X) :=
  Proofs.Machine.acts_local_thrF hL c

end Machine

namespace SC.Pool

open _root_.SSA.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : SSA.Pool.Env 𝔸 W Fml X}

section Thr

variable [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}

theorem estep_thrF (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a) {D : Finset 𝔸}
    {c : Tree S.R X} {h : W} {τ : Tok 𝔸 Fml} {q : E.Q}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hK : Known E D (Cfg.one T t (Tree.thrF c) (h, τ) o) q) (hnf : ¬ M.Faults c h)
    (hs : (sys M sem E).step (D, Cfg.one T t (Tree.thrF c) (h, τ) o, q) u') :
    (∃ (B : Finset 𝔸) (c' : Tree S.R X) (h' : W),
      u'.2 = (Cfg.one T t (Tree.thrF c') (h', τ) o, q) ∧ M.Step c h B c' h' ∧ Disjoint B D) ∨
    ∃ x, c = Tree.ret x ∧ u' = (D, Cfg.done T t x (h, τ) o, q) :=
  Proofs.SC.Pool.estep_thrF hW hL hK hnf hs

variable {D₁ : Finset 𝔸} {c₀ : Tree S.R X} {p : Part 𝔸 W Fml} {q : E.Q}

theorem sreach_thrF (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a)
    (hK : Start E D₁ T t p o q) (hc₀ : Supports (↑D₁ : Set 𝔸) c₀) (hnf : ¬ M.Faults c₀ p.1)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).SReach (D₁, Cfg.one T t (Tree.thrF c₀) p o, q) u') :
    (∃ (c : Tree S.R X) (h : W), u'.2 = (Cfg.one T t (Tree.thrF c) (h, p.2) o, q) ∧
      Machine.Along M D₁ c₀ p.1 c h) ∨
    ∃ (x : X) (h : W), u'.2 = (Cfg.done T t x (h, p.2) o, q) ∧
      ∃ B, M.Exits c₀ p.1 B x h ∧ Disjoint B D₁ :=
  Proofs.SC.Pool.sreach_thrF hW hL hK hc₀ hnf hr

theorem reach_thrF (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a)
    (hK : Start E D₁ T t p o q) (hc₀ : Supports (↑D₁ : Set 𝔸) c₀) (hnf : ¬ M.Faults c₀ p.1)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (sys M sem E).Reach (D₁, Cfg.one T t (Tree.thrF c₀) p o, q) u') :
    (∃ (T' : Tbl 𝔸 W Fml) (c : Tree S.R X) (h : W),
      u'.2.1 = Cfg.one T' t (Tree.thrF c) (h, p.2) o ∧ Machine.Along M D₁ c₀ p.1 c h) ∨
    ∃ B x h, M.Exits c₀ p.1 B x h :=
  Proofs.SC.Pool.reach_thrF hW hL hK hc₀ hnf hr

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem good_thrF (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, M.LocalAct a)
    (hnb : ∀ a w, M.step a w ≠ some ∅) (hc₀ : Supports (↑D₁ : Set 𝔸) c₀)
    (hF : Fits sem (Cfg.one T t (Tree.thrF c₀) p o) (E.part q)) (hnf : ¬ M.Faults c₀ p.1)
    (hnd : ¬ M.Diverges c₀ p.1) :
    M.SafeDTotRev True sem (fun _ => 0) (fun _ _ => Set.univ) (fun _ _ => ∅) D₁ (Tree.thrF c₀) p ⊤ ∅ ∧
      GoodRev M sem D₁ (Cfg.one T t (Tree.thrF c₀) p o) (E.part q) :=
  Proofs.SC.Pool.good_thrF hW hL hnb hc₀ hF hnf hnd

theorem runsFirst_thrF (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Start E D₁ T t p o q) (hc₀ : Supports (↑D₁ : Set 𝔸) c₀)
    (hF : Fits sem (Cfg.one T t (Tree.thrF c₀) p o) (E.part q)) (hnf : ¬ M.Faults c₀ p.1)
    (hnd : ¬ M.Diverges c₀ p.1) :
    RunsFirstNoAct M sem E t D₁ (Cfg.one T t (Tree.thrF c₀) p o) q (Tree.thrF c₀) Tree.ret :=
  Proofs.SC.Pool.runsFirst_thrF hW hE hI hL hnb hsem hK hc₀ hF hnf hnd

theorem ShLe.ret_done {G D : Finset 𝔸} {y : X} {p' : Part 𝔸 W Fml} {q : E.Q}
    (hK : Known E D (Cfg.one T t (Tree.ret y) p' o : Cfg 𝔸 S W Fml X) q) :
    ShLeB387 M sem E G (D, Cfg.one T t (Tree.ret y) p' o, q) (D, Cfg.done T t y p' o, q) :=
  Proofs.SC.Pool.ShLe.ret_done hK

end Thr

/-- Lift determinacy on the heap component to replay of the embedded base tree. -/
theorem DetThru.thrF (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c₀ : Tree S.R X} {p : Part 𝔸 W Fml}
    (hs : Supports (↑D : Set 𝔸) c₀) (hd : M.Det c₀ {p.1}) :
    DetThru M sem D (Tree.thrF c₀) p :=
  Proofs.SC.Pool.DetThru.thrF hW hE hI hL hnb hsem hs hd

end SC.Pool

end SSA.V54a6cc9d
