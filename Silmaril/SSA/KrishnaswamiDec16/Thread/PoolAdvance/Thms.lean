module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAdvance.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolAdvance

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolAdvance.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W)

variable {M}

/-- **The outcome of a local action is its outcome beside every frame** whose names are off the
names that the step makes. -/
theorem LOut.move (hW : NomSepAlg.W1 𝔸 W) {k : S.Kind} {v : S.Arg k} {h h' : W}
    {B : Finset 𝔸} {b : S.Ret k} (hL : M.LocalAct ⟨k, v⟩) (ho : M.LOut k v h B b h')
    {g₂ w₂ : W} (hj : Join h g₂ w₂) (hd : Disjoint B (supp g₂)) :
    ∃ w₂', Join h' g₂ w₂' ∧ M.ActStep ⟨k, v⟩ w₂ B b w₂' :=
  LOut.proof_move hW hL ho hj hd

end Machine

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem Keeps.join {B : Finset 𝔸} {g ga f x : Part 𝔸 W Fml} (hk : Keeps B g ga)
    (hj : Join g f x) (hB : Disjoint B (supp f.1)) :
    ∃ xa : Part 𝔸 W Fml, Join ga f xa ∧ xa.2 = x.2 :=
  Keeps.proof_join hk hj hB

/-- The product of a set of slots that has the environment: the part of the environment, and
the product of the others, which does not depend on it. -/
theorem Cfg.env_swap {σ : Cfg 𝔸 S W Fml X} {g e : Part 𝔸 W Fml} {s : Finset (Slot 𝔸)}
    (hs : Slot.env ∈ s) (h : BigJoin (σ.part g) s e) :
    ∃ Re, Join g Re e ∧ ∀ g' e', Join g' Re e' → BigJoin (σ.part g') s e' :=
  Cfg.proof_env_swap hs h

/-- **A pool that fits `g` fits a part in its place**, if the names `B` are not names of the
whole.  The whole has the same tokens. -/
theorem FitsAt.keeps (hW : NomSepAlg.W1 𝔸 W) {σ : Cfg 𝔸 S W Fml X} {g ga z : Part 𝔸 W Fml}
    {B H : Finset 𝔸} (hk : Keeps B g ga) (hsup : supp ga.1 ⊆ supp g.1 ∪ H)
    (hF : FitsAt sem σ g z) (hB : Disjoint B (supp z.1)) :
    ∃ za, FitsAt sem σ ga za ∧ za.2 = z.2 ∧ supp za.1 ⊆ supp z.1 ∪ H :=
  FitsAt.proof_keeps hW hk hsup hF hB

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [Nominal 𝔸 X] in
/-- The part of a thread after its step, with the rest `R`, is in the place of the part before with
`R`, if the names that the step makes are not names of `R`. -/
theorem _root_.SSA.Machine.LOut.keeps (hW : NomSepAlg.W1 𝔸 W) {k : S.Kind} {v : S.Arg k}
    {p R g ga : Part 𝔸 W Fml} {h' : W} {B : Finset 𝔸} {b : S.Ret k} (hL : M.LocalAct ⟨k, v⟩)
    (ho : M.LOut k v p.1 B b h') (hj : Join p R g) (hja : Join ((h', p.2) : Part 𝔸 W Fml) R ga)
    (hB : Disjoint B (supp R.1)) :
    Keeps B g ga ∧ supp (𝔸 := 𝔸) ga.1 ⊆ supp g.1 ∪ supp h' :=
  _root_.SSA.Machine.LOut.proof_keeps hW hL ho hj hja hB

/-! ## A step beside a part in the place of another -/

omit [Nominal 𝔸 X] in
/-- **A step of a thread of the pool beside `g` is its step beside a part in the place of `g`**: the
same outcome, and the same pool after.  The names `B₀` are not names of the whole, before the
step or after it; the names that the step makes are not names of the new part; and a thread
at an action does not fault from its part alone. -/
theorem Step.keeps (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {σ σ' : Cfg 𝔸 S W Fml X}
    {g ga z : Part 𝔸 W Fml} {B₀ H : Finset 𝔸} {t : 𝔸} {B N : Finset 𝔸}
    (hk : Keeps B₀ g ga) (hsup : supp ga.1 ⊆ supp g.1 ∪ H)
    (h : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z) (hB₀ : Disjoint B₀ (supp z.1))
    (hB₀' : ∀ z', BigJoin (σ'.part g) σ'.slots z' → Disjoint B₀ (supp z'.1))
    (hsafe : ∀ (k : S.Kind) (v : S.Arg k) κ p,
      σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) →
        M.step ⟨k, v⟩ p.1 ≠ none ∧ Disjoint B (supp v))
    (hBz : Disjoint B (supp z.1)) (hBH : Disjoint B H) :
    ∃ Na, Step M sem σ ga t B Na σ' ∧ Na ⊆ N ∪ supp z.1 ∪ H :=
  Step.proof_keeps hW hP hk hsup h hF hB₀ hB₀' hsafe hBz hBH

/-! ## The thread after its step, beside the others -/

omit [Nominal 𝔸 X] in
/-- The product of the pool `σ₂` with the part of `E`, after the step of its thread, is in the
place of the product before. -/
theorem side_keeps (hW : NomSepAlg.W1 𝔸 W) {k₀ : S.Kind} {v₀ : S.Arg k₀} {B₀ : Finset 𝔸}
    {b₀ : S.Ret k₀} {h' : W} (hL : M.LocalAct ⟨k₀, v₀⟩) {σ₂ : Cfg 𝔸 S W Fml X} {s : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p g g₁ ga : Part 𝔸 W Fml}
    (hs₂ : σ₂.pool.val s = some (c, p)) (hside : BigJoin (σ₂.part g) σ₂.slots g₁)
    (hside' : BigJoin ((σ₂.setThr s c' (h', p.2)).part g) (σ₂.setThr s c' (h', p.2)).slots ga)
    (ho : M.LOut k₀ v₀ p.1 B₀ b₀ h') (hB : Disjoint B₀ (supp g₁.1)) :
    Keeps B₀ g₁ ga ∧ supp (𝔸 := 𝔸) ga.1 ⊆ supp g₁.1 ∪ supp h' :=
  proof_side_keeps hW hL hs₂ hside hside' ho hB

omit [Nominal 𝔸 X] in
/-- The product of the pool `σ₂` with the part `g`, after the step of its thread, is defined, if the
names that the step makes are not names of the product before. -/
theorem side_adv (hW : NomSepAlg.W1 𝔸 W) {k₀ : S.Kind} {v₀ : S.Arg k₀} {B₀ : Finset 𝔸}
    {b₀ : S.Ret k₀} {h' : W} (hL : M.LocalAct ⟨k₀, v₀⟩) {σ₂ : Cfg 𝔸 S W Fml X} {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (c' : Tree (thrSigF 𝔸 Fml S).R X) {p g g₁ : Part 𝔸 W Fml}
    (hs₂ : σ₂.pool.val s = some (c, p)) (hside : BigJoin (σ₂.part g) σ₂.slots g₁)
    (ho : M.LOut k₀ v₀ p.1 B₀ b₀ h') (hB : Disjoint B₀ (supp g₁.1)) :
    ∃ w₂ : W, BigJoin ((σ₂.setThr s c' (h', p.2)).part g) (σ₂.setThr s c' (h', p.2)).slots
      ((w₂, g₁.2) : Part 𝔸 W Fml) :=
  proof_side_adv hW hL c' hs₂ hside ho hB

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The names of the part of the environment are names of the whole. -/
theorem FitsAt.supp_env (hW : NomSepAlg.W1 𝔸 W) {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) : supp (𝔸 := 𝔸) g.1 ⊆ supp z.1 :=
  FitsAt.proof_supp_env hW hF

omit [Infinite 𝔸] in
theorem names_sub {D Da N Na Z Za H B₀ : Finset 𝔸} (hDa : Da ⊆ D ∪ B₀)
    (hNa : Na ⊆ N ∪ Z ∪ H) (hza : Za ⊆ Z ∪ H) (hh : H ⊆ D ∪ B₀) :
    Da ∪ Na ∪ Za ⊆ D ∪ N ∪ Z ∪ B₀ :=
  proof_names_sub hDa hNa hza hh

omit [Infinite 𝔸] in
theorem names_disj {B D Da Z Za H B₀ : Finset 𝔸} (hDa : Da ⊆ D ∪ B₀) (hza : Za ⊆ Z ∪ H)
    (hh : H ⊆ D ∪ B₀) (hd : Disjoint B (D ∪ Z)) (hB : Disjoint B B₀) :
    Disjoint B (Da ∪ Za) :=
  proof_names_disj hDa hza hh hd hB

variable {E : Env 𝔸 W Fml X} {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {B₀ : Finset 𝔸}
  {b₀ : S.Ret k₀} {h' : W} {c' : Tree (thrSigF 𝔸 Fml S).R X}
  {u u' v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}

/-- **A step of the other threads, beside the thread after its step.**  The names that the step
of the thread makes are not names of the whole, before or after, and are not among those that
the step of the others makes. -/
theorem AdvR.step (hW : NomSepAlg.W1 𝔸 W) (hL : M.LocalAct ⟨k₀, v₀⟩) (hP : ∀ a, M.PersAct a)
    (hR : AdvR M E s k₀ v₀ B₀ b₀ h' c' u v) (hG : GoodRev M sem u.1 u.2.1 u.2.2.2.1)
    (hoff : ∀ z, FitsAt sem u.2.1 u.2.2.2.1 z → Disjoint B₀ (supp z.1))
    (hoff' : ∀ z, FitsAt sem u'.2.1 u'.2.2.2.1 z → Disjoint B₀ (supp z.1))
    (hfr : ∀ B, Disjoint B u.1 → B ⊆ u'.1 → Disjoint B B₀)
    (hs : (W3 M sem E).a u u') :
    ∃ v', (W3 M sem E).a v v' ∧ AdvR M E s k₀ v₀ B₀ b₀ h' c' u' v' :=
  AdvR.proof_step hW hL hP hR hG hoff hoff' hfr hs

omit [Nominal 𝔸 X] in
/-- **A move of the environment, beside the thread after its step.** -/
theorem AdvR.move (hW : NomSepAlg.W1 𝔸 W) (hL : M.LocalAct ⟨k₀, v₀⟩)
    (hB : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N)
    (hR : AdvR M E s k₀ v₀ B₀ b₀ h' c' u v)
    (hoff : ∀ z, FitsAt sem u.2.1 u.2.2.2.1 z → Disjoint B₀ (supp z.1))
    (hoff' : ∀ z, FitsAt sem u'.2.1 u'.2.2.2.1 z → Disjoint B₀ (supp z.1))
    (hfr : ∀ B, Disjoint B u.1 → B ⊆ u'.1 → Disjoint B B₀) {acc : Bool}
    (hm : (W3 M sem E).m u acc u') :
    ∃ v', (W3 M sem E).m v acc v' ∧ AdvR M E s k₀ v₀ B₀ b₀ h' c' u' v' :=
  AdvR.proof_move hW hL hB hR hoff hoff' hfr hm

end Pool

end SSA
