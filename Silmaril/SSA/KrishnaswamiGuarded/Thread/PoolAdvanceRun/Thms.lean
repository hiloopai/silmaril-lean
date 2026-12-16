module

public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolAdvanceRun.Defs
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Thread.PoolAdvanceRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolAdvanceRun.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q]

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- **A part of a pool with the invariant has it, beside the other part, which does not run.**  A
run of the part is a run of the pool (`merge_sim`), and a fault of a thread of the part is a
fault of the pool. -/
theorem beside_split_sound (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hJ : JRel sem E u v) (hG : Sound M sem E u) : Sound M sem (E.idle S sem) v :=
  proof_beside_split_sound hW hP hJ hG

/-- **A pool, as one of its threads beside the others.**  The others have the table; the thread
has its run token. -/
theorem adv_start_via_sound
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hK : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hs : σ.pool.val s = some (c, p)) :
    ∃ (σ₁ σ₂ : Cfg 𝔸 S W Fml X) (g₁ : Part 𝔸 W Fml), Split σ σ₁ σ₂ ∧
      σ₂.pool.val s = some (c, p) ∧ σ₁.pool.val s = none ∧ σ₁.tok.val s = none ∧
      (∀ a, σ₂.out.val a = none) ∧ (∀ a, a ∈ σ₂.pool.dom → a = s) ∧
      BigJoin (σ₂.part (E.part q)) σ₂.slots g₁ ∧ Known (E.idle S sem) D σ₁ (σ₂, g₁, q) ∧
      σ₂.pool.dom ∪ σ₂.out.dom ⊆ D ∧ supp g₁.1 ⊆ D :=
  proof_adv_start_via_sound hsem hK hfit hs

/-- The state of `E` after is that before, renamed. -/
theorem AdvFSound.state {D B₀ : Finset 𝔸} {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {b₀ : S.Ret k₀}
    {h' : W} {c' : Tree (thrSigF 𝔸 Fml S).R X} {σ₂ : Cfg 𝔸 S W Fml X}
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : AdvFSound M E sem D B₀ s k₀ v₀ b₀ h' c' σ₂ u v) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ v.2.2.2.2 = π • u.2.2.2.2 :=
  AdvFSound.proof_state h

/-- **The run in which the thread takes no step is a run after its step**, renamed. -/
theorem adv_sim_via_sound (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D B₀ : Finset 𝔸} (hN : E.Named D) {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {b₀ : S.Ret k₀}
    {h' : W} {c' : Tree (thrSigF 𝔸 Fml S).R X} (hL : M.LocalAct ⟨k₀, v₀⟩)
    {σ₂ : Cfg 𝔸 S W Fml X} (hout : ∀ a, σ₂.out.val a = none) :
    Sys.Sim (W3 M sem E).alone (W3 M sem E).alone (AdvFSound M E sem D B₀ s k₀ v₀ b₀ h' c' σ₂) :=
  proof_adv_sim_via_sound hW hE hP hsem hN hL hout

/-! ## The steps and moves before the step of the thread -/

/-- **A run of the others up to the step of the thread is a run after the step**, if the names
that the step makes are not known at the end of it. -/
theorem adv_prefix_via_sound (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hB : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N)
    {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {B₀ : Finset 𝔸} {b₀ : S.Ret k₀} {h' : W}
    {c' : Tree (thrSigF 𝔸 Fml S).R X} (hL : M.LocalAct ⟨k₀, v₀⟩)
    {v₀' s₁ w₀ : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hr : (W3 M sem E).alone.Reach v₀' s₁)
    (hK : Known (E.idle S sem) v₀'.1 v₀'.2.1 v₀'.2.2) (hG : Sound M sem (E.idle S sem) v₀')
    (hout : ∀ a, v₀'.2.2.1.out.val a = none)
    (hadv : AdvR M E s k₀ v₀ B₀ b₀ h' c' v₀' w₀) :
    Disjoint B₀ s₁.1 → ∃ w₁, (W3 M sem E).alone.Reach w₀ w₁ ∧ AdvR M E s k₀ v₀ B₀ b₀ h' c' s₁ w₁ :=
  proof_adv_prefix_via_sound hW hP hsem hB hL hr hK hG hout hadv

/-! ## The step, at the front -/

section Front

variable {D : Finset 𝔸} {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸} {k₀ : S.Kind}
  {v₀ : S.Arg k₀} {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p g₁ : Part 𝔸 W Fml}

/-- The step of the thread with an outcome whose names are not known: the step of the pool, the
pool after it as the thread beside the others, and the others with the thread after its
step. -/
theorem adv_setup_via_sound (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hsp : Split σ σ₁ σ₂)
    (hs₂ : σ₂.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hs₁ : σ₁.pool.val s = none)
    (hk₁ : σ₁.tok.val s = none) (hout₂ : ∀ a, σ₂.out.val a = none)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hg₁ : supp g₁.1 ⊆ D)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) {B₀ : Finset 𝔸} {b₀ : S.Ret k₀} {h' : W}
    (ho : M.LOut k₀ v₀ p.1 B₀ b₀ h') (hB : Disjoint B₀ D) :
    ∃ D' ga, SStep M sem E s (D, σ, q) (D', σ.setThr s (κ b₀) (h', p.2), q) ∧
      JRel sem E (D', σ.setThr s (κ b₀) (h', p.2), q)
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) ∧
      ∀ Dx, D ⊆ Dx → AdvR M E s k₀ v₀ B₀ b₀ h' (κ b₀) (Dx, σ₁, (σ₂, g₁, q))
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) :=
  proof_adv_setup_via_sound hW hI hsem hL hK hG hs hsp hs₂ hs₁ hk₁ hout₂ hside hg₁ hids ho hB

/-- **The run has a first step of the thread.**  The thread takes the step at the front, with
the same outcome, and the run comes to the state after the step. -/
theorem advance_first_via_sound (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hsp : Split σ σ₁ σ₂)
    (hs₂ : σ₂.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hs₁ : σ₁.pool.val s = none)
    (hk₁ : σ₁.tok.val s = none) (hout₂ : ∀ a, σ₂.out.val a = none)
    (hdom₂ : ∀ a, a ∈ σ₂.pool.dom → a = s)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hg₁ : supp g₁.1 ⊆ D)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D)
    (hK₁ : Known (E.idle S sem) D σ₁ (σ₂, g₁, q))
    (hG₁ : Sound M sem (E.idle S sem) (D, σ₁, (σ₂, g₁, q)))
    {s₁ s₂ : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hr : (W3 M sem E).alone.Reach (D, σ₁, (σ₂, g₁, q)) s₁) (hb : (W3 M sem E).b s₁ s₂) :
    ∃ u' u₂, SStep M sem E s (D, σ, q) u' ∧ (sys M sem E).Reach u' u₂ ∧ JRel sem E u₂ s₂ :=
  proof_advance_first_via_sound hW hI hP hsem hL hK hG hs hsp hs₂ hs₁ hk₁ hout₂ hdom₂ hside hg₁ hids hK₁ hG₁ hr hb

/-- **The thread takes no step in the run.**  It takes its step with some outcome at the front,
and the run of the others is, renamed, a run after the step. -/
theorem advance_none_via_sound (hW : NomSepAlg.W1 𝔸 W) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hsp : Split σ σ₁ σ₂)
    (hs₂ : σ₂.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p)) (hs₁ : σ₁.pool.val s = none)
    (hk₁ : σ₁.tok.val s = none) (hout₂ : ∀ a, σ₂.out.val a = none)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hg₁ : supp g₁.1 ⊆ D)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D)
    (hK₁ : Known (E.idle S sem) D σ₁ (σ₂, g₁, q))
    (hG₁ : Sound M sem (E.idle S sem) (D, σ₁, (σ₂, g₁, q)))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅) :
    ∃ (B₀ : Finset 𝔸) (b₀ : S.Ret k₀) (h' : W) (D' : Finset 𝔸) (ga : Part 𝔸 W Fml),
      SStep M sem E s (D, σ, q) (D', σ.setThr s (κ b₀) (h', p.2), q) ∧
      JRel sem E (D', σ.setThr s (κ b₀) (h', p.2), q)
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) ∧
      AdvFSound M E sem D B₀ s k₀ v₀ b₀ h' (κ b₀) σ₂ (D, σ₁, (σ₂, g₁, q))
        (D', σ₁, (σ₂.setThr s (κ b₀) (h', p.2), ga, q)) :=
  proof_advance_none_via_sound hW hI hsem hL hK hG hs hsp hs₂ hs₁ hk₁ hout₂ hside hg₁ hids hK₁ hG₁ htot

end Front

/-! ## What a run shows, after the step -/

section Shows

variable {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {s : 𝔸} {k₀ : S.Kind}
  {v₀ : S.Arg k₀} {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k₀, v₀⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

/-- **What a finite run shows, after a step of a local thread.**  The thread `s` of a pool with the
invariant (`Sound`: none of its runs comes to a fault) is at an action that does not consult the frame and always has an outcome.  If a run of the pool
comes to a state in `Φ`, and diverges there if `d`, then after some step of `s` a run comes to a state
that is in `Φ` when renamed, and diverges there if `d`.  The renaming fixes the names known.  `Φ` is
of states with no thread, or of the states of the environment only; if the run is to diverge,
it is of the states of the environment only. -/
theorem advance_fin_sound (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅)
    {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {d : Bool}
    (hΦ : ∀ σ' q', Φ (σ', q') → σ'.pool.dom = ∅ ∨ ∀ σ'', Φ (σ'', q'))
    (hd : d = true → ∀ σ' σ'' q', Φ (σ', q') → Φ (σ'', q'))
    (h : (sys M sem E).Fin (fun w => Φ w.2) d (D, σ, q)) :
    ∃ u', SStep M sem E s (D, σ, q) u' ∧
      (sys M sem E).Fin (fun w => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • w.2)) d u' :=
  proof_advance_fin_sound hW hE hI hP hsem hL hK hG hs htot hΦ hd h

/-- **What a finite run shows, after a step of a local thread**, for a good pool. -/
theorem advance_fin_via_sound (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅)
    {Φ : Cfg 𝔸 S W Fml X × E.Q → Prop} {d : Bool}
    (hΦ : ∀ σ' q', Φ (σ', q') → σ'.pool.dom = ∅ ∨ ∀ σ'', Φ (σ'', q'))
    (hd : d = true → ∀ σ' σ'' q', Φ (σ', q') → Φ (σ'', q'))
    (h : (sys M sem E).Fin (fun w => Φ w.2) d (D, σ, q)) :
    ∃ u', SStep M sem E s (D, σ, q) u' ∧
      (sys M sem E).Fin (fun w => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • w.2)) d u' :=
  advance_fin_sound hW hE hI hP hsem hL hK (GoodRev.sound (u := (D, σ, q)) hG) hs htot hΦ hd h

/-- **An infinite run, after a step of a local thread.**  If the pool, which has the invariant, has
an infinite run, it has one after some step of `s`. -/
theorem advance_inf_sound (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅)
    (h : (sys M sem E).Inf (D, σ, q)) :
    ∃ u', SStep M sem E s (D, σ, q) u' ∧ (sys M sem E).Inf u' :=
  proof_advance_inf_sound hW hE hI hP hsem hL hK hG hs htot h

/-- **An infinite run, after a step of a local thread**, for a good pool. -/
theorem advance_inf_via_sound (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hL : M.LocalAct ⟨k₀, v₀⟩) (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q))
    (hs : σ.pool.val s = some (Tree.node ⟨.inl k₀, v₀⟩ κ, p))
    (htot : ∀ g w, Join p.1 g w → M.step ⟨k₀, v₀⟩ w ≠ some ∅)
    (h : (sys M sem E).Inf (D, σ, q)) :
    ∃ u', SStep M sem E s (D, σ, q) u' ∧ (sys M sem E).Inf u' :=
  advance_inf_sound hW hE hI hP hsem hL hK (GoodRev.sound (u := (D, σ, q)) hG) hs htot h

end Shows

end Pool

end SSA
