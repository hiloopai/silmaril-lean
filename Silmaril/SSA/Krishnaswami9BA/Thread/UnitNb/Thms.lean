module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitNb.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Thread.UnitNb

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/UnitNb.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/projects/ssa-krishnaswami-9ba.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- At a thread node: the generator has `nb`, and the clause of the node holds. -/
theorem NbMid.at_node {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {s : Finset 𝔸}
    (h : NbMid M sem Sp D (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p)
    (hs : Supports (↑s : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ)) :
    ∃ D₀, D₀ ⊆ D ∧ thrGen (S := S) .nb (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) p ∧
      M.SafeDFRev sem (NbRel M sem) (fun _ => Set.univ) Sp D₀
        (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p :=
  NbMid.proof_at_node h hs

/-- A step of the thread in its segment keeps it. -/
theorem NbMid.step {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {g w w' h' : W}
    {B : Finset 𝔸} {b : S.Ret k}
    (h : NbMid M sem Sp D (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ) p)
    (hj : Join p.1 g w) (hact : M.ActStep ⟨k, v⟩ w B b w') (hd : Disjoint B D)
    (hj' : Join h' g w') :
    NbMid M sem Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2) :=
  NbMid.proof_step h hj hact hd hj'

/-! ## A step of a pool -/

section Step

variable {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}

/-- After a step of the thread `t`: the thread `t`, if it is still there, was inside its segment and
still has `NbMid`, or is at the start of a segment; and the thread that the step makes is at the
start of a segment. -/
theorem Step.nb_class (hG : GoodRev M sem D σ g)
    (hmid : ∀ c p, σ.pool.val t = some (c, p) → NbMid M sem (σ.stopPost sem t) D c p)
    (hpD : σ.pool.dom ⊆ D) (h : Step M sem σ g t B N σ') (hd : Disjoint B D) {s : 𝔸}
    (hs : σ'.pool.val s = some (c, p)) (hst : s = t ∨ s ∈ B) :
    (s = t ∧ ¬ σ.AtEnd t ∧ NbMid M sem (σ'.stopPost sem s) (D ∪ N) c p) ∨
      NbFresh M sem (σ'.stopPost sem s) (D ∪ N) c p :=
  Step.proof_nb_class hG hmid hpD h hd hs hst

end Step

/-! ## The invariant of a run -/

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Cfg.stopPost_congr {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} (h : σ'.tok.val t = σ.tok.val t) :
    σ'.stopPost sem t = σ.stopPost sem t :=
  Cfg.proof_stopPost_congr h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem Cfg.atEnd_congr {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} (h : σ'.pool.val t = σ.pool.val t) :
    σ'.AtEnd t ↔ σ.AtEnd t :=
  Cfg.proof_atEnd_congr h

section Inv

variable {E : Env 𝔸 W Fml X}

variable {s₀ s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

/-- At the start: the pool is good, and each thread is at the start of a segment or has `NbMid` at
an end. -/
theorem NbInv.start (hG : GoodRev M sem s.1 s.2.1 (E.part s.2.2)) (hids : s.2.1.pool.dom ⊆ s.1)
    (hmid : ∀ t c p, s.2.1.pool.val t = some (c, p) →
      NbMid M sem (s.2.1.stopPost sem t) s.1 c p)
    (hΨ : ∀ t c p, s.2.1.pool.val t = some (c, p) → ¬ s.2.1.AtEnd t →
      M.psiNb (Tree.End 𝔸 Fml S X) s.1 (Tree.cut c) p.1) : NbInv M sem E s s :=
  NbInv.proof_start hG hids hmid hΨ

/-- **The invariant is kept by a step and by a move.** -/
theorem NbInv.tr (hI : NbInv M sem E s₀ s) (hr : (sys M sem E).Reach s₀ s)
    (ht : (sys M sem E).tr s s') : NbInv M sem E s₀ s' :=
  NbInv.proof_tr hI hr ht

/-- **The invariant holds along a run.** -/
theorem NbInv.reach (hI : NbInv M sem E s₀ s₀) (hr : (sys M sem E).Reach s₀ s) :
    NbInv M sem E s₀ s :=
  NbInv.proof_reach hI hr

end Inv

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem Cfg.mem_mids {σ : Cfg 𝔸 S W Fml X} {v : 𝔸} :
    v ∈ σ.mids ↔ v ∈ σ.pool.dom ∧ ¬ σ.AtEnd v :=
  Cfg.proof_mem_mids

section Replace

variable {E : Env 𝔸 W Fml X}

/-- A step or a move of a pool of the one thread `t`, not at an end of its first segment, is one
in which `t` stays in its first segment. -/
theorem tr_seg {t : 𝔸} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).tr u u')
    (h1 : u.2.1.pool.dom = {t}) (hne : ¬ u.2.1.AtEnd t) :
    (segSys M sem E t).tr u u' ∧ u'.2.1.pool.dom = {t} :=
  proof_tr_seg h h1 hne

/-- **A run of a good pool in which `u` stays in its first segment is a run of the pool of `u`
alone, beside the other threads and `E`, in which `u` stays in its first segment.** -/
theorem InSeg.split (hW : NomSepAlg.W1 𝔸 W) {u : 𝔸}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : InSeg M sem E u s s') (hJ : JRel sem E s v) (hD : s.1 = v.1)
    (hG : GoodRev M sem s.1 s.2.1 (E.part s.2.2)) (h1 : v.2.1.pool.dom = {u}) :
    ∃ v', (segSys M sem (E.beside M sem fun _ => False) u).Reach v v' ∧ JRel sem E s' v' ∧
      s'.1 = v'.1 ∧ GoodRev M sem s'.1 s'.2.1 (E.part s'.2.2) ∧ v'.2.1.pool.dom = {u} :=
  InSeg.proof_split hW h hJ hD hG h1

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **One thread, run again.**  In a pool that is good, with its names known, the thread `u` is at
the start of a segment that has `Ψ_nb`.  A run comes to a state of `E` with `u` still inside that
segment.  Then some run comes to the same state of `E` with the other threads as they are and `u`
at an end of the segment, so with one thread less inside a segment; or some run diverges at that
state of `E`. -/
theorem replace_thread (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q} {u : 𝔸}
    (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q)) (hu : σ.pool.val u = some (c, p))
    (hΨ : M.psiNb (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1)
    (hseg : InSeg M sem E u (D, σ, q) (D', σ', q')) (hne : ¬ σ'.AtEnd u)
    (hu' : u ∈ σ'.pool.dom) :
    (∃ D'' σ'', (sys M sem E).Reach (D, σ, q) (D'', σ'', q') ∧ σ''.mids ⊂ σ'.mids) ∨
      DivAt M sem E D σ q q' :=
  proof_replace_thread hW hM hE hI hsem hK hG hu hΨ hseg hne hu'

end Replace

/-! ## Every thread at an end of its segment -/

section Ends

variable {E : Env 𝔸 W Fml X} {s₀ s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

/-- With no thread inside a segment, the state is a start. -/
theorem NbInv.restart (hI : NbInv M sem E s₀ s) (h0 : s.2.1.mids = ∅) : NbInv M sem E s s :=
  NbInv.proof_restart hI h0

/-- After a step from a state with no thread inside a segment, the state is a start: the threads
that the step has changed are at the start of a segment. -/
theorem NbInv.start_step (hI : NbInv M sem E s s) (h0 : s.2.1.mids = ∅)
    (hs : (sys M sem E).step s s') : NbInv M sem E s' s' :=
  NbInv.proof_start_step hI h0 hs

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **Every thread at an end.**  From a start whose names are known, where a run comes to a state
of `E`, some run comes to that state of `E` with every thread at an end of its first segment, or
some run diverges there. -/
theorem all_ends (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK₀ : Known E s₀.1 s₀.2.1 s₀.2.2) (hI₀ : NbInv M sem E s₀ s₀)
    (hr : (sys M sem E).Reach s₀ s) :
    (∃ s', (sys M sem E).Reach s₀ s' ∧ s'.2.2 = s.2.2 ∧ s'.2.1.mids = ∅) ∨
      DivAt M sem E s₀.1 s₀.2.1 s₀.2.2 s.2.2 :=
  proof_all_ends hW hM hE hI hsem hK₀ hI₀ hr

end Ends

/-! ## A step of a thread at an end -/

section Progress

variable {E : Env 𝔸 W Fml X} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}

/-- **A thread at an end of its first segment takes a step**, in a good pool whose threads have
`NbMid`: a `ret`, a `stop`, or a thread node whose generator has `nb`, which does not wait. -/
theorem nb_progress (hG : GoodRev M sem D σ (E.part q))
    (hmid : ∀ t c p, σ.pool.val t = some (c, p) → NbMid M sem (σ.stopPost sem t) D c p) {t : 𝔸}
    (hend : σ.AtEnd t) : ∃ s', (sys M sem E).step (D, σ, q) s' :=
  proof_nb_progress hG hmid hend

end Progress

/-! ## From a pool with every thread at an end, with no move of the environment -/

section Still

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-- **Beside an environment with no move**, a start with its names known, in which every thread is
at an end of its first segment, comes by steps to a pool with no thread, or diverges.  If no run
ends, then from each state with every thread at an end some thread takes a step, the threads that
the step has changed run their first segments to an end or diverge (`all_ends`), and so on for
ever. -/
theorem ends_or_div (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnm : ∀ q B N l acc q', ¬ E.move q B N l acc q')
    {s : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hK : Known E s.1 s.2.1 s.2.2)
    (hI₀ : NbInv M sem E s s) (h0 : s.2.1.mids = ∅) :
    (∃ s', (sys M sem E).SReach s s' ∧ s'.2.1.pool.dom = ∅) ∨ (sys M sem E).Div s :=
  proof_ends_or_div hW hM hE hI hsem hnm hK hI₀ h0

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
/-- A step beside the environment that does not move, with the part of `E` at `q`, is a step beside
`E` at `q`. -/
theorem still_step {q : E.Q}
    {x x' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Env.still X (E.part q)).Q}
    (h : (sys M sem (Env.still X (E.part q))).step x x') :
    (sys M sem E).step (x.1, x.2.1, q) (x'.1, x'.2.1, q) :=
  proof_still_step h

end Still

/-! ## `nb` of the unit -/

section Unit

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

/-- **(c1), `nb`, from `π`-safety** (hiding.md 1.5).  A safe tree that is `nb`-safe, with `Ψ_nb` for
its segments and the generators of `nb` at its thread nodes, has `nb` of the unit: beside every
environment that its pool fits, where a run comes to a state of the environment, some run ends
there with no thread, or diverges there.  The tree may fork, detach, make, release and destroy:
no thread node with `nb` waits. -/
theorem NbU.of_piSafe (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hπ : M.PiSafeRev sem M.psiNb (thrGen .nb) Q Sp D c p) : NbU M sem Sp D c p :=
  NbU.proof_of_piSafe hW hE hI hP hsem hs hπ

end Unit

end Pool

end SSA
