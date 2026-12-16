module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Thread.UnitPred

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/UnitPred.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {Fml : Type u} {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Fml] [Nominal 𝔸 X]

theorem funSupports_unEnd (s : Set 𝔸) :
    FunSupports s (unEnd : Tree.End 𝔸 Fml S X → Tree S.R X) :=
  proof_funSupports_unEnd s

theorem supports_exits {s : Set 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} (h : Supports s c) :
    Supports s (exits c) :=
  proof_supports_exits h

theorem exits_bot : exits (⊥ : Tree (thrSigF 𝔸 Fml S).R X) = ⊥ :=
  proof_exits_bot

theorem exits_ret (x : X) : exits (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) = Tree.ret x :=
  proof_exits_ret x

theorem exits_node (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X) :
    exits (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) =
      Tree.node (⟨k, v⟩ : S.Act) fun b => exits (κ b) :=
  proof_exits_node k v κ

theorem thrF_exits_node (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSigF 𝔸 Fml S).R X) :
    (Tree.thrF (exits (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)) :
        Tree (thrSigF 𝔸 Fml S).R X) =
      Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) fun b => Tree.thrF (exits (κ b)) :=
  proof_thrF_exits_node k v κ

end Tree

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-! ## `≃` keeps each -/

theorem RoU.of_equivS (h : EquivSRev M sem Sp D c c' p) (hr : RoU M sem Sp D c p) :
    RoU M sem Sp D c' p :=
  RoU.proof_of_equivS h hr

/-- **`≃` keeps `ro` of the unit.** -/
theorem EquivSRev.roU_iff (h : EquivSRev M sem Sp D c c' p) :
    RoU M sem Sp D c p ↔ RoU M sem Sp D c' p :=
  EquivSRev.proof_roU_iff h

theorem DetU.of_equivS (h : EquivSRev M sem Sp D c c' p) (hd : DetU M sem Sp D c p) :
    DetU M sem Sp D c' p :=
  DetU.proof_of_equivS h hd

/-- **`≃` keeps `det` of the unit.** -/
theorem EquivSRev.detU_iff (h : EquivSRev M sem Sp D c c' p) :
    DetU M sem Sp D c p ↔ DetU M sem Sp D c' p :=
  EquivSRev.proof_detU_iff h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- `nb` of the unit is read on what the pool shows: it goes to a tree whose pool shows the
same.  Nothing is asked to be safe. -/
theorem NbU.of_shows (h : ShowsLeS M sem Sp D c' c p) (h' : ShowsLeS M sem Sp D c c' p)
    (hn : NbU M sem Sp D c p) : NbU M sem Sp D c' p :=
  NbU.proof_of_shows h h' hn

/-- **`≃` keeps `nb` of the unit.** -/
theorem EquivSRev.nbU_iff (h : EquivSRev M sem Sp D c c' p) :
    NbU M sem Sp D c p ↔ NbU M sem Sp D c' p :=
  EquivSRev.proof_nbU_iff h

/-! ## `ro`: a tree whose first segment is read-only -/

/-- **(c1), `ro`.**  A safe tree whose first segment is read-only, with each end an exit, has `ro`
of
the unit: its pool shows what the pool of one `ret x` shows, or what the pool of `⊥` shows. -/
theorem RoU.of_roSeg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hp : supp p.1 ⊆ D) (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hro : M.RoSeg D c p.1) : RoU M sem Sp D c p :=
  RoU.proof_of_roSeg hW hE hI hP hsem hp hs hro

/-! ## `det`: a tree whose first segment has `Ψ_det` and only exits -/

/-- A safe tree whose first segment has only exits: its first segment, as a thread tree, is
safe. -/
theorem safeD_thrF_exits (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (he : M.EndsIn (fun _ => Set.univ) D c p.1) :
    M.SafeDRev sem (fun _ => Set.univ) Sp D (Tree.thrF (Tree.exits c)) p :=
  proof_safeD_thrF_exits hs he

/-- **(c1), `det`.**  A safe tree whose first segment has `Ψ_det`, with each end an exit, has `det`
of the unit: its pool shows what the pool of its first segment shows, and the first segment is a
tree of the model with `Ψ_det`. -/
theorem DetU.of_ends (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hp : supp p.1 ⊆ D) (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hΨ : M.psiDet (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1)
    (he : M.EndsIn (fun _ => Set.univ) D c p.1) : DetU M sem Sp D c p :=
  DetU.proof_of_ends hW hE hI hP hsem hp hs hΨ he

/-! ## `nb`: `ret x` and `⊥` -/

section Nb

variable {E : Env 𝔸 W Fml X}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A thread at `⊥` stays there, at a step of the pool. -/
theorem Step.keeps_bot {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s t : 𝔸} {B N : Finset 𝔸}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ')
    (ht : σ.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p)) :
    σ'.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p) :=
  Step.proof_keeps_bot h ht

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A thread at `⊥` stays there, in a run beside an environment. -/
theorem reach_keeps_bot {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {t : 𝔸} {p : Part 𝔸 W Fml}
    (h : (sys M sem E).Reach u u')
    (ht : u.2.1.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p)) :
    u'.2.1.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p) :=
  proof_reach_keeps_bot h ht

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- **`⊥` has `nb` of the unit**: every run to a state of the environment has the thread at `⊥`
there. -/
theorem nbU_bot (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    NbU M sem Sp D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p :=
  proof_nbU_bot Sp D p

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A pool that fits and whose one thread is at `ret x`, or that has no thread, stays so in a run
beside an environment. -/
theorem reach_ret {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {t : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    (h : (sys M sem E).Reach u u') (hF : Fits sem u.2.1 (E.part u.2.2))
    (ht : u.2.1.pool.dom = ∅ ∨ u.2.1.pool = FMap.single t (Tree.ret x, p)) :
    Fits sem u'.2.1 (E.part u'.2.2) ∧
      (u'.2.1.pool.dom = ∅ ∨ u'.2.1.pool = FMap.single t (Tree.ret x, p)) :=
  proof_reach_ret h hF ht

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- **`ret x` has `nb` of the unit**: a run to a state of the environment has returned, or
returns there. -/
theorem nbU_ret (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸) (x : X)
    (p : Part 𝔸 W Fml) : NbU M sem Sp D (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p :=
  proof_nbU_ret Sp D x p

/-- **A unit with `ro` has `nb`.** -/
theorem RoU.nbU (h : RoU M sem Sp D c p) : NbU M sem Sp D c p := by
  rcases h with ⟨x, hx⟩ | h0
  · exact (EquivSRev.nbU_iff hx).2 (nbU_ret Sp D x p)
  · exact (EquivSRev.nbU_iff h0).2 (nbU_bot Sp D p)

end Nb

section ByPred

/-- **`≃` keeps the predicates of a unit** (hiding.md (d)). -/
theorem EquivSRev.unitP_iff (h : EquivSRev M sem Sp D c c' p) (π : Pred) :
    UnitP M sem Sp π D c p ↔ UnitP M sem Sp π D c' p :=
  EquivSRev.proof_unitP_iff h π

end ByPred

end Pool

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- Each end of the first segment of a `π`-safe tree that does not stop its thread is an exit, if
no thread generator but `stop` has `π`. -/
theorem PiSafeRev.ends_exits {Ψ : M.SegPred}
    {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hs : M.PiSafeRev sem Ψ gen Q (fun _ => ∅) D c p)
    (hgen : ∀ (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) (p : Part 𝔸 W Fml),
      gen ⟨.inr k, v⟩ p → k = .stop) :
    M.EndsIn (fun _ => Set.univ) D c p.1 :=
  PiSafeRev.proof_ends_exits hs hgen

end Machine

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **(c1), `ro`, from `π`-safety.**  A safe tree that is `ro`-safe with `Ψ_ro`, does not stop its
thread, and whose ends are at the state of the entry, has `ro` of the unit. -/
theorem RoU.of_piSafe (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (hp : supp p.1 ⊆ D)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hπ : M.PiSafeRev sem M.psiRo (thrGen .ro) Q (fun _ => ∅) D c p) :
    RoU M sem (fun _ => ∅) D c p :=
  RoU.proof_of_piSafe hW hE hI hP hsem hp hs hπ

/-- **(c1), `det`, from `π`-safety.**  A safe tree that is `det`-safe with `Ψ_det` and does not stop
its thread has `det` of the unit. -/
theorem DetU.of_piSafe (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} (hp : supp p.1 ⊆ D)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (hπ : M.PiSafeRev sem M.psiDet (thrGen .det) Q (fun _ => ∅) D c p) :
    DetU M sem (fun _ => ∅) D c p :=
  DetU.of_ends hW hE hI hP hsem hp hs hπ.unfold.seg
    (hπ.ends_exits fun _ _ _ hg => thrGen_det hg)

end Pool

end SSA
