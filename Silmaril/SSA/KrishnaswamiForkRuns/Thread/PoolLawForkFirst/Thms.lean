module

public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkFirst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkFirst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkFirst.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-scheduling.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X}

section Body

variable {a t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zd : Type u} {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {x : Tree (thrSigF 𝔸 Fml S).R Zd}
  {pp pp' pq ps : Part 𝔸 W Fml} {σ τ : Cfg 𝔸 S W Fml X} {g z' : Part 𝔸 W Fml}
  {ca : Tree (thrSigF 𝔸 Fml S).R X} {k k' : Zd → Tree (thrSigF 𝔸 Fml S).R X}

namespace Ve04d168e.SC.Pool

/-- A safe next action of the combined thread cannot join the hidden child. -/
theorem FJThr.not_join {ct : Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (x.bind k) ct ca pp pp' pq ps σ τ) (hF : FitsAt sem τ g z')
    {Rel : SafeRelD 𝔸 S W Fml X}
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDFRev sem Rel Qr Sp D₀ (x.bind k) ps) {b : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, b⟩ → Tree (thrSigF 𝔸 Fml S).R Zd}
    (hx : x = Tree.node ⟨.inr .join, b⟩ κ) : b ≠ a :=
  Proofs.FJThr.not_join h hF hsafe hx

/-- A safe next action of the combined thread cannot detach the hidden child. -/
theorem FJThr.not_detach {ct : Tree (thrSigF 𝔸 Fml S).R X}
    (h : FJThr a t Q (x.bind k) ct ca pp pp' pq ps σ τ) (hF : FitsAt sem τ g z')
    {Rel : SafeRelD 𝔸 S W Fml X}
    {Qr : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {D₀ : Finset 𝔸} (hsafe : M.SafeDFRev sem Rel Qr Sp D₀ (x.bind k) ps) {b : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, b⟩ → Tree (thrSigF 𝔸 Fml S).R Zd}
    (hx : x = Tree.node ⟨.inr .detach, b⟩ κ) : b ≠ a :=
  Proofs.FJThr.not_detach h hF hsafe hx

end Ve04d168e.SC.Pool

variable {B N : Finset 𝔸} {τ' : Cfg 𝔸 S W Fml X}

namespace Ve04d168e.SC.Pool

/-- Transfer a step other than the child's while the parent runs the body before joining. -/
theorem FJThr.step_down_body
    (h : FJThr a t Q (x.bind r) (x.bind fun v => joinN a (r v)) ca pp pp' pq ps σ τ)
    (hx : Tree.ChildStops x) {D' : Finset 𝔸} {Rel : SafeRelD 𝔸 S W Fml X}
    (hsafe : M.SafeDFRev sem Rel (fun _ => Set.univ) (fun _ => ∅) D' (x.bind r) ps)
    (hF : FitsAt sem τ g z') {s : 𝔸} (hs : Step M sem τ g s B N τ') (hsa : s ≠ a) (haB : a ∉ B)
    (hd : Disjoint B D') (hret : ∀ v, x = Tree.ret v → s ≠ t) :
    ∃ (σ' : Cfg 𝔸 S W Fml X) (z : Part 𝔸 W Fml) (x' : Tree (thrSigF 𝔸 Fml S).R Zd)
      (pp₁ pp₁' ps₁ : Part 𝔸 W Fml), FitsAt sem σ g z ∧ z.1 = z'.1 ∧ Step M sem σ g s B N σ' ∧
        FJThr a t Q (x'.bind r) (x'.bind fun v => joinN a (r v)) ca pp₁ pp₁' pq ps₁ σ' τ' ∧
        Tree.ChildStops x' :=
  Proofs.FJThr.step_down_body h hx hsafe hF hs hsa haB hd hret

end Ve04d168e.SC.Pool

end Body

section ChildRun

variable {a t : 𝔸} {Q : Fml} {pp pp' : Part 𝔸 W Fml} {ct : Tree (thrSigF 𝔸 Fml S).R X}
  {Zc : Type u} {k k' : Zc → Tree (thrSigF 𝔸 Fml S).R X}

namespace V4b3f8f5b.SC.Pool

/-- Replay the child's returning run in the sound combined pool. -/
theorem FJThr.trun_down_sound {x : Tree (thrSigF 𝔸 Fml S).R Zc}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zc} (h : TRun M sem E a k' x u y u') :
    ∀ {σ : Cfg 𝔸 S W Fml X} {D' : Finset 𝔸} {px ps : Part 𝔸 W Fml},
      FJThr a t Q (x.bind k) ct (x.bind k') pp pp' px ps σ u.2.1 → D' ⊆ u.1 →
      Sound M sem E (D', σ, u.2.2) →
      ∃ (D₁' : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X) (px₁ ps₁ : Part 𝔸 W Fml), D₁' ⊆ u'.1 ∧
        TRun M sem E t k x (D', σ, u.2.2) y (D₁', σ₁, u.2.2) ∧ u'.2.2 = u.2.2 ∧
        FJThr a t Q (k y) ct (k' y) pp pp' px₁ ps₁ σ₁ u'.2.1 :=
  Ve04d168e.SC.Pool.Proofs.FJThr.trun_down_sound h

/-- Replay a returning run as child steps when the split pool is sound and the id is fresh. -/
theorem FJThr.trun_up_sound {x : Tree (thrSigF 𝔸 Fml S).R Zc}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {y : Zc} (h : TRun M sem E t k x u y u') :
    ∀ {τ : Cfg 𝔸 S W Fml X} {Dτ : Finset 𝔸} {px ps : Part 𝔸 W Fml}, a ∉ u'.1 →
      FJThr a t Q (x.bind k) ct (x.bind k') pp pp' px ps u.2.1 τ → u.1 ⊆ Dτ →
      Dτ ⊆ insert a u.1 → Fits sem τ (E.part u.2.2) → Sound M sem E (Dτ, τ, u.2.2) →
      ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X) (px₁ ps₁ : Part 𝔸 W Fml), u'.1 ⊆ Dτ₁ ∧
        Dτ₁ ⊆ insert a u'.1 ∧ u'.2.2 = u.2.2 ∧
        (sys M sem E).Reach (Dτ, τ, u.2.2) (Dτ₁, τ₁, u.2.2) ∧
        FJThr a t Q (k y) ct (k' y) pp pp' px₁ ps₁ u'.2.1 τ₁ ∧ Fits sem τ₁ (E.part u.2.2) :=
  Ve04d168e.SC.Pool.Proofs.FJThr.trun_up_sound h

end V4b3f8f5b.SC.Pool

end ChildRun

section Sim

variable {t : 𝔸} {Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zd : Type u} {r : Zd → Tree (thrSigF 𝔸 Fml S).R X}

namespace Ve04d168e.SC.Pool

/-- Simulate the split pool against the serial parent body using the index of `FSRel`. -/
theorem fs_isim (hfr : ∀ q B N l acc q', E.move q B N l acc q' → l.made ⊆ B) :
    (sys M sem E).ISim (sys M sem E) (FSRel M sem E t Q κs r) :=
  Proofs.fs_isim hfr

/-- The observer states agree, and an empty source pool implies equality of configurations. -/
theorem FSRel.same {n : ℕ} {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FSRel M sem E t Q κs r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) :=
  Proofs.FSRel.same h

/-- Simulate the serial parent body against the split pool using the index of `BFRel`. -/
theorem bf_isim [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) :
    (sys M sem E).ISim (sys M sem E) (BFRel M sem E t Q κs r) :=
  Proofs.bf_isim hW

/-- The observer states agree, and an empty source pool implies equality of configurations. -/
theorem BFRel.same [MulAction (FinPerm 𝔸) E.Q] {n : ℕ}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : BFRel M sem E t Q κs r n u w) :
    w.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → w.2.1 = u.2.1) :=
  Proofs.BFRel.same h

end Ve04d168e.SC.Pool

end Sim

section Law

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {Zc Zd : Type u} {c : Tree (thrSigF 𝔸 Fml S).R Zc} {d : Tree (thrSigF 𝔸 Fml S).R Zd}
  {r : Zd → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

namespace Ve04d168e.SC.Pool

/-- Follow observer moves on both sides until a thread step establishes the supplied relation. -/
theorem oneLd_lead {α : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R X}
    {cR : Tree (thrSigF 𝔸 Fml S).R X} {D₀ : Finset 𝔸}
    {Sw : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (hstep : ∀ {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
      {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
      {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}, D' ⊆ D → D₀ ⊆ D' →
      Known E D (⟨T, FMap.single t (Tree.node α κ, p), tk, out, rest⟩ : Cfg 𝔸 S W Fml X) q →
      Sound M sem E (D, ⟨T, FMap.single t (Tree.node α κ, p), tk, out, rest⟩, q) →
      Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
        (D', ⟨T, FMap.single t (cR, p), tk, out, rest⟩, q) →
      (sys M sem E).step (D, ⟨T, FMap.single t (Tree.node α κ, p), tk, out, rest⟩, q) u' →
      Sw u' (D', ⟨T, FMap.single t (cR, p), tk, out, rest⟩, q)) :
    (sys M sem E).Lead (sys M sem E) (OneLd M sem E t (Tree.node α κ) cR p D₀) Sw :=
  Proofs.oneLd_lead hstep

/-- Schedule the child first and match each return with a serial state in `FSRel`. -/
theorem fork_first_runs [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D₀ c pc m O)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    (hV' : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q))
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D')
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : Sound M sem E
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩, q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩,
        q) u') :
    ∃ (b : 𝔸) (D₂ : Finset 𝔸) (τ : Cfg 𝔸 S W Fml X), u' = (D₂, τ, q) ∧ D ⊆ D₂ ∧
      RunsFirstNoAct M sem E b D₂ τ q c (fun _ => stopN κs) ∧
      ∀ (D₁ : Finset 𝔸) (y : Zc) (p' : Part 𝔸 W Fml),
        TRun M sem E b (fun _ => stopN κs) c (D₂, τ, q) y (D₁, τ.setThr b (stopN κs) p', q) →
        ∃ (D₁' : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X), D₁' ⊆ D₁ ∧
          (sys M sem E).Reach
            (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q)
            (D₁', σ₁, q) ∧
          FSRel M sem E t Q κs r 2 (D₁, τ.setThr b (stopN κs) p', q) (D₁, σ₁, q) :=
  Proofs.fork_first_runs hW hE hI hP hsem hd hloc htot hV' hD hD₀ hK hG hstep

/-- Transfer observations after the fork by running the local child before the parent. -/
theorem fork_first_switch [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ G : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D₀ c pc m O)
    {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : FMap 𝔸 Fml}
    {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    (hV' : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q))
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hD : D' ⊆ D) (hD₀ : D₀ ⊆ D') (hGD : G ⊆ D)
    (hK : Known E D (⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk,
      out, rest⟩ : Cfg 𝔸 S W Fml X) q)
    (hG : Sound M sem E
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩, q))
    (hstep : (sys M sem E).step
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r), p), tk, out, rest⟩,
        q) u') :
    ShLeB387 M sem E G u'
      (D', ⟨T, FMap.single t (Tree.bind c fun _ => Tree.bind d r, p), tk, out, rest⟩, q) :=
  Proofs.fork_first_switch hW hE hI hP hsem hd hloc htot hV' hD hD₀ hGD hK hG hstep

end Ve04d168e.SC.Pool

namespace V4b3f8f5b.SC.Pool

/-- Compare the fork with the child-first sequence at a singleton pool. -/
theorem PoolLe.fork_first
    [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₁ : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hD : D ⊆ D₁) {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hKL : Known E D₁ (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o) q)
    (hKR : Known E D₁ (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) q)
    (hGL : Sound M sem E
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o, q))
    (hVR : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D₁, Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o, q)) :
    PoolLe M sem E D₁ (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o)
      (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) q :=
  Ve04d168e.SC.Pool.Proofs.PoolLe.fork_first hW hE hI hP hsem hd hloc htot hD hKL hKR hGL hVR

end V4b3f8f5b.SC.Pool

namespace Ve04d168e.SC.Pool

/-- Compare the fork with the child-first sequence in the threadwise order. -/
theorem LeS.fork_first [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r))
      (Tree.bind c fun _ => Tree.bind d r) p :=
  Proofs.LeS.fork_first hW hE hI hP hsem hd hloc htot hs hs'

/-- Match returns of the serial prefix by forking and running the child to the join protocol. -/
theorem first_fork_runs [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    {D₁ : Finset 𝔸} {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hVL : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o, q))
    (hD : D ⊆ D₁)
    (hKL : Known E D₁ (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o) q)
    (hKR : Known E D₁ (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) q)
    (hSR : Sound M sem E (D₁, Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o, q)) :
    RunsFirstNoAct M sem E t D₁ (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) q c
        (fun _ => Tree.bind d r) ∧
      ∀ (D₂ : Finset 𝔸) (y : Zc) (p' : Part 𝔸 W Fml),
        TRun M sem E t (fun _ => Tree.bind d r) c
          (D₁, Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o, q) y
          (D₂, (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o).setThr t (Tree.bind d r) p', q) →
        ∃ (Dτ₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml X), D₂ ⊆ Dτ₁ ∧
          (sys M sem E).Reach
            (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o, q) (Dτ₁, τ₁, q) ∧
          BFRel M sem E t Q κs r 0
            (Dτ₁, (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o).setThr t (Tree.bind d r) p', q)
            (Dτ₁, τ₁, q) :=
  Proofs.first_fork_runs hW hE hI hP hsem hd hloc htot hVL hD hKL hKR hSR

end Ve04d168e.SC.Pool

namespace V4b3f8f5b.SC.Pool

/-- Compare the child-first sequence with the fork at a singleton pool. -/
theorem PoolLe.first_fork
    [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₁ : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hD : D ⊆ D₁) {q : E.Q} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hKL : Known E D₁ (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o) q)
    (hKR : Known E D₁ (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o) q)
    (hVL : Valid M sem E (fun _ => Set.univ) (fun _ => ∅) t
      (D₁, Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o, q))
    (hSR : Sound M sem E (D₁, Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o, q)) :
    PoolLe M sem E D₁ (Cfg.one T t (Tree.bind c fun _ => Tree.bind d r) p o)
      (Cfg.one T t (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p o) q :=
  Ve04d168e.SC.Pool.Proofs.PoolLe.first_fork hW hE hI hP hsem hd hloc htot hD hKL hKR hVL hSR

end V4b3f8f5b.SC.Pool

namespace Ve04d168e.SC.Pool

/-- Compare the child-first sequence with the fork in the threadwise order. -/
theorem LeS.first_fork [Nominal 𝔸 Zc] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hI : M.NoInvent) (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hd : Tree.ChildStops d) (hloc : Machine.Acts (M.LocalNode Fml) c)
    (htot : ∀ pc pp : Part 𝔸 W Fml, pc ∈ sem P → Join pc pp p →
      ∃ (lvl : Fml → ℕ) (Qc : PostT 𝔸 W Fml Zc) (Sc : PostP 𝔸 W Fml) (m : WithTop ℕ)
        (O : Finset ℕ), M.SafeDTotRev True sem lvl Qc Sc D c pc m O)
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind c fun _ => Tree.bind d r) p) :
    LeSRev M sem (fun _ => ∅) D (Tree.bind c fun _ => Tree.bind d r)
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (ffK κs c d r)) p :=
  Proofs.LeS.first_fork hW hE hI hP hsem hd hloc htot hs hs'

end Ve04d168e.SC.Pool

end Law

end SSA

namespace SSA.SC.Pool.FJThr
export _root_.SSA.V4b3f8f5b.SC.Pool.FJThr (trun_down_sound trun_up_sound)
end SSA.SC.Pool.FJThr

namespace SSA.SC.Pool.PoolLe
export _root_.SSA.V4b3f8f5b.SC.Pool.PoolLe (fork_first first_fork)
end SSA.SC.Pool.PoolLe

namespace SSA.Pool.FJThr
export _root_.SSA.V4b3f8f5b.SC.Pool.FJThr (trun_down_sound trun_up_sound)
end SSA.Pool.FJThr

namespace SSA.Pool.PoolLe
export _root_.SSA.V4b3f8f5b.SC.Pool.PoolLe (fork_first first_fork)
end SSA.Pool.PoolLe
