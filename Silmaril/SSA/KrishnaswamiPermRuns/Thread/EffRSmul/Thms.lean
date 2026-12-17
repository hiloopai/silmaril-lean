module

public import Silmaril.SSA.KrishnaswamiPermRuns.Thread.EffRSmul.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPermRuns.Thread.EffRSmul.Order

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRSmul.lean
   Revision 26b65f27bbb41acd9277548fd81c824699bcaaa2. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-! ## Maps of observers -/

/-- A state map preserving renamed parts transports a thread step. -/
theorem EStep.map (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {Q Q' : Type u} {part : Q → Part 𝔸 W Fml} {part' : Q' → Part 𝔸 W Fml}
    (f : Q → Q') (hpart : ∀ q, part' (f q) = π • part q)
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EStep M sem part u u') :
    EStep M sem part' (stMap π f u) (stMap π f u') :=
  Proofs.EffRSmul.EStep.map hE hsem π f hpart h

/-- Transport a move when the state map also preserves the renamed move relation. -/
theorem EMove.map
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {Q Q' : Type u} {part : Q → Part 𝔸 W Fml} {part' : Q' → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop}
    {mv' : Q' → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q' → Prop}
    (f : Q → Q') (hpart : ∀ q, part' (f q) = π • part q)
    (hmv : ∀ q B N l q', mv q B N l q' →
      mv' (f q) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) (f q'))
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EMove (S := S) sem part mv u u') :
    EMove sem part' mv' (stMap π f u) (stMap π f u') :=
  Proofs.EffRSmul.EMove.map hsem π f hpart hmv h

/-- A map of observers induces a forward simulation, preserving the mark on each move. -/
theorem sys_map (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {E E' : Env 𝔸 W Fml X} (f : E.Q → E'.Q)
    (hpart : ∀ q, E'.part (f q) = π • E.part q)
    (hmv : ∀ q B N l acc q', E.move q B N l acc q' →
      E'.move (f q) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) acc (f q')) :
    Sys.Sim (sys M sem E) (sys M sem E') (fun u v => v = stMap π f u) :=
  Proofs.EffRSmul.sys_map hE hsem π f hpart hmv

/-! ## Support and conjugation -/

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- Compute the action on the underlying state. -/
theorem ConjQ.smul_val {π : FinPerm 𝔸} {Q : Type u} [MulAction (FinPerm 𝔸) Q] (τ : FinPerm 𝔸)
    (q : ConjQ π Q) : (τ • q).val = (π * τ * π⁻¹) • q.val :=
  Proofs.EffRSmul.ConjQ.smul_val τ q

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A support in the new coordinates maps to a support in the original ones, and conversely. -/
theorem ConjQ.supports_iff {π : FinPerm 𝔸} {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {q : ConjQ π Q} :
    Supports (↑s : Set 𝔸) q ↔ Supports (↑(s.map π.toEmbedding) : Set 𝔸) q.val :=
  Proofs.EffRSmul.ConjQ.supports_iff

/-- The names given to the observer move with the label. -/
theorem MvLbl.given_smul (π : FinPerm 𝔸) (l : MvLbl 𝔸 W Fml X) :
    (π • l).given = l.given.map π.toEmbedding :=
  Proofs.EffRSmul.MvLbl.given_smul π l

section Conj

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {π : FinPerm 𝔸} {G D D' : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- Fixing the inverse image of the permanent names suffices after conjugation. -/
theorem conj_fixes {τ : FinPerm 𝔸} (hτ : ∀ a ∈ G.map π⁻¹.toEmbedding, τ a = a) :
    ∀ a ∈ G, (π * τ * π⁻¹) a = a :=
  Proofs.EffRSmul.conj_fixes hτ

/-- The permanent names of the observer move by the inverse permutation. -/
theorem Env.Named.conj (hN : E.Named G) (π : FinPerm 𝔸) :
    (E.conj π).Named (G.map π⁻¹.toEmbedding) :=
  Proofs.EffRSmul.Env.Named.conj hN π

/-- Pull back every component of a named start. -/
theorem Start.conj {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (h : Start E D T t p o q) (π : FinPerm 𝔸) :
    Start (E.conj π) (D.map π⁻¹.toEmbedding) (π⁻¹ • T) (π⁻¹ t) (π⁻¹ • p) (π⁻¹ • o) ⟨q⟩ :=
  Proofs.EffRSmul.Start.conj h π

/-- Pull a run beside `E` back to the conjugate observer. -/
theorem sys_conj (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (E : Env 𝔸 W Fml X) (π : FinPerm 𝔸) :
    Sys.Sim (sys M sem E) (sys M sem (E.conj π))
      (fun u v => v = stMap π⁻¹ (ConjQ.mk : E.Q → ConjQ π E.Q) u) :=
  Proofs.EffRSmul.sys_conj hE hsem E π

/-- Push a run beside the conjugate observer forward to `E`. -/
theorem sys_unconj (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (E : Env 𝔸 W Fml X) (π : FinPerm 𝔸) :
    Sys.Sim (sys M sem (E.conj π)) (sys M sem E)
      (fun u v => v = stMap π (ConjQ.val : ConjQ π E.Q → E.Q) u) :=
  Proofs.EffRSmul.sys_unconj hE hsem E π

variable (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

include hE hsem

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Transport reachability to the conjugate observer. -/
theorem reach_conj {q q' : E.Q} (hr : (sys M sem E).Reach (D, σ, q) (D', σ', q')) :
    (sys M sem (E.conj π)).Reach (D.map π⁻¹.toEmbedding, π⁻¹ • σ, ⟨q⟩)
      (D'.map π⁻¹.toEmbedding, π⁻¹ • σ', ⟨q'⟩) :=
  Proofs.EffRSmul.reach_conj hE hsem hr

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Transport reachability back to the original observer. -/
theorem reach_unconj {q q' : (E.conj π).Q}
    (hr : (sys M sem (E.conj π)).Reach (D, σ, q) (D', σ', q')) :
    (sys M sem E).Reach (D.map π.toEmbedding, π • σ, q.val)
      (D'.map π.toEmbedding, π • σ', q'.val) :=
  Proofs.EffRSmul.reach_unconj hE hsem hr

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- The reverse simulation rules out any newly enabled transition. -/
theorem dead_conj {q : E.Q} (hd : (sys M sem E).Dead (D, σ, q)) :
    (sys M sem (E.conj π)).Dead (D.map π⁻¹.toEmbedding, π⁻¹ • σ, ⟨q⟩) :=
  Proofs.EffRSmul.dead_conj hE hsem hd

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Preserve dead states when leaving the conjugate observer. -/
theorem dead_unconj {q : (E.conj π).Q} (hd : (sys M sem (E.conj π)).Dead (D, σ, q)) :
    (sys M sem E).Dead (D.map π.toEmbedding, π • σ, q.val) :=
  Proofs.EffRSmul.dead_unconj hE hsem hd

/-! ## Open observations in both directions -/

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Pull back termination to the conjugate observer. -/
theorem Ends.conj {q q' : E.Q} (h : Ends M sem E D σ q σ' q') :
    Ends M sem (E.conj π) (D.map π⁻¹.toEmbedding) (π⁻¹ • σ) ⟨q⟩ (π⁻¹ • σ') ⟨q'⟩ :=
  Proofs.EffRSmul.Ends.conj hE hsem h

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Transport termination back to the original observer. -/
theorem Ends.unconj {q q' : (E.conj π).Q} (h : Ends M sem (E.conj π) D σ q σ' q') :
    Ends M sem E (D.map π.toEmbedding) (π • σ) q.val (π • σ') q'.val :=
  Proofs.EffRSmul.Ends.unconj hE hsem h

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Pull back observer coverage to the conjugate observer. -/
theorem Covers.conj {q q' : E.Q} (h : Covers M sem E D σ q q') :
    Covers M sem (E.conj π) (D.map π⁻¹.toEmbedding) (π⁻¹ • σ) ⟨q⟩ ⟨q'⟩ :=
  Proofs.EffRSmul.Covers.conj hE hsem h

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Transport observer coverage back to the original observer. -/
theorem Covers.unconj {q q' : (E.conj π).Q} (h : Covers M sem (E.conj π) D σ q q') :
    Covers M sem E (D.map π.toEmbedding) (π • σ) q.val q'.val :=
  Proofs.EffRSmul.Covers.unconj hE hsem h

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Pull back divergence at an observer endpoint to the conjugate observer. -/
theorem DivAt.conj {q q' : E.Q} (h : DivAt M sem E D σ q q') :
    DivAt M sem (E.conj π) (D.map π⁻¹.toEmbedding) (π⁻¹ • σ) ⟨q⟩ ⟨q'⟩ :=
  Proofs.EffRSmul.DivAt.conj hE hsem h

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Transport divergence at an observer endpoint back to the original observer. -/
theorem DivAt.unconj {q q' : (E.conj π).Q} (h : DivAt M sem (E.conj π) D σ q q') :
    DivAt M sem E (D.map π.toEmbedding) (π • σ) q.val q'.val :=
  Proofs.EffRSmul.DivAt.unconj hE hsem h

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Pull back infinitely many marked moves to the conjugate observer. -/
theorem Infs.conj {q : E.Q} (h : Infs M sem E D σ q) :
    Infs M sem (E.conj π) (D.map π⁻¹.toEmbedding) (π⁻¹ • σ) ⟨q⟩ :=
  Proofs.EffRSmul.Infs.conj hE hsem h

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Transport infinitely many marked moves back to the original observer. -/
theorem Infs.unconj {q : (E.conj π).Q} (h : Infs M sem (E.conj π) D σ q) :
    Infs M sem E (D.map π.toEmbedding) (π • σ) q.val :=
  Proofs.EffRSmul.Infs.unconj hE hsem h

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Pull back joint stuckness to the conjugate observer. -/
theorem StuckAt.conj {q q' : E.Q} (h : StuckAt M sem E D σ q q') :
    StuckAt M sem (E.conj π) (D.map π⁻¹.toEmbedding) (π⁻¹ • σ) ⟨q⟩ ⟨q'⟩ :=
  Proofs.EffRSmul.StuckAt.conj hE hsem h

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Transport joint stuckness back to the original observer. -/
theorem StuckAt.unconj {q q' : (E.conj π).Q} (h : StuckAt M sem (E.conj π) D σ q q') :
    StuckAt M sem E (D.map π.toEmbedding) (π • σ) q.val q'.val :=
  Proofs.EffRSmul.StuckAt.unconj hE hsem h

end Conj

/-! ## Starts and stop posts -/

section Start

variable {π : FinPerm 𝔸} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D₁ : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}

/-- Undo a simultaneous change of coordinates on the principal tree and its part. -/
theorem one_conj (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) :
    π⁻¹ • (Cfg.one T t (π • c) (π • p) o : Cfg 𝔸 S W Fml X) =
      Cfg.one (π⁻¹ • T) (π⁻¹ t) c p (π⁻¹ • o) :=
  Proofs.EffRSmul.one_conj π T t c p o

/-- Recover the renamed one-thread configuration. -/
theorem one_unconj (π : FinPerm 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) :
    π • (Cfg.one (π⁻¹ • T) (π⁻¹ t) c p (π⁻¹ • o) : Cfg 𝔸 S W Fml X) =
      Cfg.one T t (π • c) (π • p) o :=
  Proofs.EffRSmul.one_unconj π T t c p o

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- Pull back stop eligibility along a forward inclusion of stop posts. -/
theorem StopOk.conj
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding)) (h : StopOk sem Sp' o) :
    StopOk sem Sp (π⁻¹ • o) :=
  Proofs.EffRSmul.StopOk.conj hsem hSp h

/-- Recover a fitting start for the original tree and its part, including stop eligibility. -/
theorem start_conj
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q}
    (hD : D.map π.toEmbedding ⊆ D₁) (hK : Start E D₁ T t (π • p) o q) (hS : StopOk sem Sp' o)
    (hF : Fits sem (Cfg.one T t (π • c) (π • p) o) (E.part q)) :
    D ⊆ D₁.map π⁻¹.toEmbedding ∧
      Start (E.conj π) (D₁.map π⁻¹.toEmbedding) (π⁻¹ • T) (π⁻¹ t) p (π⁻¹ • o) ⟨q⟩ ∧
      StopOk sem Sp (π⁻¹ • o) ∧
      Fits sem (Cfg.one (π⁻¹ • T) (π⁻¹ t) c p (π⁻¹ • o)) ((E.conj π).part ⟨q⟩) :=
  Proofs.EffRSmul.start_conj hsem hSp hD hK hS hF

end Start

/-! ## Validity and order -/

/-- A local fault persists when the pool and its known atoms are renamed. -/
theorem LFault.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} (h : LFault M sem D σ) :
    LFault M sem (D.map π.toEmbedding) (π • σ) :=
  Proofs.EffRSmul.LFault.smul hE hsem π h

variable {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- Transport run validity along forward inclusions of the indexed return and stop posts. -/
theorem ValidRuns.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {Post Post' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hPost : ∀ D y, y ∈ Post D → π • y ∈ Post' (D.map π.toEmbedding))
    (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding))
    (h : ValidRuns M sem Post Sp D c p) :
    ValidRuns M sem Post' Sp' (D.map π.toEmbedding) (π • c) (π • p) :=
  Proofs.EffRSmul.ValidRuns.smul hE hsem π hPost hSp h

/-- Transport termination, coverage, divergence at an observer state and infinitely many marks. -/
theorem ShowsLeS.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding))
    (h : ShowsLeS M sem Sp D c c' p) :
    ShowsLeS M sem Sp' (D.map π.toEmbedding) (π • c) (π • c') (π • p) :=
  Proofs.EffRSmul.ShowsLeS.smul hE hsem π hSp h

/-- Transport joint stuckness at the specified observer state. -/
theorem ShowsStuckS.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding))
    (h : ShowsStuckS M sem Sp D c c' p) :
    ShowsStuckS M sem Sp' (D.map π.toEmbedding) (π • c) (π • c') (π • p) :=
  Proofs.EffRSmul.ShowsStuckS.smul hE hsem π hSp h

/-- Transport open refinement along a forward inclusion of stop posts. -/
theorem LeR.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding))
    (h : LeR M sem Sp D c c' p) :
    LeR M sem Sp' (D.map π.toEmbedding) (π • c) (π • c') (π • p) :=
  Proofs.EffRSmul.LeR.smul hE hsem π hSp h

/-- Refinement with empty stop post is equivariant. -/
theorem LeRet.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : LeRet M sem D c c' p) :
    LeRet M sem (D.map π.toEmbedding) (π • c) (π • c') (π • p) :=
  Proofs.EffRSmul.LeRet.smul hE hsem π h

/-- Transport both directions of open refinement at the same target stop post. -/
theorem EquivR.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding))
    (h : EquivR M sem Sp D c c' p) :
    EquivR M sem Sp' (D.map π.toEmbedding) (π • c) (π • c') (π • p) :=
  Proofs.EffRSmul.EquivR.smul hE hsem π hSp h

/-- Equivalence with empty stop post is equivariant. -/
theorem EquivRet.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : EquivRet M sem D c c' p) :
    EquivRet M sem (D.map π.toEmbedding) (π • c) (π • c') (π • p) :=
  Proofs.EffRSmul.EquivRet.smul hE hsem π h

/-- Keep the known set unchanged when the permutation fixes it pointwise. -/
theorem LeRet.smul_of_fixes (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) (h : LeRet M sem D c c' p) :
    LeRet M sem D (π • c) (π • c') (π • p) :=
  Proofs.EffRSmul.LeRet.smul_of_fixes hE hsem hπ h

/-- Transport both directions while fixing each known atom. -/
theorem EquivRet.smul_of_fixes (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) (h : EquivRet M sem D c c' p) :
    EquivRet M sem D (π • c) (π • c') (π • p) :=
  Proofs.EffRSmul.EquivRet.smul_of_fixes hE hsem hπ h

/-! ## Effect predicates -/

/-- Rename the common return bound or preserve the bottom bound. -/
theorem RoR.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : RoR M sem D c p) : RoR M sem (D.map π.toEmbedding) (π • c) (π • p) :=
  Proofs.EffRSmul.RoR.smul hE hsem π h

/-- Rename both the deterministic base tree and its finite set of auxiliary atoms. -/
theorem DetR.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : DetR M sem D c p) :
    DetR M sem (D.map π.toEmbedding) (π • c) (π • p) :=
  Proofs.EffRSmul.DetR.smul hE hsem π h

/-- Transport the nonblocking predicate along a forward inclusion of stop posts. -/
theorem NbR.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hSp : ∀ D r, r ∈ Sp D → π • r ∈ Sp' (D.map π.toEmbedding))
    (h : NbR M sem Sp D c p) : NbR M sem Sp' (D.map π.toEmbedding) (π • c) (π • p) :=
  Proofs.EffRSmul.NbR.smul hE hsem π hSp h

/-- Every run-effect tag is preserved by simultaneous renaming. -/
theorem UnitR.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {ϖ : Pred} (h : UnitR M sem ϖ D c p) :
    UnitR M sem ϖ (D.map π.toEmbedding) (π • c) (π • p) :=
  Proofs.EffRSmul.UnitR.smul hE hsem π h

end SSA.Pool

-- The author’s SC spellings refer to the same constants.

namespace SSA.SC.Pool.EStep
export _root_.SSA.Pool.EStep (map)
end SSA.SC.Pool.EStep

namespace SSA.SC.Pool.EMove
export _root_.SSA.Pool.EMove (map)
end SSA.SC.Pool.EMove

namespace SSA.SC.Pool
export _root_.SSA.Pool (sys_map conj_fixes sys_conj sys_unconj reach_conj reach_unconj dead_conj dead_unconj
  one_conj one_unconj start_conj)
end SSA.SC.Pool

namespace SSA.SC.Pool.ConjQ
export _root_.SSA.Pool.ConjQ (smul_val supports_iff)
end SSA.SC.Pool.ConjQ

namespace SSA.SC.Pool.MvLbl
export _root_.SSA.Pool.MvLbl (given_smul)
end SSA.SC.Pool.MvLbl

namespace SSA.SC.Pool.Env.Named
export _root_.SSA.Pool.Env.Named (conj)
end SSA.SC.Pool.Env.Named

namespace SSA.SC.Pool.Start
export _root_.SSA.Pool.Start (conj)
end SSA.SC.Pool.Start

namespace SSA.SC.Pool.Ends
export _root_.SSA.Pool.Ends (conj unconj)
end SSA.SC.Pool.Ends

namespace SSA.SC.Pool.Covers
export _root_.SSA.Pool.Covers (conj unconj)
end SSA.SC.Pool.Covers

namespace SSA.SC.Pool.DivAt
export _root_.SSA.Pool.DivAt (conj unconj)
end SSA.SC.Pool.DivAt

namespace SSA.SC.Pool.Infs
export _root_.SSA.Pool.Infs (conj unconj)
end SSA.SC.Pool.Infs

namespace SSA.SC.Pool.StuckAt
export _root_.SSA.Pool.StuckAt (conj unconj)
end SSA.SC.Pool.StuckAt

namespace SSA.SC.Pool.StopOk
export _root_.SSA.Pool.StopOk (conj)
end SSA.SC.Pool.StopOk

namespace SSA.SC.Pool.LFault
export _root_.SSA.Pool.LFault (smul)
end SSA.SC.Pool.LFault

namespace SSA.SC.Pool.ValidRuns
export _root_.SSA.Pool.ValidRuns (smul)
end SSA.SC.Pool.ValidRuns

namespace SSA.SC.Pool.ShowsLeS
export _root_.SSA.Pool.ShowsLeS (smul)
end SSA.SC.Pool.ShowsLeS

namespace SSA.SC.Pool.ShowsStuckS
export _root_.SSA.Pool.ShowsStuckS (smul)
end SSA.SC.Pool.ShowsStuckS

namespace SSA.SC.Pool.LeR
export _root_.SSA.Pool.LeR (smul)
end SSA.SC.Pool.LeR

namespace SSA.SC.Pool.LeRet
export _root_.SSA.Pool.LeRet (smul smul_of_fixes)
end SSA.SC.Pool.LeRet

namespace SSA.SC.Pool.EquivR
export _root_.SSA.Pool.EquivR (smul)
end SSA.SC.Pool.EquivR

namespace SSA.SC.Pool.EquivRet
export _root_.SSA.Pool.EquivRet (smul smul_of_fixes)
end SSA.SC.Pool.EquivRet

namespace SSA.SC.Pool.RoR
export _root_.SSA.Pool.RoR (smul)
end SSA.SC.Pool.RoR

namespace SSA.SC.Pool.DetR
export _root_.SSA.Pool.DetR (smul)
end SSA.SC.Pool.DetR

namespace SSA.SC.Pool.NbR
export _root_.SSA.Pool.NbR (smul)
end SSA.SC.Pool.NbR

namespace SSA.SC.Pool.UnitR
export _root_.SSA.Pool.UnitR (smul)
end SSA.SC.Pool.UnitR
