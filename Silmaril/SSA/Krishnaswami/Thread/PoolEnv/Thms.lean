module

public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolEnv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolEnv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

/-- Whether the pool of one thread fits does not depend on its tree. -/
theorem fitsAt_one_iff {sem : Fml → Set (Part 𝔸 W Fml)} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p g z : Part 𝔸 W Fml} {o : Option Fml} :
    FitsAt sem (Cfg.one T t c p o) g z ↔ FitsAt sem (Cfg.one T t c' p o) g z :=
  proof_fitsAt_one_iff

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

namespace Env.Named

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G G' : Finset 𝔸}

theorem mono (hN : E.Named G) (hG : G ⊆ G') : E.Named G' :=
  proof_mono hN hG

/-- The names of the part at a state are names of the state, or names that `E` has for good. -/
theorem supp_part (hN : E.Named G) {s : Finset 𝔸} (hG : G ⊆ s) {q : E.Q}
    (hq : Supports (↑s : Set 𝔸) q) : supp (E.part q) ⊆ s :=
  supp_subset fun π hπ => by
    rw [← hN.part π (fun a ha => hπ a (Finset.mem_coe.2 (hG ha))), hq π hπ]

end Env.Named

section KnownLemmas

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D D' : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {T : Tbl 𝔸 W Fml} {t : 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {o : Option Fml}

theorem Known.mono (h : Known E D σ q) (hD : D ⊆ D') : Known E D' σ q :=
  ⟨h.env.mono hD, h.pool.mono (Finset.coe_subset.2 hD), h.state.mono (Finset.coe_subset.2 hD)⟩

theorem Start.mono (h : Start E D T t p o q) (hD : D ⊆ D') : Start E D' T t p o q :=
  ⟨h.env.mono hD, hD h.id, h.tbl.mono (Finset.coe_subset.2 hD), h.part.trans hD,
    fun Q hQ => (h.tok Q hQ).trans hD, h.state.mono (Finset.coe_subset.2 hD)⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
/-- The run token of one thread, with the id of the thread and the names of its formula. -/
theorem supports_tokOne {s : Set 𝔸} {t : 𝔸} {o : Option Fml} (ht : t ∈ s)
    (ho : ∀ Q, o = some Q → Supports s Q) : Supports s (tokOne t o) :=
  proof_supports_tokOne ht ho

/-- With a tree that the names known support, the names of the pool of one thread are known. -/
theorem Start.known (h : Start E D T t p o q) (hc : Supports (↑D : Set 𝔸) c) :
    Known E D (Cfg.one T t c p o) q :=
  Start.proof_known h hc

theorem Known.start (h : Known E D (Cfg.one T t c p o) q) : Start E D T t p o q :=
  Known.proof_start h

end KnownLemmas

section Order

variable (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
variable {sem} in
/-- A part with which the thread may stop, by its run token in a pool, is of the postcondition of
the thread at `stop` in that pool. -/
theorem StopOk.stopPost {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    (h : StopOk sem Sp (σ.tok.val t)) (D : Finset 𝔸) : Sp D ⊆ σ.stopPost sem t D :=
  StopOk.proof_stopPost h D

end Order

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Fml] in
/-- A thread that does not stop may have any run token, or none. -/
theorem stopOk_empty (o : Option Fml) : StopOk sem (fun _ => ∅) o := by
  cases o with
  | none => exact fun _ => rfl
  | some Q => exact fun _ => Set.empty_subset _

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A thread that may stop with a part of `Sp'` may stop with a part of a smaller `Sp`. -/
theorem StopOk.mono {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {o : Option Fml}
    (h : StopOk sem Sp' o) (hS : ∀ D, Sp D ⊆ Sp' D) : StopOk sem Sp o := by
  cases o with
  | none => exact fun D => Set.subset_empty_iff.1 ((hS D).trans (h D).subset)
  | some Q => exact fun D => (hS D).trans (h D)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem fits_one_iff {T : Tbl 𝔸 W Fml} {t : 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p g : Part 𝔸 W Fml} {o : Option Fml} :
    Fits sem (Cfg.one T t c p o) g ↔ Fits sem (Cfg.one T t c' p o) g :=
  proof_fits_one_iff

namespace ShowsLeS

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem refl (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) : ShowsLeS M sem Sp D c c p :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ _ _ _ _ h => h,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ _ _ _ h => h⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
theorem trans (h : ShowsLeS M sem Sp D c c' p) (h' : ShowsLeS M sem Sp D c' c'' p) :
    ShowsLeS M sem Sp D c c'' p :=
  proof_trans h h'

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- What is shown when some names are known is shown when more are. -/
theorem mono {D' : Finset 𝔸} (h : ShowsLeS M sem Sp D c c' p) (hD : D ⊆ D') :
    ShowsLeS M sem Sp D' c c' p :=
  proof_mono h hD

end ShowsLeS

namespace LeS

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem refl (h : M.SafeD sem (fun _ => Set.univ) Sp D c p) : LeS M sem Sp D c c p :=
  ⟨h, h, ShowsLeS.refl Sp D c p⟩

theorem trans (h : LeS M sem Sp D c c' p) (h' : LeS M sem Sp D c' c'' p) :
    LeS M sem Sp D c c'' p :=
  ⟨h.safe, h'.safe', h.shows.trans h'.shows⟩

/-- `c ≤ c'` when some names are known gives `c ≤ c'` when more are, if `Sp` grows with the names. -/
theorem mono {D' : Finset 𝔸} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (h : LeS M sem Sp D c c' p) (hD : D ⊆ D') : LeS M sem Sp D' c c' p :=
  ⟨h.safe.weaken hD (fun _ _ _ => Set.Subset.rfl) hSp,
    h.safe'.weaken hD (fun _ _ _ => Set.Subset.rfl) hSp, h.shows.mono hD⟩

end LeS

/-- `c ≤ c'` when some names are known gives `c ≤ c'` when more are. -/
theorem Le.mono {D D' : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : Le M sem D c c' p) (hD : D ⊆ D') : Le M sem D' c c' p :=
  LeS.mono (fun _ _ _ => Set.Subset.rfl) h hD

theorem EquivS.symm {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : EquivS M sem Sp D c c' p) : EquivS M sem Sp D c' c p := ⟨h.2, h.1⟩

theorem EquivS.trans {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : EquivS M sem Sp D c c' p) (h' : EquivS M sem Sp D c' c'' p) :
    EquivS M sem Sp D c c'' p :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem Equiv.mono {D D' : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : Equiv M sem D c c' p) (hD : D ⊆ D') : Equiv M sem D' c c' p :=
  ⟨Le.mono h.1 hD, Le.mono h.2 hD⟩

/-! ## A good pool stays good -/

/-- A thread that is safe and does not stop its thread is safe knowing more. -/
theorem SafeRet.mono {D D' : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : SafeRet M sem D c p) (hD : D ⊆ D') : SafeRet M sem D' c p :=
  h.weaken hD (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl)

/-- A good pool is good knowing more. -/
theorem Good.mono {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}
    (h : Good M sem D σ g) (hD : D ⊆ D') : Good M sem D' σ g :=
  Good.proof_mono h hD

/-- The pool of one thread that is safe, knowing some of the names known, is good, where it fits:
for a run token, or none, by which the thread may stop as it does. -/
theorem good_one_of_safeD {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s₀ D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml}
    (h : M.SafeD sem (fun _ => Set.univ) Sp s₀ c p) (hsD : s₀ ⊆ D) {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {o : Option Fml} (hSp : StopOk sem Sp o) (hF : Fits sem (Cfg.one T t c p o) g) :
    Good M sem D (Cfg.one T t c p o) g :=
  proof_good_one_of_safeD h hsD hSp hF

/-- The pool of one thread that is safe and does not stop is good, where it fits. -/
theorem SafeRet.good_one {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml}
    (h : SafeRet M sem D c p) {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    (hF : Fits sem (Cfg.one T t c p o) g) : Good M sem D (Cfg.one T t c p o) g :=
  SafeRet.proof_good_one h hF

section Along

variable {E : Env 𝔸 W Fml X}

theorem EStep.good {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EStep M sem part s s')
    (hG : Good M sem s.1 s.2.1 (part s.2.2)) : Good M sem s'.1 s'.2.1 (part s'.2.2) :=
  EStep.proof_good h hG

theorem EMove.good {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : EMove sem part mv s s')
    (hG : Good M sem s.1 s.2.1 (part s.2.2)) : Good M sem s'.1 s'.2.1 (part s'.2.2) :=
  EMove.proof_good h hG

/-- **Lemma 0, beside an environment.**  A run of a good pool comes to a good pool. -/
theorem Good.reach {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).Reach s s')
    (hG : Good M sem s.1 s.2.1 (E.part s.2.2)) : Good M sem s'.1 s'.2.1 (E.part s'.2.2) :=
  Good.proof_reach h hG

/-! ## The names known along a run -/

variable [MulAction (FinPerm 𝔸) E.Q]

/-- After a step the names of the whole state are known. -/
theorem Known.step (hW : NomSepAlg.W1 𝔸 W) {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hK : Known E s.1 s.2.1 s.2.2) (h : (sys M sem E).step s s') :
    Known E s'.1 s'.2.1 s'.2.2 :=
  Known.proof_step hW hK h

/-- After a move of an environment with names the names of the whole state are known: the
environment has only the names that it had, those that the move makes, and those that the
pool gives. -/
theorem Known.move {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {acc : Bool}
    (hK : Known E s.1 s.2.1 s.2.2) (h : (sys M sem E).move s acc s') :
    Known E s'.1 s'.2.1 s'.2.2 :=
  Known.proof_move hK h

/-- **The names known along a run** (model 5.10).  After a step or a move the names of the whole
state are known. -/
theorem Known.reach (hW : NomSepAlg.W1 𝔸 W) {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach s s') (hK : Known E s.1 s.2.1 s.2.2) :
    Known E s'.1 s'.2.1 s'.2.2 :=
  Known.proof_reach hW h hK

end Along

end Pool

end SSA
