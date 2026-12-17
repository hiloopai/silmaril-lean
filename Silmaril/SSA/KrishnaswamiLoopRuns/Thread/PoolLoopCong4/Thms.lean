module

public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLoopCong4.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLoopRuns.Thread.PoolLoopCong4

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLoopCong4.lean
   Revision 5681a2c5c2862dfde90b9e54086289850220bc8f.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-loop-runs.md. -/

/-! SC loop boundaries for two representations. `LoopHypRuns` uses run validity. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' C X Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 C] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

theorem validRuns_dagger_lift (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {D : Finset 𝔸} {a : A} {r : Part 𝔸 W Fml}
    (h : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) r) :
    ValidRuns M sem leftPost (fun _ => ∅) D (Tree.dagger (Tree.lift c) a) r :=
  proof_lr_validRuns_dagger_lift hW hM hE hI hsem h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Gone.estep {Q : Type u} {part : Q → Part 𝔸 W Fml} {t : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : Gone t v) (hs : EStep M sem part v v') :
    Gone t v' :=
  Gone.proof_lr_estep h hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Gone.emove {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Q → Prop} {t : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q} (h : Gone t v) (hm : EMove sem part mv v v') :
    Gone t v' :=
  Gone.proof_lr_emove h hm

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Gone.reach {E : Env 𝔸 W Fml X} {t : 𝔸} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Gone t u) (hr : (sys M sem E).Reach u u') : Gone t u' :=
  Gone.proof_lr_reach h hr

/-- After the principal is gone, even surviving children cannot produce another result. -/
theorem Valid.noOut {E : Env 𝔸 W Fml X} {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Valid M sem E Post Sp t u) (hg : Gone t u) : NoOut M sem E u :=
  Valid.proof_lr_noOut h hg

section Hyp

variable {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C}

theorem LoopHypRuns.mono {sd' : Finset 𝔸} (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (h : sd ⊆ sd') : LoopHypRuns M sem JL JR K₀ sd' c c' lam rho :=
  LoopHypRuns.proof_lr_mono H h

theorem LoopHypRuns.goes_smul (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (π : FinPerm 𝔸)
    (hπ : ∀ a ∈ sd, π a = a) (z : Y ⊕ C) (r : Part 𝔸 W Fml)
    (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : GoesD16 K₀ c lam z r u) :
    GoesD16 K₀ c lam (π • z) (π • r) (π • u) :=
  LoopHypRuns.proof_lr_goes_smul H π hπ z r u h

theorem LoopHypRuns.goes_supports (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (z : Y ⊕ C)
    (r : Part 𝔸 W Fml) (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : GoesD16 K₀ c lam z r u)
    (s : Finset 𝔸) (hs : sd ⊆ s) (hz : supp z ⊆ s) (hr : supp r ⊆ s) :
    Supports (↑s : Set 𝔸) u :=
  LoopHypRuns.proof_lr_goes_supports H z r u h s hs hz hr

theorem LoopHypRuns.map_rho_smul (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (π : FinPerm 𝔸)
    (hπ : ∀ a ∈ sd, π a = a) (z : Y ⊕ A') :
    π • (Sum.map id rho z : Y ⊕ C) = Sum.map id rho (π • z) :=
  LoopHypRuns.proof_lr_map_rho_smul H π hπ z

theorem LoopHypRuns.goesR_smul (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (π : FinPerm 𝔸)
    (hπ : ∀ a ∈ sd, π a = a) (z : Y ⊕ A') (r : Part 𝔸 W Fml)
    (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : GoesD16 K₀ c lam (Sum.map id rho z) r u) :
    GoesD16 K₀ c lam (Sum.map id rho (π • z)) (π • r) (π • u) :=
  LoopHypRuns.proof_lr_goesR_smul H π hπ z r u h

theorem LoopHypRuns.goesR_supports (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (z : Y ⊕ A')
    (r : Part 𝔸 W Fml) (u : Tree (thrSigF 𝔸 Fml S).R Y)
    (h : GoesD16 K₀ c lam (Sum.map id rho z) r u)
    (s : Finset 𝔸) (hs : sd ⊆ s) (hz : supp z ⊆ s) (hr : supp r ⊆ s) :
    Supports (↑s : Set 𝔸) u :=
  LoopHypRuns.proof_lr_goesR_supports H z r u h s hs hz hr

theorem LoopHypRuns.valid_rounds (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (n : ℕ)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ JL D) :
    ValidRuns M sem (fun D => sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (JL D)) (fun _ => ∅) D
      (Tree.rounds c n a) p :=
  LoopHypRuns.proof_lr_valid_rounds H n hsd ha hm

theorem LoopHypRuns.valid_rounds' (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (n : ℕ)
    {D : Finset 𝔸} {b : A'} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A')) (hm : (b, p) ∈ JR D) :
    ValidRuns M sem (fun D => sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (JR D)) (fun _ => ∅) D
      (Tree.rounds c' n b) p :=
  LoopHypRuns.proof_lr_valid_rounds' H n hsd hb hm

theorem LoopHypRuns.valid_dagger (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ JL D) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) p :=
  LoopHypRuns.proof_lr_valid_dagger H hsd ha hm

theorem LoopHypRuns.valid_dagger' (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    {D : Finset 𝔸} {b : A'} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A')) (hm : (b, p) ∈ JR D) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c' b) p :=
  LoopHypRuns.proof_lr_valid_dagger' H hsd hb hm

theorem LoopHypRuns.valid_rounds_lam (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (n : ℕ)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ JL D) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind (Tree.rounds c n a) (Tree.rmap lam)) p :=
  LoopHypRuns.proof_lr_valid_rounds_lam H n hsd ha hm

theorem LoopHypRuns.valid_rounds_rho (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) (n : ℕ)
    {D : Finset 𝔸} {b : A'} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A')) (hm : (b, p) ∈ JR D) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind (Tree.rounds c' n b) (Tree.rmap rho)) p :=
  LoopHypRuns.proof_lr_valid_rounds_rho H n hsd hb hm

end Hyp

theorem loop_prefix_runs (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {D : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A}
    {r : Part 𝔸 W Fml} {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {t : 𝔸}
    (hthr : σ₁.pool.val t = some (Tree.ret (Sum.inr a), r))
    (hleft : FRelOf sem E (Sound M sem E) (Tree.go c) (D, σc, qc) (D, σ₁, x))
    (F : E.Q → Prop)
    (hval : Valid M sem (E.resume M sem (Tree.go c) F) leftPost (fun _ => ∅) t
      (D, σ₁.setThr t (Tree.dagger (Tree.lift c) a) r, x))
    (b : Bool)
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach (D, σc, qc) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (b₁ : Bool),
      (sys M sem (E.loop M sem c F)).Reach (D, σ₁.setThr t (Tree.rounds c m a) r, (x, b))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₁ (D₁, τ₁, x₁) :=
  proof_lr_loop_prefix_runs hW hthr hleft F hval b hr

section BdrySound

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C} {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace BdrySound

theorem validL (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) p :=
  proof_lr_validL H hB

theorem soundL_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) :
    Sound M sem E (D, σ.setThr t (Tree.dagger c a) p, q) :=
  proof_lr_soundL_runs H hB

omit [Nominal 𝔸 C] in
theorem start_of (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    {E' : Env 𝔸 W Fml Z} [MulAction (FinPerm 𝔸) E'.Q] {x : E'.Q} (hN : E'.Named D)
    (hx : Supports (↑D : Set 𝔸) x) : Start E' D σ.toTbl t p (σ.tok.val t) x :=
  proof_lr_start_of hB hN hx

theorem named_resume (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    {k : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} (hk : FunSupports (↑sd : Set 𝔸) k) :
    (E.resume M sem (Tree.go k) F).Named D :=
  proof_lr_named_resume H hB hF hk

theorem named_loop (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    {k : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} (hk : FunSupports (↑sd : Set 𝔸) k) :
    (E.loop M sem k F).Named D :=
  proof_lr_named_loop H hB hF hk

theorem named_loopC (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) :
    (E.loopCD16 M sem K₀ c lam F).Named D :=
  proof_lr_named_loopC H hB hF

theorem named_loopR (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) :
    (E.loopRD16 M sem K₀ c lam rho F).Named D :=
  proof_lr_named_loopR H hB hF

theorem frelL_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) :
    FRelOf sem E (Sound M sem E) (Tree.go c) (D, σ.setThr t (Tree.dagger c a) p, q)
      (D, Cfg.one σ.toTbl t (Tree.ret (Sum.inr a)) p (σ.tok.val t), (σ.sansD16 t, g₁, q)) :=
  proof_lr_frelL_runs H hB hside

theorem prefix_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (fl : Bool) {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach (D, σ.setThr t (Tree.dagger c a) p, q) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (b₁ : Bool),
      (sys M sem (E.loop M sem c F)).Reach
        (D, Cfg.one σ.toTbl t (Tree.rounds c m a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₁ (D₁, τ₁, x₁) :=
  proof_lr_prefix_runs H hB hside hF fl hr

theorem validR (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) (fl : Bool) :
    Valid M sem (E.loopRD16 M sem K₀ c lam rho F) (fun D => sumPost Set.univ (JR D)) (fun _ => ∅) t
      (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl)) :=
  proof_lr_validR H hB hF hside m fl

theorem transfer_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) (fl : Bool) :
    Sys.XLe
      (sys M sem (E.loop M sem c F) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (sys M sem (E.loopRD16 M sem K₀ c lam rho F) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (D, Cfg.one σ.toTbl t (Tree.rounds c m a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl))
      (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl)) :=
  proof_lr_transfer_runs H hB hF hside m fl

theorem take_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) {fl : Bool}
    {acc : Bool}
    {w₁ w₂ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}
    (hV : (sys M sem (E.loopRD16 M sem K₀ c lam rho F)).Reach
      (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl)) w₁)
    (hmv : (sys M sem (E.loopRD16 M sem K₀ c lam rho F)).move w₁ acc w₂)
    (hTk : Take E (fun z : Y ⊕ A' => GoesD16 K₀ c lam (Sum.map id rho z))
      (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2) w₁ acc w₂)
    {v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hBw : BRel sem E (Tree.go c') (w₁.1, w₁.2.1, w₁.2.2.1) v')
    (hrv : (sys M sem E).Reach (D_R, σ, q) v') :
    ∃ (a₂ : A) (b' : A') (r' : Part 𝔸 W Fml),
      w₁.2.1.out.val t = some (Sum.inr b', r') ∧ (w₁.2.2.2 = true ∨ F w₁.2.2.1.2.2) ∧
      v'.2.2 = w₁.2.2.1.2.2 ∧
      BdrySound M sem E JL JR sd c' lam rho t v'.1 w₂.1 v'.2.1 v'.2.2 a₂ b' r' ∧
      BRel sem E (Tree.go c') (w₂.1, w₂.2.1, w₂.2.2.1)
        (w₂.1, v'.2.1.setThr t (Tree.dagger c a₂) r', v'.2.2) ∧
      NoOut M sem (E.loopRD16 M sem K₀ c lam rho F) w₂ :=
  proof_lr_take_runs H hB hF hside m hV hmv hTk hBw hrv

theorem start_runs (H : LoopHypRuns M sem JL JR K₀ sd c c' lam rho) {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : lam a = rho b) (hmL : (a, p) ∈ JL D) (hmR : (b, p) ∈ JR D)
    (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q)) :
    BdrySound M sem E JL JR sd c' lam rho t D D (Cfg.one T t (Tree.dagger c' b) p o) q a b p :=
  proof_lr_start_runs H hsd ha hb heq hmL hmR hK hF

end BdrySound

end BdrySound

end Pool

end SSA

namespace SSA.SC.Pool
export _root_.SSA.Pool (validRuns_dagger_lift Gone LoopHypRuns loop_prefix_runs)
end SSA.SC.Pool

namespace SSA.SC.Pool.Gone
export _root_.SSA.Pool.Gone (estep emove reach)
end SSA.SC.Pool.Gone

namespace SSA.SC.Pool.Valid
export _root_.SSA.Pool.Valid (noOut)
end SSA.SC.Pool.Valid

namespace SSA.SC.Pool.LoopHypRuns
export _root_.SSA.Pool.LoopHypRuns (mk rec hW hM hE hI hsem hJ hJ' hcs hcs' hlam hrho hc hc'
  hK hJK hN hKJ hle hfin)
export _root_.SSA.Pool.LoopHypRuns (mono goes_smul goes_supports map_rho_smul goesR_smul goesR_supports
  valid_rounds valid_rounds' valid_dagger valid_dagger' valid_rounds_lam valid_rounds_rho)
end SSA.SC.Pool.LoopHypRuns

namespace SSA.SC.Pool.Env
export _root_.SSA.Pool.Env (loopRMulAction)
end SSA.SC.Pool.Env

namespace SSA.SC.Pool.BdrySound
export _root_.SSA.Pool.BdrySound (validL soundL_runs start_of named_resume named_loop named_loopC
  named_loopR frelL_runs prefix_runs validR transfer_runs take_runs start_runs)
end SSA.SC.Pool.BdrySound
