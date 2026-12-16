module

public import Silmaril.SSA.ExecGhost.Closed.Thms
public import Silmaril.SSA.ExecGhost.Denotation.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Closed.Thms

/-!
# S12 for regions of Neel Krishnaswami's pinned calculus

The original syntax permits live ghost binders and additional formers.
The executable region theorems derive projection from the scope check.
The pinned judgement alone does not imply separation.
-/

public section

namespace SSA.ExecGhost.Proofs

open Nom Pool Ref SepAlg
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {r : CTm T Γ l .reg} {exec : (actSigOf S I.base).Kind → Prop}
  {γ : I.env Γ} {q : LPart 𝔸 W T.Fml} {m : 𝔸} {D : Finset 𝔸}
  {frame : Part 𝔸 W T.Fml} {w : W} {tokens : Tok 𝔸 T.Fml} {u : Thread 𝔸 I.sig (I.lab l)}

/-- Pinned semantic validity discharges the observation and ownership
premises. A region can be run at any supplied environment. -/
theorem region_erasure (hE : I.mach.Equivariant) (valid : CValidReg L r P)
    (pre : q ∈ P.sat γ) (env : supp γ ⊆ D) (part : supp q.1 ⊆ D)
    (fit : FitsAt T.sem (Cfg.closed m (r.den γ) q.1) frame (w, tokens))
    (known : tokens.2.2.dom ⊆ D) (main : m ∈ D)
    (hu : HasSupp u) (he : Erases (kinds exec) (Tree.forget (r.den γ)) u) :
    Corresponds I.Mt T.sem frame D m (Cfg.closed m (r.den γ) q.1) u w := by
  have hs := valid γ q pre D env part
  have eqv := Model.mt_equivariant hE
  have hn := no_scheduler_fault eqv (Pool.Rel.init hs fit known main)
  exact closed_runs eqv hs fit known main hu he (valid_of_no_fault exec hn)

/-- Use the standard partial soundness theorem with its two excluded
effect-equality rules. -/
theorem derivation_erasure {Sg : Specs I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} {Ax : CAx T}
    {R : CRule → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab) {ε : 𝓔.E Γ}
    (der : CDerOn Sg 𝓔 Ax R (.reg .part L r P ε))
    (pre : q ∈ P.sat γ) (env : supp γ ⊆ D) (part : supp q.1 ⊆ D)
    (fit : FitsAt T.sem (Cfg.closed m (r.den γ) q.1) frame (w, tokens))
    (known : tokens.2.2.dom ⊆ D) (main : m ∈ D)
    (hu : HasSupp u) (he : Erases (kinds exec) (Tree.forget (r.den γ)) u) :
    Corresponds I.Mt T.sem frame D m (Cfg.closed m (r.den γ) q.1) u w := by
  exact region_erasure hE (CDerOn.valid_std hE hI hW1 hW2 hL hSg hR hR' der).1
    pre env part fit known main hu he

variable {Δ : Ctx S} {s : Scope Γ Δ} {allow : S.EOp → Prop}

/-- These are the initial states used by project_token_path and recover_token_path. -/
theorem region_link (ok : Separated r s) (he : Admits exec True r) (γ : I.env Γ) :
    Link (Projects (kinds exec)) (St.init (Tree.forget (r.den γ)))
      (St.init (erasedTree r s ok γ)) := by
  exact link_init ⟨_, Tree.forget_supports (r.supports_den γ)⟩
    ⟨_, Tree.forget_supports ((erase r s ok).supports_den (I.renEnv s.embed γ))⟩
    (projects_region ok he γ)

/-- S12 directly on a separated, executable region. No assumption
about the erased denotation or about inhabited sorts is needed. -/
theorem executable_region (hE : I.mach.Equivariant) (valid : CValidReg L r P)
    (pre : q ∈ P.sat γ) (env : supp γ ⊆ D) (part : supp q.1 ⊆ D)
    (fit : FitsAt T.sem (Cfg.closed m (r.den γ) q.1) frame (w, tokens))
    (known : tokens.2.2.dom ⊆ D) (main : m ∈ D)
    (ok : Separated r s) (he : Admits (executable I allow) True r) :
    Corresponds I.Mt T.sem frame D m (Cfg.closed m (r.den γ) q.1) (erasedTree r s ok γ) w := by
  have hs := valid γ q pre D env part
  have eqv := Model.mt_equivariant hE
  have hn := no_scheduler_fault eqv (Pool.Rel.init hs fit known main)
  exact closed_projection eqv hs fit known main
    ⟨_, Tree.forget_supports ((erase r s ok).supports_den (I.renEnv s.embed γ))⟩
    (projects_region ok he γ) (valid_of_no_fault (executable I allow) hn)

/-- The partial soundness theorem of the pinned calculus supplies
semantic validity. Executability is checked on syntactic generators. -/
theorem executable_derivation {Sg : Specs I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {𝓔 : CEffAlg T} {Ax : CAx T}
    {R : CRule → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab) {ε : 𝓔.E Γ}
    (der : CDerOn Sg 𝓔 Ax R (.reg .part L r P ε))
    (pre : q ∈ P.sat γ) (env : supp γ ⊆ D) (part : supp q.1 ⊆ D)
    (fit : FitsAt T.sem (Cfg.closed m (r.den γ) q.1) frame (w, tokens))
    (known : tokens.2.2.dom ⊆ D) (main : m ∈ D)
    (ok : Separated r s) (he : Admits (executable I allow) True r) :
    Corresponds I.Mt T.sem frame D m (Cfg.closed m (r.den γ) q.1) (erasedTree r s ok γ) w := by
  exact executable_region hE (CDerOn.valid_std hE hI hW1 hW2 hL hSg hR hR' der).1
    pre env part fit known main ok he

/-- Every reachable ordinary action in the erased pool is allowed and
different from the designated choice. The other possible heads are
thread and lock nodes. This includes the children of forks. -/
theorem executable_heads {M : Machine 𝔸 I.sig W} (hE : M.Equivariant)
    (ok : Separated r s) (he : Admits (executable I allow) True r)
    (hv : Valid (kinds (executable I allow)) M (St.init (Tree.forget (r.den γ))) w)
    {τ : St 𝔸 I.sig (I.lab l)} {v : W} {i : Thr 𝔸} {a : (thrSig 𝔸 I.sig).Act}
    {f : (thrSig 𝔸 I.sig).R a → Thread 𝔸 I.sig (I.lab l)}
    (hr : M.PoolReaches (St.init (erasedTree r s ok γ)) w τ v)
    (ht : τ.tree i = some (Tree.node a f)) :
    (∃ k, a.kind = .inl (.inl k) ∧ k ≠ I.sched.ch.kind ∧ allow k) ∨
      ∃ k : ThrKind, a.kind = .inr k := by
  have hk := projected_runnable hE (region_link ok he γ) hv hr ht
  generalize a.kind = b at hk ⊢
  rcases b with (k | k) | k
  · left
    refine ⟨k, rfl, ?_⟩
    change executable I allow k
    by_contra hn
    change (kinds (executable I allow) : I.sig.Kind → Kind) (.inl k) = .run at hk
    simp [kinds, hn] at hk
  · cases k <;> cases hk
  · exact .inr ⟨k, rfl⟩

end SSA.ExecGhost.Proofs
