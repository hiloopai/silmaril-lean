module

public import Silmaril.SSA.CASTypedContext.Defs
import Silmaril.Proofs.SSA.CASTypedContext.Erasure
import Silmaril.Proofs.SSA.CASTypedContext.Position
import Silmaril.Proofs.SSA.CASTypedContext.Joined

/-! New Silmaril proofs for Neel Krishnaswami’s *ssa-v2* §6 choice.
See `docs/ssa/ssa-v2/comparisons/cas-typed-context.md`. -/

@[expose] public section
namespace SSA.CASTypedContext

open Nom SepAlg CASChoice CASChoiceTyping CASContinuation
open Designated.Ref Designated.RAV.Atomic RAV RAV.Atomic
open scoped ProdAlg

section Generic
variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {d : S.BaseDes} {n : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Interpretation A d W} {T : ThrModel I n}
  {Sg : Specified.Ref.OpSpecs T} {𝓔 : CEffAlg T} {Ax : CAx T} {R : Bool → Ref.CRuleD16 → Prop}
  {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {P : CAssn T Γ} {r : CTm T Γ ξ l .reg}

variable (𝒮 : Specified.Ref.Safety.Moded T Sg)
  (hrules : ∀ c, R false c → Ref.CRuleD16.NoRoInv c)
include hrules

/-- A typed context preserves validity in the partial safety relation,
including when the hole is in a child. The specifications can use exchange. -/
theorem valid_plug {k : S.LTy} {C : CCtx T Γ ξ l Δ ζ k .reg} {M : LTyR T.parts Δ k}
    {F : CAssn T Δ} (h : RunOrder.Ref.CCtxDer Sg 𝓔 Ax R L P (.reg M C F))
    (hr : (𝒮.rel .part).ValidReg L r P) : (𝒮.rel .part).ValidReg M (C.plug r) F :=
  Proofs.valid_plug 𝒮 hrules h hr

end Generic

variable {A : Type} [DecidableEq A] [Infinite A] (P : Pure A)
noncomputable section

variable {τ σ : P.sig.Ty} {Ax : CAx P.threads} {F : CAssn P.threads []} {φ : Fx}
  {C : Context P (.arr τ) (.arr σ)} {Q : CAssn P.threads [σ]} {ψ : Fx}
  {G : CAssn P.threads []} {r : CTm P.threads [] .nil (.arr τ) .reg}
  {V : RA.View A} {m : Mem A}

/-- The complete annotated plugging and its instruction erasure are fault free
and have equal ordinary physical outputs, in every typed context. -/
theorem erase_plug (h : At P Ax F φ C Q ψ G) (hr : Typed P Ax F φ r) (init : Initial P G V m) :
    ¬ RPoolFaults (machine A) (start P C r V) m ∧
    ¬ RPoolFaults (RAV.Atomic.mach A) (physical P (C.plug r) V) m ∧
    outR (machine A) (start P C r V) m =
      outR (RAV.Atomic.mach A) (physical P (C.plug r) V) m :=
  Proofs.erase_plug P h hr init

/-- Projection of final memory commutes with instruction erasure under the typing. -/
theorem observed_plug (h : At P Ax F φ C Q ψ G) (hr : Typed P Ax F φ r) (init : Initial P G V m) :
    observed (start P C r V) m = projected P (C.plug r) V m := by
  unfold observed projected
  rw [(erase_plug P h hr init).2.2]

/-- Exact reduction of the comparison to the physical scheduler, also for
child positions. It retains the divergence marker of `outR`. -/
theorem projected_iff {s : CTm P.threads [] .nil (.arr τ) .reg} (h : At P Ax F φ C Q ψ G)
    (hr : Typed P Ax F φ r) (hs : Typed P Ax F φ s) (init : Initial P G V m) :
    observed (start P C r V) m = observed (start P C s V) m ↔
      projected P (C.plug r) V m = projected P (C.plug s) V m := by
  rw [observed_plug P h hr init, observed_plug P h hs init]

/-- A framed start witnesses a satisfiable outer precondition. -/
theorem Initial.live (h : Initial P G V m) : (G.sat .unit).Nonempty :=
  let ⟨_, _, _, _, hp⟩ := h
  ⟨_, hp⟩

/-- The initial obligation alone allows every memory as the frame. -/
theorem Initial.main (V : RA.View A) (m : Mem A) :
    Initial P (Designated.Ref.obsA P.threads [] ⊤ ∅) V m :=
  ⟨emp, m, join_comm (join_emp m), (over A).cur_emp V,
    Prod.ext (Prod.ext (over A).erase_emp rfl) rfl, rfl⟩

/-- Necessary condition at any literal closed child hole. It is independent
of the operation specifications, effect algebra and allowed rules. -/
theorem child_input {i l : P.sig.LTy} {C : Context P i l}
    {Sg : Specified.Ref.OpSpecs P.threads} {𝓔 : CEffAlg P.threads} {R : Bool → Ref.CRuleD16 → Prop}
    {L : LTyR P.threads.parts [] i} {M : LTyR P.threads.parts [] l}
    (h : RunOrder.Ref.CCtxDer Sg 𝓔 Ax R L F (.reg M C G))
    (live : (G.sat .unit).Nonempty) (child : InChild P i C) :
    ∃ q ∈ F.sat .unit, q.2.Allows 0 ∅ :=
  Proofs.child_input h live child

/-- A hole requiring an obligation can be placed in a child only at
level zero with no locks. -/
theorem child_level {n : WithTop ℕ} {O : Finset ℕ}
    (h : At P Ax (Designated.Ref.obsA P.threads [] n O) φ C Q ψ G)
    (live : (G.sat .unit).Nonempty) (child : InChild P (.arr τ) C) : n = 0 ∧ O = ∅ := by
  obtain ⟨q, hq, ha⟩ := child_input P h live child
  rw [hq.2] at ha
  exact Obs.allows_obs.mp ha

/-- Projected equivalence and all four run comparisons in every live typed
context at an obligation unavailable to a new child, including the initial main obligation. -/
theorem flipCas_context {σ : (tested A).sig.Ty} {Ax : CAx (tested A).threads}
    {C : Context (tested A) (.arr (.sum .unit .unit)) (.arr σ)}
    {Q : CAssn (tested A).threads [σ]} {G : CAssn (tested A).threads []}
    {n : WithTop ℕ} {O : Finset ℕ}
    (h : At (tested A) Ax (Designated.Ref.obsA (tested A).threads [] n O) φ C Q ψ G)
    (live : (G.sat .unit).Nonempty) (hn : ¬ (n = 0 ∧ O = ∅)) (V : RA.View A) (m : Mem A) :
    Same (start _ C flipCas V) m (start _ C (primitive (tested A)) V) m :=
  CASContinuation.flipCas_context V m C (fun c => hn (child_level _ h live c))

/-- Numerical choice in the unmodified atomic signature. -/
theorem number_context {σ : RAV.Atomic.sig.Ty} {Ax : CAx (iThr A)}
    {C : Context (standard A) (.arr (.base .val)) (.arr σ)}
    {Q : CAssn (iThr A) [σ]} {G : CAssn (iThr A) []}
    {n : WithTop ℕ} {O : Finset ℕ}
    (h : At (standard A) Ax (Designated.Ref.obsA (iThr A) [] n O) φ C Q ψ G)
    (live : (G.sat .unit).Nonempty) (hn : ¬ (n = 0 ∧ O = ∅)) (V : RA.View A) (m : Mem A) :
    Same (start _ C number V) m (start _ C pick V) m :=
  CASContinuation.number_context V m C (fun c => hn (child_level _ h live c))

/-- A real child position at level zero. The parent retains its whole assertion. -/
theorem joined_der (Ax : CAx P.threads) (τ : P.sig.Ty) (G : CAssn P.threads []) :
    At P Ax (Designated.Ref.obsA P.threads [] 0 ∅) Fx.one (joined P τ) G.wk Fx.one G :=
  Proofs.joined_der P Ax τ G

/-- Among obligation-only inputs this obstruction is exact. -/
theorem child_iff (Ax : CAx P.threads) (τ : P.sig.Ty) (n : WithTop ℕ) (O : Finset ℕ)
    (V : RA.View A) (m : Mem A) :
    (∃ (σ : P.sig.Ty) (C : Context P (.arr τ) (.arr σ)) (G : CAssn P.threads [])
        (Q : CAssn P.threads [σ]) (φ ψ : Fx),
      At P Ax (Designated.Ref.obsA P.threads [] n O) φ C Q ψ G ∧
      Initial P G V m ∧ InChild P (.arr τ) C) ↔ n = 0 ∧ O = ∅ := by
  constructor
  · rintro ⟨_, _, _, _, _, _, h, live, pos⟩; exact child_level P h live.live pos
  · rintro ⟨rfl, rfl⟩; exact ⟨_, _, _, _, _, _, joined_der P Ax τ _, Initial.main P V m, .fork⟩

end
end SSA.CASTypedContext
