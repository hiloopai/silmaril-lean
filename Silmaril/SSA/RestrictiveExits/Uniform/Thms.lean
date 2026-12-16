module

public import Silmaril.SSA.RestrictiveExits.Uniform.Defs
import Silmaril.Proofs.SSA.RestrictiveExits.Uniform.Reduction
import Silmaril.Proofs.SSA.RestrictiveExits.Uniform.Measured
import Silmaril.Proofs.SSA.RestrictiveExits.Uniform.Scheduler
import Silmaril.Proofs.SSA.RestrictiveExits.Uniform.Stages

/-!
# Pure uniformity and threaded S8 on Neel Krishnaswami's standard heap

See `docs/projects/compilers/ssa-uniform-exits.md` for scope and examples.
-/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Uniform

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg
open ConcurrentSyntax (BasicEq)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}
  {Sg : Specs I} {B : S.Ty} {E : CEffAlg T} {Ax : CAx T} {b : Bool}

section Generic

variable {L : LTyR T.parts Γ l} {M : Refinement T Γ p} {u v : LTm S Γ l p}

/-- Full λ_lab equality acts identically on all exit families, including
non-equivariant ones. No precision or validity condition is needed here. -/
theorem wp_equal (a : LEqv u v) (γ : I.env Γ) (Q : Family T (I.lab l)) :
    wp Sg B (u.emb T) γ Q = wp Sg B (v.emb T) γ Q :=
  Arguments.wp_equal a γ Q

/-- The same ghost sort works in both directions. -/
theorem admits_iff (a : LEqv u v) :
    Admits Sg B L (u.emb T) M ↔ Admits Sg B L (v.emb T) M :=
  ⟨Arguments.transfer a, Arguments.transfer a.symm⟩

/-- Once the identity-adapter loop comparison is known, no other step
requires an additional hypothesis on the path or the specifications. -/
theorem lift_of_loop (hyp : LoopS8 Sg E Ax b) (a : LEqv u v) (d : Admits Sg B L (u.emb T) M) :
    CEq Sg E Ax b (equation L u v M) :=
  Arguments.derive hyp a d

/-- Necessity already follows from the two-sided region question. -/
theorem loop_of_region (hyp : RegionS8 Sg E Ax b) : LoopS8 Sg E Ax b :=
  Arguments.necessary hyp

/-- In any substitution-closed theory an admitted basic rewrite works
in every typed threaded context, including a fork's child. -/
theorem in_context {r s : Reg S Γ l} {P : CAssn T Γ} {J : CCtxJ T Γ l} {R : CRule → Prop}
    (closed : CLaw.SubstClosed E Ax) (ctx : CCtxDer Sg E Ax R L P J)
    (a : BasicEq r s) (d : Admits Sg B L (r.emb T) P) :
    CEq Sg E Ax b (J.eq (r.emb T) (s.emb T)) :=
  CCtxDer.cong_cDer closed (lift a d) ctx

/-- In the precise fragment, obtain admission from the machine and one
typing. Only the actions of the original hole need to realize their posts. -/
theorem realized_context {r s : Reg S Γ l} {P : CAssn T Γ} {J : CCtxJ T Γ l} {R : CRule → Prop}
    {μ : Mode} {ε : E.E Γ}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ l} {K : LTyR T.parts Γ l} {r s P},
      Ax K r s P → CValidReg K r P → CValidReg K s P → TEqAt K r s P)
    (closed : CLaw.SubstClosed E Ax) (ctx : CCtxDer Sg E Ax R L P J) (a : BasicEq r s)
    (ok : ConcurrentSyntax.Within (Realizes Sg) r) (d : CDer Sg E Ax (.reg μ L (r.emb T) P ε)) :
    CEq Sg E Ax b (J.eq (r.emb T) (s.emb T)) :=
  in_context closed ctx a (realized_on hE hI hW1 hW2 hL hLP hSg hAx ok ⟨ε, d.toOn⟩).choose_spec

end Generic

section Variant

variable {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {O : S.Ty}
  {s : Lbl S Γ l k} {h : Lbl S Γ n m} {t : Lbl S Γ (.prod k m) m}
  {u : Lbl S Γ (.prod k n) n} {M : LTyR T.parts (O :: Γ) m}
  {ρ : T.parts.ty O → T.parts.ty O → Prop}
  {equi : ∀ (π : FinPerm 𝔸) i j, ρ i j → ρ (π • i) (π • j)}

/-- For arbitrary specifications, admission of the comparison suffices.
The commuting square is basic, and the comparison need not be pure. -/
theorem measured (a : BasicEq (t.ssubst (route k h)) (h.ssubst u))
    (d : Admits Sg B L ((h.ssubst (.fix s u)).emb T) M.ex)
    (wf : WellFounded ρ) (ds : CDer Sg E Ax (.lab .part L (s.emb T) K))
    (dec : CDer Sg E Ax (.lab .part (.prod K.wk (M.lower ρ equi)) (t.emb T).wk M)) :
    CDer Sg E Ax (.eqLab b L ((LTm.fix s t).emb T) ((h.ssubst (.fix s u)).emb T) M.ex) :=
  Arguments.measured a d wf ds dec

end Variant

open _root_.SSA.Std

variable {Γ : Ctx sig} {l k m n : sig.LTy} {O : sig.Ty}
  {L : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {s : Lbl sig Γ l k} {h : Lbl sig Γ n m} {t : Lbl sig Γ (.prod k m) m}
  {u : Lbl sig Γ (.prod k n) n} {M : LTyR (thr 𝔸).parts (O :: Γ) m}
  {ρ : (thr 𝔸).parts.ty O → (thr 𝔸).parts.ty O → Prop}
  {equi : ∀ (π : FinPerm 𝔸) i j, ρ i j → ρ (π • i) (π • j)}

/-- Exact remaining obligation in the pinned instance, separately for each flag. -/
theorem heap_iff :
    RegionS8 (specs 𝔸) (eff 𝔸) (ax 𝔸) b ↔ LoopS8 (specs 𝔸) (eff 𝔸) (ax 𝔸) b :=
  ⟨loop_of_region, fun hyp _ _ _ _ _ _ a d _ =>
    lift_of_loop hyp a (Allocating.heap_admits d).choose_spec⟩

/-- Requiring the *same* partial grade on both sides gives the same
question. It is enough to test the common unconstrained grade. -/
theorem heap_common_grade :
    (∀ {Δ j} {r r' : Reg sig Δ j} {N : LTyR (thr 𝔸).parts Δ j} {P : CAssn (thr 𝔸) Δ},
      LEqv r r' →
      CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part N (r.emb (thr 𝔸)) P Fx.none) →
      CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part N (r'.emb (thr 𝔸)) P Fx.none) →
      CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b N (r.emb (thr 𝔸)) (r'.emb (thr 𝔸)) P)) ↔
    LoopS8 (specs 𝔸) (eff 𝔸) (ax 𝔸) b :=
  ⟨fun a => heap_iff.mp fun {_ _ _ _ _ _} e d d' =>
    a e (.subEffectReg _ d.choose_spec (Fx.le_none _)) (.subEffectReg _ d'.choose_spec (Fx.le_none _)),
    fun a _ _ _ _ _ _ e d d' => heap_iff.mpr a e ⟨_, d⟩ ⟨_, d'⟩⟩

/-- Derive the typing of every intermediate region, with an existential
partial grade. The initial typing may be total or partial. -/
theorem heap_reg {r r' : Reg sig Γ l} {P : CAssn (thr 𝔸) Γ} {μ : Mode} {ε : (eff 𝔸).E Γ}
    (a : LEqv r r') (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (r.emb (thr 𝔸)) P ε)) :
    Typed (specs 𝔸) (eff 𝔸) (ax 𝔸) L r' P :=
  type_reg ((admits_iff a).mp (Allocating.heap_on (u := r) ⟨ε, d.toOn⟩).choose_spec)

/-- Preserve the input assertions of a label. The new typing need not
promise read-only behavior, determinism or nonblocking. -/
theorem heap_lab {s' : Lbl sig Γ l k} {μ : Mode} (a : LEqv s s')
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab μ L (s.emb (thr 𝔸)) K)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part L (s'.emb (thr 𝔸)) (K.set .none)) :=
  type_lab ((admits_iff a).mp (Allocating.heap_on (u := s) d.toOn).choose_spec)

/-- One standard heap typing of either mode suffices for a basic rewrite
inside a typed threaded context. The side derivations can use all rules. -/
theorem heap_context {r r' : Reg sig Γ l} {P : CAssn (thr 𝔸) Γ} {μ : Mode} {ε : (eff 𝔸).E Γ}
    {J : CCtxJ (thr 𝔸) Γ l} {R : CRule → Prop}
    (ctx : CCtxDer (specs 𝔸) (eff 𝔸) (ax 𝔸) R L P J)
    (a : BasicEq r r') (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ L (r.emb (thr 𝔸)) P ε)) :
    CEq (specs 𝔸) (eff 𝔸) (ax 𝔸) b (J.eq (r.emb (thr 𝔸)) (r'.emb (thr 𝔸))) :=
  in_context (CLaw.substClosed ax_substClosed) ctx a (Allocating.heap_on (u := r) ⟨ε, d.toOn⟩).choose_spec

/-- The adapter and decreasing first body suffice. The second loop needs
no measure or typing. Its comparison recovers all original promises. -/
theorem heap_measured (hp : h.Pure) (a : BasicEq (t.ssubst (route k h)) (h.ssubst u))
    (wf : WellFounded ρ)
    (ds : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part L (s.emb (thr 𝔸)) K))
    (dec : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.lab .part (.prod K.wk (M.lower ρ equi)) (t.emb (thr 𝔸)).wk M)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.eqLab b L ((LTm.fix s t).emb (thr 𝔸)) ((h.ssubst (.fix s u)).emb (thr 𝔸)) M.ex) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part L ((h.ssubst (.fix s u)).emb (thr 𝔸)) M.ex) :=
  Arguments.heap_measured hp a wf ds dec

/-- Add or remove a dead component of a measured loop. The extra
component can be arbitrary, including a self-loop. -/
theorem heap_dead (extra : Lbl sig Γ (.prod k (.prod m n)) n)
    (wf : WellFounded ρ)
    (ds : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part L (s.emb (thr 𝔸)) K))
    (dec : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.lab .part (.prod K.wk (M.lower ρ equi)) (t.emb (thr 𝔸)).wk M)) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.eqLab b L ((LTm.fix s t).emb (thr 𝔸)) ((LTm.fst (.fix s (.pair (LTm.dropR t) extra))).emb (thr 𝔸)) M.ex) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part L ((LTm.fst (.fix s (.pair (LTm.dropR t) extra))).emb (thr 𝔸)) M.ex) :=
  heap_measured (h := .fst .stoup) (u := .pair (LTm.dropR t) extra) (.fst .stoup)
    (.symm (by decide) (.fst_pair (by decide) _ _)) wf ds dec

namespace Scheduler

/-- Unrefined equality follows by pure uniformity. -/
theorem dead_entry : LEqv one two := Arguments.dead_entry

/-- The input is arbitrary, including the exact empty heap and tokens. -/
theorem both (P : CAssn (thr 𝔸) []) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part .top (one.emb (thr 𝔸)) P Fx.none) ∧
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part .top (two.emb (thr 𝔸)) P Fx.none) :=
  Arguments.both P

/-- Even a λ_lab rewrite of the weakened live body cannot give a decreasing
variant on a nonempty domain. This does not exclude equational detours. -/
theorem no_variant {O : sig.Ty} {M : LTyR (thr 𝔸).parts [O] (.arr .unit)}
    {ρ : (thr 𝔸).parts.ty O → (thr 𝔸).parts.ty O → Prop}
    {equi : ∀ (π : FinPerm 𝔸) i j, ρ i j → ρ (π • i) (π • j)}
    {v : Lbl sig [O] (.prod .top (.arr .unit)) (.arr .unit)} (a : LEqv v body.wk)
    (wf : WellFounded ρ)
    (d : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.lab .part (.prod .top (M.lower ρ equi)) (v.emb (thr 𝔸)) M)) :
    M.ex.at () () = ∅ :=
  Arguments.no_variant a wf d

end Scheduler

namespace Stages

/-- A two-entry measured loop with any exit that accepts the input resource. -/
theorem remove_dead (P : CAssn (thr 𝔸) Γ) (Q : CAssn (thr 𝔸) (.unit :: Γ)) (φ : Fx)
    (exit : ∀ γ, P.sat γ ⊆ Q.sat (γ, ())) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b (.arr .unit Q φ)
      (short.emb (thr 𝔸)) (padded.emb (thr 𝔸)) P) :=
  Arguments.stages P Q φ exit

/-- Rewrite after joining a thread. Keep its transferred resource and the
entire frame at the exit. This uses thread congruence at either flag. -/
theorem joined (v : Tm sig .pure Γ (.base .tid)) (Q : FmlIn (thr 𝔸) Γ)
    (F : CAssn (thr 𝔸) Γ) (φ : Fx) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b (.arr .unit (Q.assn.star F).wk φ)
      (.join v (short.emb (thr 𝔸))) (.join v (padded.emb (thr 𝔸))) ((handle v Q).star F)) :=
  .congJoin (remove_dead _ _ φ (fun _ => Set.Subset.rfl))

end Stages

end Silmaril.SSA.RestrictiveExits.Uniform
