module

public import Silmaril.Proofs.SSA.RestrictiveExits.Returns
public import Silmaril.Proofs.SSA.RestrictiveExits.Lift
public import Silmaril.Proofs.SSA.RestrictiveExits.HeapSteps
public import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms

/-! Use the pinned inner soundness theorem only at applications of roInv. -/

public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg
open ConcurrentSyntax (Within)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {p : S.CTy}
  {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {R : CRule → Prop} {μ : Mode}
  {u : LTm S Γ l p} {L : LTyR T.parts Γ l} {M : Refinement T Γ p}

private theorem by_returns {Es : EffSem I}
    (sound : ∀ {j}, CDer Sg 𝓔 Ax j → j.Eff Es) :
    Reinforce Sg 𝓔 Ax R .off (Realizes Sg) := by
  intro Γ l μ B r L P H ε γ w _ h ro ok hp hf hw
  let C : Family T (I.lab l) := fun _ => {w}
  have good : returns C (Tree.bind (tree r γ ()) Tree.ret) w := by
    rw [Tree.bind_ret]
    let D := supp (𝔸 := 𝔸) γ ∪ supp w.1
    have hr := sound h.toCDer .ro ro γ w hp D Finset.subset_union_left Finset.subset_union_right
    refine ⟨D, fun D' e v he => ?_⟩
    obtain ⟨x, eq, _, hv⟩ := hr.ro_ends Finset.subset_union_right D' e v he
    change v = w.1.1 at hv
    exact ⟨x, eq, by change ((v, w.1.2), w.2) = w; rw [hv]⟩
  have hw' := pull C r ok γ Tree.ret _ () ⟨hw, good⟩
  refine mono r γ ?_ () hw'
  rintro e v ⟨⟨hl, _⟩, D, he⟩
  have eq : v = w := he.ret
  subst v
  exact ⟨by rw [LTyR.at_and]; exact ⟨hl, hf⟩, False.elim⟩

theorem realized_on (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hLP : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hAx : ∀ {Γ l} {K : LTyR T.parts Γ l} {r s P},
      Ax K r s P → CValidReg K r P → CValidReg K s P → TEqAt K r s P)
    (ok : Within (Realizes Sg) u) (d : TypedOn Sg 𝓔 Ax R μ L u M) :
    ∃ B, Admits Sg B L (u.emb T) M := by
  have sound {j} (h : CDer Sg 𝓔 Ax j) := (CDer.valid hE hI hW1 hW2 hL hSg
    (EffGens.std hE hI hW1 hL hSg 𝓔) (EqSem.ofTEq T hE hI hW1 hLP)
    (sat_ofTEq_inner hE hI hW1 hL hLP hW2 hAx) (keepsEff_ofTEq hE hI hW1 hL hLP) h).2
  exact admitBy (by_returns sound) (fun _ => id) (fun _ _ _ no => no.elim) ok d

theorem to_full (h : Typed Sg 𝓔 Ax L u M) : TypedOn Sg 𝓔 Ax (fun _ => True) .part L u M := by
  cases p with
  | reg => exact ⟨_, h.choose_spec.toOn⟩
  | lab k => exact h.toOn

private theorem symbols {F G : S.EOp → Prop} (h : ∀ f, F f → G f) (u : LTm S Γ l p) :
    Within F u → Within G u := by
  induction u <;> simp only [Within] <;> first
  | exact id
  | assumption
  | exact And.imp (by assumption) (by assumption)
  | exact And.imp (h _) (by assumption)

open _root_.SSA.Std

theorem heap_on {Γ : Ctx sig} {l : sig.LTy} {p : sig.CTy} {u : LTm sig Γ l p}
    {L : LTyR (thr 𝔸).parts Γ l} {M : Refinement (thr 𝔸) Γ p}
    (ok : Within (fun f => f ≠ SEOp.alloc) u)
    (d : TypedOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R μ L u M) :
    ∃ B, Admits (specs 𝔸) B L (u.emb (thr 𝔸)) M :=
  realized_on equivariant noInvent Heap.w1 w2 localAct (locksPrecise_of_precise thr_precise)
    specs_valid teqAt_ax (symbols heap_steps u ok) d

end Silmaril.SSA.RestrictiveExits.Proofs
