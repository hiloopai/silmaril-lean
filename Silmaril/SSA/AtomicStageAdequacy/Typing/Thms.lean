module

public import Silmaril.SSA.AtomicStageAdequacy.Stage.Thms

/-! Compose Neel Krishnaswami's typed stage soundness with framed
adequacy on the physical RA and strong SC schedulers. -/

public section
namespace Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.Nom SSA.RAV.Atomic SSA.SepAlg SSA.Designated.Ref
open SSA.Designated.RAV.Atomic (interp aSpecs)
open scoped ProdAlg

variable {𝔸 Fam : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]
  {N : sig.ThrDes} {T : ThrModel (interp 𝔸 Fam) N} [Nonempty T.Fml]
  {app : Fam → Val 𝔸 → T.Fml}
  {happ : ∀ (π : FinPerm 𝔸) (q : Fam) (v : Val 𝔸), app (π • q) (π • v) = π • app q v}
  {E : CEffAlg T} {Ax : CAx T} {Rl : Bool → SSA.Ref.CRuleD16 → Prop} {μ : Mode}
  (hRo : ¬ Rl false .roInv) (hR : ¬ Rl false .eqEffectReg) (hL : ¬ Rl false .eqEffectLab)
  {Γ : Ctx sig} {ξ : Comp Γ} {l : sig.LTy} {L : LTyR T.parts Γ l}
  {Pre : Set (Heap 𝔸)} {o : Obs}

include hRo hR hL

/-- At each input environment, both schedulers validate a partial
triple. No claims about termination or the effect grade. -/
theorem region {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : E.E Γ}
    (h : SSA.Lockset.Ref.CDerOn (aSpecs T app happ) E Ax Rl (.reg μ L r P ε))
    (γ : (interp 𝔸 Fam).env Γ) (hp : ∀ w ∈ Pre, (((w, emp), emp), o) ∈ P.sat γ) :
    Triples (r.den γ) Pre (poolPost (L.at γ) o) :=
  valid_triples (SSA.Designated.RAV.Atomic.CDerOn.reg_valid_stage hRo hR hL h γ)
    hp (postSupp_at L γ)

/-- At every label input. Its names are included in the initial
knowledge used by the validity proof. -/
theorem label {k : sig.LTy} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : SSA.Lockset.Ref.CDerOn (aSpecs T app happ) E Ax Rl (.lab μ L t M))
    (γ : (interp 𝔸 Fam).env Γ) (e : (interp 𝔸 Fam).lab k)
    (hp : ∀ w ∈ Pre, (((w, emp), emp), o) ∈ M.at γ e) :
    Triples (t.den γ e) Pre (poolPost (L.at γ) o) :=
  valid_triples (SSA.Designated.RAV.Atomic.CDerOn.lab_valid_stage hRo hR hL h γ e)
    hp (postSupp_at L γ)

/-- The closed arrow case of cas.md §8.2 item 11, with the
standard initial obligation token. Reuse Krishnaswami’s closed
RA result and its machine-independent predicate exitQ. -/
theorem closed {A : sig.Ty} {Q : CAssn T [A]} {φ : Fx} {r : CTm T [] .nil (.arr A) .reg}
    {P : CAssn T []} {ε : E.E []}
    (h : SSA.Lockset.Ref.CDerOn (aSpecs T app happ) E Ax Rl (.reg μ (.arr A Q φ) r P ε))
    (hp : ∀ w ∈ Pre, (((w, emp), emp), Obs.obs ⊤ ∅) ∈ P.sat ()) :
    Triples (r.den ()) Pre (exitQ Q (Obs.obs ⊤ ∅)) :=
  triples_of_ra (SSA.Designated.RAV.Atomic.CDerOn.run_triple_atomic hRo hR hL h hp)
    (supports_poolPost (postSupp_at (.arr A Q φ : LTyR T.parts [] (.arr A)) ()) (Obs.obs ⊤ ∅))

end Silmaril.SSA.AtomicStageAdequacy
