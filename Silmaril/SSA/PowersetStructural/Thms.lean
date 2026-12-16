module

public import Silmaril.SSA.PowersetStructural.Defs
public import Silmaril.SSA.AssertionPowerset.HeapDerived.Thms
public import Silmaril.SSA.PowersetC1.HeapLaws
import Silmaril.Proofs.SSA.PowersetStructural.Leaves
import Silmaril.Proofs.SSA.PowersetStructural.Stoup
import Silmaril.Proofs.SSA.PowersetStructural.Data

/-! # Finite structural rules for Neel Krishnaswami's powerset SSA

New Silmaril proofs about `notes/lab-assertions-powerset.md` §7.1.
See `NOTICES/KrishnaswamiSSA` for attribution and revision.
-/

public section

namespace Silmaril.SSA.PowersetStructural

open _root_.SSA AssertionPowerset PowersetC1.Finite PowersetNormal PowersetFrame

section Data

universe u
variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S} {I : Type u}
    {Γ Δ Θ : Ctx S} {L : S.LTy} {P : S.CTy} {A : S.Ty}
    {t s : LTm S Γ L P} {U : Pred C I Γ P} {Q : Pred C I Γ (.lab L)}
    {Ax : Leaves.{u} C}

/-! ## S2 and S3. Reindex the whole judgement -/

@[simp] theorem pull_id (U : Pred C I Γ P) : pull (.id Γ) U = U :=
  Proofs.pull_id U

theorem pull_comp (σ : Subst Γ Δ) (τ : Subst Δ Θ) (U : Pred C I Γ P) :
    pull (σ.comp τ) U = pull τ (pull σ U) :=
  Proofs.pull_comp σ τ U

theorem pull_ofRen (ρ : Ren Γ Δ) (U : Pred C I Γ P) :
    pull (.ofRen ρ) U = fun i δ => U i (C.interp.ren ρ δ) :=
  Proofs.pull_ofRen ρ U

@[simp] theorem pull_wk (U : Pred C I Γ P) : pull (.wk (A := A)) U = extend U :=
  Proofs.pull_wk U

theorem pull_one (v : Tm S .pure Γ A) (U : Pred C I (A :: Γ) P) :
    pull ((Subst.id Γ).cons v) U = fun i γ => U i (γ, C.interp.interpP v γ) :=
  Proofs.pull_one v U

/-- Substitution below a binder keeps the newly introduced value. -/
theorem pull_lift (σ : Subst Γ Δ) (U : Pred C I (A :: Γ) P) :
    pull σ.lift U = fun i δ => U i (C.interp.subst σ δ.1, δ.2) :=
  Proofs.pull_lift σ U

theorem pull_frame (σ : Subst Γ Δ) (U : Pred C I Γ P) (F : I → C.Env Γ → Set H) :
    pull σ (framed U F) = framed (pull σ U) (fun i δ => F i (C.interp.subst σ δ)) :=
  rfl

/-- A single instruction witness works uniformly for all results.
Even input-dependent ghost types are allowed. -/
theorem witness_subst (σ : Subst Γ Δ) {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    (a : Witness C I f v) :
    ∃ b : Witness C I f (v.subst σ), b.pre = pull σ a.pre ∧ b.post = pull σ.lift a.post :=
  Proofs.witness_subst σ a

/-- An unconditional reduction remains a single reduction. -/
theorem plain_subst (σ : Subst Γ Δ) (p : Spec.Plain t s) : Spec.Plain (t.subst σ) (s.subst σ) :=
  Proofs.plain_subst σ p

/-- Simultaneous substitution in a finite typing, with no condition
on the action contracts. -/
theorem typing_subst (σ : Subst Γ Δ) (d : Typing C t U Q) :
    Typing C (t.subst σ) (pull σ U) (pull σ Q) :=
  Proofs.typing_subst σ d

/-- Simultaneous substitution in an arbitrary finite equation. The
leaves must permit value substitution. They need not permit framing. -/
theorem proof_subst (closed : SubstClosed C Ax) (σ : Subst Γ Δ) (e : Proof C Ax t s U Q) :
    Proof C Ax (t.subst σ) (s.subst σ) (pull σ U) (pull σ Q) :=
  Proofs.proof_subst closed σ e

theorem typing_ren (ρ : Ren Γ Δ) (d : Typing C t U Q) :
    Typing C (t.ren ρ) (fun i δ => U i (C.interp.ren ρ δ)) (fun i δ => Q i (C.interp.ren ρ δ)) := by
  simpa only [LTm.subst_ofRen, pull_ofRen] using typing_subst (.ofRen ρ) d

theorem proof_ren (closed : SubstClosed C Ax) (ρ : Ren Γ Δ) (e : Proof C Ax t s U Q) :
    Proof C Ax (t.ren ρ) (s.ren ρ) (fun i δ => U i (C.interp.ren ρ δ)) (fun i δ => Q i (C.interp.ren ρ δ)) := by
  simpa only [LTm.subst_ofRen, pull_ofRen] using proof_subst closed (.ofRen ρ) e

theorem typing_wk (d : Typing C t U Q) : Typing C (t.wk (B := A)) (extend U) (extend Q) := by
  simpa only [LTm.subst_wk, pull_wk] using typing_subst (.wk (A := A)) d

/-- S2 for a fresh data variable of any sort, including an empty sort. -/
theorem proof_wk (closed : SubstClosed C Ax) (e : Proof C Ax t s U Q) :
    Proof C Ax (t.wk (B := A)) s.wk (extend U) (extend Q) := by
  simpa only [LTm.subst_wk, pull_wk] using proof_subst closed (.wk (A := A)) e

variable {a b : LTm S (A :: Γ) L P} {W : Pred C I (A :: Γ) P} {R : Pred C I (A :: Γ) (.lab L)}

theorem typing_subst₁ (v : Tm S .pure Γ A) (d : Typing C a W R) :
    Typing C (a.subst₁ v) (fun i γ => W i (γ, C.interp.interpP v γ))
      (fun i γ => R i (γ, C.interp.interpP v γ)) := by
  simpa only [LTm.subst₁, pull_one] using typing_subst ((Subst.id Γ).cons v) d

/-- S3 with both refinements specialized at the given pure value. -/
theorem proof_subst₁ (closed : SubstClosed C Ax) (v : Tm S .pure Γ A) (e : Proof C Ax a b W R) :
    Proof C Ax (a.subst₁ v) (b.subst₁ v) (fun i γ => W i (γ, C.interp.interpP v γ))
      (fun i γ => R i (γ, C.interp.interpP v γ)) := by
  simpa only [LTm.subst₁, pull_one] using proof_subst closed ((Subst.id Γ).cons v) e

end Data

section Leaves

open HeapTheory Relation

universe v
variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S} {I : Type v} {Γ : Ctx S} {L : S.LTy}
    {r s : Reg S Γ L} {U : Pred C I Γ .reg} {Q : Pred C I Γ (.lab L)} {Ax : Leaves.{v} C}

/-! ## Signature and heap equations (§4.7) -/

theorem declared (e : Ax r s U Q) : Instances C Ax r s U Q :=
  Proofs.declared e

/-- Composing substitutions instantiates the same declared axiom. -/
theorem instances_closed (C : Spec H S) (Ax : Leaves.{v} C) :
    SubstClosed C (Instances C Ax) :=
  Proofs.instances_closed C Ax

theorem instances_iff (closed : SubstClosed C Ax) : Instances C Ax r s U Q ↔ Ax r s U Q :=
  Proofs.instances_iff closed

/-- Pointwise footprint schemas can also be used as leaves. A change
of specialized endpoint must preserve the same footprint. -/
theorem schemas_closed (A : C.Schemas)
    (change : ∀ {L} {p q p' q' : C.Point L} {F},
      Spec.Step p' p → Spec.Step q' q → A p q F → A p' q' F) :
    SubstClosed C (fromSchemas.{v} C A) :=
  Proofs.schemas_closed A change

variable (D : Data) [DecidableEq D.Loc] {L : D.sig.LTy} {p q p' q' : D.spec.Point L}
    {F : Set D.State}

/-- Each of the six heap equations and independent action exchange
survives changes of specialization of both endpoints. -/
theorem heap_change (l : Law D p q F) (r : EqvGen Spec.Step p' p) (s : EqvGen Spec.Step q' q) :
    Law D p' q' F :=
  Proofs.heap_change D l r s

/-- Together with `PowersetFrame.schemas_stable`, this discharges
the two closure conditions for the heap. -/
theorem heap_closed : SubstClosed D.spec (fromSchemas.{v} D.spec (Law D)) :=
  Proofs.heap_closed D

/-- The larger leaf family used to separate the guarded system from
finite powerset equality is also closed under substitution. -/
theorem uniform_closed (c : PowersetC1.Call D) :
    SubstClosed (PowersetC1.spec D c) (fromSchemas.{v} (PowersetC1.spec D c) (PowersetC1.uniform D c)) :=
  Proofs.uniform_closed D c

/-- The initial example of the powerset note, with one proof even
for infinitely many addresses and contents. The exit can record
the cell at the address with its returned value. -/
theorem known_read {Γ : Ctx D.sig} (l : Tm D.sig .pure Γ D.addr) (v : Tm D.sig .pure Γ D.value) :
    Proof D.spec (fromSchemas D.spec (Law D)) (I := Unit) (load D l) (.app .stoup v)
      (fun _ γ _ => {Heap.cell (D.spec.interp.interpP l γ) (D.spec.interp.interpP v γ)})
      (fun _ γ x => {Heap.cell (D.spec.interp.interpP l γ) x}) :=
  Proofs.known_read D l v

/-- A label that reads the cell again can pass on the received value instead. -/
theorem read_label {Γ : Ctx D.sig} (l : Tm D.sig .pure Γ D.addr) :
    Proof D.spec (fromSchemas D.spec (Law D)) (I := Unit)
      (.lam (load D (l.wk (B := D.value)))) .stoup
      (fun _ γ x => {Heap.cell (D.spec.interp.interpP l γ) x})
      (fun _ γ x => {Heap.cell (D.spec.interp.interpP l γ) x}) :=
  Proofs.read_label D l

end Leaves

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S} {I : Type}
    {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} {r s : LTm S Γ M P} {u v : Lbl S Γ L M}
    {U : Pred C I Γ P} {K : Pred C I Γ (.lab M)} {Q : Pred C I Γ (.lab L)}
    {Ax : Leaves.{0} C} {effects : Bool}

/-- S2–S3 with normal typings. -/
theorem normal_subst (G : Ghosts C) {Δ : Ctx S} (σ : Subst Γ Δ) (d : Normal C r U K) :
    Normal C (r.subst σ) (pull σ U) (pull σ K) :=
  Proofs.normal_subst G σ d

/-- Preserve the absence of structural framing and the choice between
pure uniformity and arbitrary typed simulation. -/
theorem free_subst (G : Ghosts C) (closed : SubstClosed C Ax) {Δ : Ctx S} (σ : Subst Γ Δ)
    (e : Free C Ax effects r s U K) :
    Free C Ax effects (r.subst σ) (s.subst σ) (pull σ U) (pull σ K) :=
  Proofs.free_subst G closed σ e

theorem free_wk (G : Ghosts C) (closed : SubstClosed C Ax) {A : S.Ty}
    (e : Free C Ax effects r s U K) : Free C Ax effects (r.wk (B := A)) s.wk (extend U) (extend K) := by
  simpa only [LTm.subst_wk, pull_wk] using free_subst G closed (.wk (A := A)) e

theorem free_subst₁ (G : Ghosts C) (closed : SubstClosed C Ax) {A : S.Ty}
    {a b : LTm S (A :: Γ) M P} {W : Pred C I (A :: Γ) P} {R : Pred C I (A :: Γ) (.lab M)}
    (z : Tm S .pure Γ A) (e : Free C Ax effects a b W R) :
    Free C Ax effects (a.subst₁ z) (b.subst₁ z) (fun i γ => W i (γ, C.interp.interpP z γ))
      (fun i γ => R i (γ, C.interp.interpP z γ)) := by
  simpa only [LTm.subst₁, pull_one] using free_subst G closed ((Subst.id Γ).cons z) e

/-! ## S4. Substitution for the stoup -/

/-- The contract transformer of the inserted label gives a single
intermediate refinement for all environments and logical parameters. -/
theorem need_ssubst (r : LTm S Γ M P) (u : Lbl S Γ L M) (Q : Pred C I Γ (.lab L)) :
    need C (r.ssubst u) Q = need C r (need C u Q) :=
  Proofs.need_ssubst r u Q

/-- Normal typing at the largest intermediate domain. -/
theorem normal_ssubst_iff (G : Ghosts C) :
    Normal C (r.ssubst u) U Q ↔ Normal C r U (need C u Q) :=
  Proofs.normal_ssubst_iff G

/-- Finite substitution and splitting, for regions and labels. -/
theorem typing_ssubst_iff (G : Ghosts C) :
    Typing C (r.ssubst u) U Q ↔ ∃ K, Typing C r U K ∧ Typing C u K Q :=
  Proofs.typing_ssubst_iff G

/-- The receiving and inserted typings may both use structural framing. -/
theorem typing_ssubst (G : Ghosts C) (body : Typing C r U K) (label : Typing C u K Q) :
    Typing C (r.ssubst u) U Q :=
  (typing_ssubst_iff G).mpr ⟨K, body, label⟩

/-- S4 for two varying terms, in one finite proof with the original
signature leaves. Neither substitution nor frame closure is needed. -/
theorem proof_ssubst (G : Ghosts C) (body : Proof C Ax r s U K) (labels : Proof C Ax u v K Q) :
    Proof C Ax (r.ssubst u) (s.ssubst v) U Q :=
  Proofs.proof_ssubst G body labels

/-- Use a fixed typed label on both sides of the receiver equation. -/
theorem proof_ssubst_same (G : Ghosts C) (body : Proof C Ax r s U K) (label : Typing C u K Q) :
    Proof C Ax (r.ssubst u) (s.ssubst u) U Q :=
  proof_ssubst G body (.refl label)

/-- Both endpoints have normal typings even with effectful simulation. -/
theorem free_endpoints (G : Ghosts C) (e : Free C Ax effects r s U K) :
    Normal C r U K ∧ Normal C s U K :=
  Proofs.free_endpoints G e

/-- Both equations have no frame rules. Preserve this restriction
and the chosen simulation flag without any hypothesis on the leaves. -/
theorem free_ssubst (G : Ghosts C) (body : Free C Ax effects r s U K)
    (labels : Free C Ax effects u v K Q) : Free C Ax effects (r.ssubst u) (s.ssubst v) U Q :=
  Proofs.free_ssubst G body labels

/-- Only the receiver equation must already be frame-free. S5 removes
framing from the inserted equation when the leaves permit framing. -/
theorem free_ssubst_of_proof (G : Ghosts C) (fr : Stable C Ax) (body : Free C Ax effects r s U K)
    (labels : Proof C Ax u v K Q) : Free C Ax effects (r.ssubst u) (s.ssubst v) U Q :=
  free_ssubst G body (remove G fr labels)

/-- A fixed inserted term may have a framed typing even without
frame closure of the equation leaves. -/
theorem free_ssubst_same (G : Ghosts C) (body : Free C Ax effects r s U K) (label : Typing C u K Q) :
    Free C Ax effects (r.ssubst u) (s.ssubst u) U Q :=
  free_ssubst G body (.refl ((finite_iff_normal G).mp label))

end Silmaril.SSA.PowersetStructural
