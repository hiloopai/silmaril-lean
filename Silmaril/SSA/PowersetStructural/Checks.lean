module

public import Silmaril.SSA.PowersetStructural.Thms

/-! # Finite heap rewrites under binders and frames

Clients of the S2–S4 theorems for Neel Krishnaswami's historical
powerset calculus. See `NOTICES/KrishnaswamiSSA`.
-/

namespace Silmaril.SSA.PowersetStructural.Examples

open _root_.SSA AssertionPowerset HeapTheory PowersetC1.Finite PowersetNormal PowersetFrame

variable (D : Data) [DecidableEq D.Loc] {Γ : Ctx D.sig}

private noncomputable abbrev entry (l : Tm D.sig .pure Γ D.addr) (v : Tm D.sig .pure Γ D.value) :
    Pred D.spec Unit Γ .reg :=
  fun _ γ _ => {Heap.cell (D.spec.interp.interpP l γ) (D.spec.interp.interpP v γ)}

private noncomputable abbrev exit (l : Tm D.sig .pure Γ D.addr) :
    Pred D.spec Unit Γ (.lab (.arr D.value)) :=
  fun _ γ x => {Heap.cell (D.spec.interp.interpP l γ) x}

variable (l : Tm D.sig .pure Γ D.addr) (v : Tm D.sig .pure Γ D.value)

/-- S2. Introduce a new address without constraining it or changing
the relationship between the returned value and the stored value. -/
example : Proof D.spec (fromSchemas D.spec (Law D)) ((load D l).wk (B := D.addr))
    (.app .stoup v.wk) (extend (entry D l v)) (extend (exit D l)) :=
  proof_wk (heap_closed D) (known_read D l v)

/-- S3. Specialize a proof whose content variable occurs in an
endpoint and in the entry assertion, underneath the read binder. -/
example : Proof D.spec (fromSchemas D.spec (Law D)) (load D l)
    (.app .stoup v) (entry D l v) (exit D l) := by
  have h := proof_subst₁ (heap_closed D) v (known_read D l.wk (.var .z))
  rw [show (load D l.wk).subst₁ v = load D l from LTm.subst₁_wk (load D l) v] at h
  simp only [Tm.wk, Interp.interpP_ren, Interp.ren_wk, Interp.interpP, Interp.var,
    LTm.subst₁, LTm.subst, Tm.subst, Subst.cons, Tm.up_pure] at h
  exact h

/-- S4. Both terms change. The receiver reads once and the inserted
label reads again. Both proofs may end in a structural frame. -/
example (F : Unit → D.spec.Env Γ → Set D.State) :
    Proof D.spec (fromSchemas D.spec (Law D))
      ((load D l).ssubst (.lam (load D l.wk))) (.app .stoup v)
      (framed (entry D l v) F) (framed (exit D l) F) :=
  proof_ssubst (heapGhosts D) (.frame F (known_read D l v)) (.frame F (read_label D l))

/-- Only the receiver has had framing eliminated before insertion.
The result is frame-free, even with the pure uniformity restriction. -/
example (F : Unit → D.spec.Env Γ → Set D.State) :
    Free D.spec (fromSchemas D.spec (Law D)) false
      ((load D l).ssubst (.lam (load D l.wk))) (.app .stoup v)
      (framed (entry D l v) F) (framed (exit D l) F) := by
  have fr : Stable D.spec (fromSchemas D.spec (Law D)) := schemas_stable (Law D)
  have e := remove (effects := false) (heapGhosts D) fr (.frame F (known_read D l v))
  exact free_ssubst_of_proof (heapGhosts D) fr e (.frame F (read_label D l))

end Silmaril.SSA.PowersetStructural.Examples
