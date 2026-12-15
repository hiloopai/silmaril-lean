module

public import Silmaril.SSA.Krishnaswami.Std.Model.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Std.Model

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Model.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg Heap

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## (I8): the machine is equivariant -/

/-- The machine is equivariant. -/
theorem equivariant : (mach 𝔸).Equivariant :=
  proof_equivariant

/-! ## (I8): the machine invents no name -/

/-- The machine invents no name. -/
theorem noInvent : (mach 𝔸).NoInvent :=
  proof_noInvent

/-! ## (W2) -/

/-- (W2) for heaps: a part that is moved off the names of a state, to names that are new to
both, is still compatible with the state. -/
theorem w2 : NomSepAlg.W2 𝔸 (Heap 𝔸) :=
  proof_w2

/-! ## (I9): every action is local -/

theorem read_ne_none {l : 𝔸} {h : Heap 𝔸} (h0 : (mach 𝔸).step ⟨SEOp.read, l⟩ h ≠ none) :
    ∃ v, h.val l = some v :=
  proof_read_ne_none h0

theorem read_mem {l : 𝔸} {w w' : Heap 𝔸} {v b : Val 𝔸} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))} (e : w.val l = some v)
    (hstep : (mach 𝔸).step ⟨SEOp.read, l⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ b = v ∧ w' = w :=
  proof_read_mem e hstep hmem hsub

theorem localAct_read (l : 𝔸) : (mach 𝔸).LocalAct ⟨SEOp.read, l⟩ :=
  proof_localAct_read l

theorem write_ne_none {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸}
    (h0 : (mach 𝔸).step ⟨SEOp.write, (l, v)⟩ h ≠ none) : l ∈ h.dom :=
  proof_write_ne_none h0

theorem write_mem {l : 𝔸} {w w' : Heap 𝔸} {v : Val 𝔸} {b : PUnit} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (PUnit × Heap 𝔸))} (hl : l ∈ w.dom)
    (hstep : (mach 𝔸).step ⟨SEOp.write, (l, v)⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ w' = w.set l v :=
  proof_write_mem hl hstep hmem hsub

theorem localAct_write (l : 𝔸) (v : Val 𝔸) : (mach 𝔸).LocalAct ⟨SEOp.write, (l, v)⟩ :=
  proof_localAct_write l v

/-- What an outcome of `alloc` is: the name is new to the heap and to the value. -/
theorem alloc_mem {w w' : Heap 𝔸} {v : Val 𝔸} {b : 𝔸} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (𝔸 × Heap 𝔸))}
    (hstep : (mach 𝔸).step ⟨SEOp.alloc, v⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) (hdv : Disjoint B (supp v)) (hdw : Disjoint B (supp w)) :
    B = {b} ∧ b ∉ supp w ∧ b ∉ supp v ∧ w' = w.set b v :=
  proof_alloc_mem hstep hmem hsub hdv hdw

theorem supp_alloc (v : Val 𝔸) :
    supp (𝔸 := 𝔸) (⟨SEOp.alloc, v⟩ : (asig 𝔸).Act) = supp v :=
  proof_supp_alloc v

theorem localAct_alloc (v : Val 𝔸) : (mach 𝔸).LocalAct ⟨SEOp.alloc, v⟩ :=
  proof_localAct_alloc v

theorem free_ne_none {l : 𝔸} {h : Heap 𝔸}
    (h0 : (mach 𝔸).step ⟨SEOp.free, l⟩ h ≠ none) : l ∈ h.dom :=
  proof_free_ne_none h0

theorem free_mem {l : 𝔸} {w w' : Heap 𝔸} {b : PUnit} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (PUnit × Heap 𝔸))} (hl : l ∈ w.dom)
    (hstep : (mach 𝔸).step ⟨SEOp.free, l⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ w' = w.erase l :=
  proof_free_mem hl hstep hmem hsub

theorem localAct_free (l : 𝔸) : (mach 𝔸).LocalAct ⟨SEOp.free, l⟩ :=
  proof_localAct_free l

/-- Every action of the machine is local: (I9). -/
theorem localAct : ∀ a : (asig 𝔸).Act, (mach 𝔸).LocalAct a :=
  proof_localAct

end Std

end SSA
