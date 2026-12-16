module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Model.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Std.Model

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Model.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Heap

open scoped Pointwise

namespace Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## (I8): the machine is equivariant -/

/-- The machine is equivariant. -/
theorem equivariantD16 : (machD16 𝔸).Equivariant :=
  proof_equivariantD16

/-! ## (I8): the machine invents no name -/

/-- The machine invents no name. -/
theorem noInventD16 : (machD16 𝔸).NoInvent :=
  proof_noInventD16

/-! ## (I9): every action is local -/

theorem read_ne_noneD16 {l : 𝔸} {h : Heap 𝔸} (h0 : (machD16 𝔸).step ⟨SEOpD16.read, l⟩ h ≠ none) :
    ∃ v, h.val l = some v :=
  proof_read_ne_noneD16 h0

theorem read_memD16 {l : 𝔸} {w w' : Heap 𝔸} {v b : Val 𝔸} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸))} (e : w.val l = some v)
    (hstep : (machD16 𝔸).step ⟨SEOpD16.read, l⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ b = v ∧ w' = w :=
  proof_read_memD16 e hstep hmem hsub

theorem localAct_readD16 (l : 𝔸) : (machD16 𝔸).LocalAct ⟨SEOpD16.read, l⟩ :=
  proof_localAct_readD16 l

theorem write_ne_noneD16 {l : 𝔸} {v : Val 𝔸} {h : Heap 𝔸}
    (h0 : (machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ h ≠ none) : l ∈ h.dom :=
  proof_write_ne_noneD16 h0

theorem write_memD16 {l : 𝔸} {w w' : Heap 𝔸} {v : Val 𝔸} {b : PUnit} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (PUnit × Heap 𝔸))} (hl : l ∈ w.dom)
    (hstep : (machD16 𝔸).step ⟨SEOpD16.write, (l, v)⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ w' = w.set l v :=
  proof_write_memD16 hl hstep hmem hsub

theorem localAct_writeD16 (l : 𝔸) (v : Val 𝔸) : (machD16 𝔸).LocalAct ⟨SEOpD16.write, (l, v)⟩ :=
  proof_localAct_writeD16 l v

/-- What an outcome of `alloc` is: the name is new to the heap and to the value. -/
theorem alloc_memD16 {w w' : Heap 𝔸} {v : Val 𝔸} {b : 𝔸} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (𝔸 × Heap 𝔸))}
    (hstep : (machD16 𝔸).step ⟨SEOpD16.alloc, v⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) (hdv : Disjoint B (supp v)) (hdw : Disjoint B (supp w)) :
    B = {b} ∧ b ∉ supp w ∧ b ∉ supp v ∧ w' = w.set b v :=
  proof_alloc_memD16 hstep hmem hsub hdv hdw

theorem supp_allocD16 (v : Val 𝔸) :
    supp (𝔸 := 𝔸) (⟨SEOpD16.alloc, v⟩ : (asigD16 𝔸).Act) = supp v :=
  proof_supp_allocD16 v

theorem localAct_allocD16 (v : Val 𝔸) : (machD16 𝔸).LocalAct ⟨SEOpD16.alloc, v⟩ :=
  proof_localAct_allocD16 v

theorem free_ne_noneD16 {l : 𝔸} {h : Heap 𝔸}
    (h0 : (machD16 𝔸).step ⟨SEOpD16.free, l⟩ h ≠ none) : l ∈ h.dom :=
  proof_free_ne_noneD16 h0

theorem free_memD16 {l : 𝔸} {w w' : Heap 𝔸} {b : PUnit} {B : Finset 𝔸}
    {O : Set (Res 𝔸 (PUnit × Heap 𝔸))} (hl : l ∈ w.dom)
    (hstep : (machD16 𝔸).step ⟨SEOpD16.free, l⟩ w = some O) (hmem : Res.mk B (b, w') ∈ O)
    (hsub : B ⊆ supp (b, w')) : B = ∅ ∧ w' = w.erase l :=
  proof_free_memD16 hl hstep hmem hsub

theorem localAct_freeD16 (l : 𝔸) : (machD16 𝔸).LocalAct ⟨SEOpD16.free, l⟩ :=
  proof_localAct_freeD16 l

/-- Every action of the machine is local: (I9). -/
theorem localActD16 : ∀ a : (asigD16 𝔸).Act, (machD16 𝔸).LocalAct a :=
  proof_localActD16

end Std

end SSA
