module

public import Silmaril.SSA.Krishnaswami.Thread.Tok.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Tok

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Tok.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace LCell

variable {𝔸 : Type*} {Fml : Type*}

/-- No cell composes with the whole cell. -/
theorem not_cjoin_full {a c : LCell Fml} {s : Bool} {R : Fml} : ¬ Cell.cjoin a (full s R) c :=
  proof_not_cjoin_full

section Nominal

variable [SMul (FinPerm 𝔸) Fml]

@[simp] theorem smul_q (π : FinPerm 𝔸) (c : LCell Fml) : (π • c).q = c.q :=
  proof_smul_q π c

@[simp] theorem smul_held (π : FinPerm 𝔸) (c : LCell Fml) : (π • c).held = c.held :=
  proof_smul_held π c

@[simp] theorem smul_fml (π : FinPerm 𝔸) (c : LCell Fml) : (π • c).fml = π • c.fml :=
  proof_smul_fml π c

end Nominal

end LCell

open scoped ProdAlg

section Parts

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

/-- (W1) for parts. -/
theorem part_W1 (hW1 : NomSepAlg.W1 𝔸 W) : NomSepAlg.W1 𝔸 (Part 𝔸 W Fml) :=
  prodAlg_W1 hW1 (prodAlg_W1 FMap.w1 (prodAlg_W1 FMap.w1 FMap.w1))

/-- The join of parts, by components. -/
theorem part_join_iff {p q r : Part 𝔸 W Fml} :
    Join p q r ↔ Join p.1 q.1 r.1 ∧ Join p.2.1 q.2.1 r.2.1 ∧ Join p.2.2.1 q.2.2.1 r.2.2.1 ∧
      Join p.2.2.2 q.2.2.2 r.2.2.2 :=
  Iff.rfl

theorem part_emp : (emp : Part 𝔸 W Fml) = (emp, FMap.empty, FMap.empty, FMap.empty) := rfl

theorem Sub.trans {L : Type*} [SepAlg L] {p q z : L} (h1 : Sub p q) (h2 : Sub q z) : Sub p z :=
  Sub.proof_trans h1 h2

theorem Sub.of_join_left {L : Type*} [SepAlg L] {p q z : L} (h : Join p q z) : Sub p z :=
  ⟨q, join_comm h⟩

theorem Sub.of_join_right {L : Type*} [SepAlg L] {p q z : L} (h : Join p q z) : Sub q z := ⟨p, h⟩

theorem Sub.fst {p z : Part 𝔸 W Fml} (h : Sub p z) : Sub p.1 z.1 := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r.1, hr.1⟩

/-- A whole part with a handle `a ↦ Q` in a part of it has that handle. -/
theorem hdl_sub {a : 𝔸} {Q : Fml} {z : Part 𝔸 W Fml} (h : Sub (hdl W a Q) z) :
    z.2.1.val a = some ⟨Q⟩ :=
  proof_hdl_sub h

/-- A whole part with a cell of `ℓ` in a part of it has a cell of `ℓ`: that one, or one that it is a
share of. -/
theorem cell_sub {ℓ : 𝔸} {c : LCell Fml} {z : Part 𝔸 W Fml} (h : Sub (cell W ℓ c) z) :
    ∃ cz, z.2.2.1.val ℓ = some cz ∧ (cz = c ∨ ∃ c₀, Cell.cjoin c₀ c cz) :=
  proof_cell_sub h

/-- If the whole part has the whole cell `(1, s, R)` at `ℓ`, a share of it has the formula `R`, and
is held only if `s`. -/
theorem cell_sub_full {ℓ : 𝔸} {c : LCell Fml} {z : Part 𝔸 W Fml} {s : Bool} {R : Fml}
    (h : Sub (cell W ℓ c) z) (hz : z.2.2.1.val ℓ = some (LCell.full s R)) :
    c.fml = R ∧ (c.held = true → s = true) :=
  proof_cell_sub_full h hz

/-- The whole cell in a part is the cell of the whole part. -/
theorem cell_full_sub {ℓ : 𝔸} {s : Bool} {R : Fml} {z : Part 𝔸 W Fml}
    (h : Sub (cell W ℓ (LCell.full s R)) z) : z.2.2.1.val ℓ = some (LCell.full s R) :=
  proof_cell_full_sub h

/-- A handle of a new id composes with any part. -/
theorem join_hdl_of_not_mem {a : 𝔸} (Q : Fml) {z : Part 𝔸 W Fml} (ha : a ∉ z.2.1.dom) :
    Join z (hdl W a Q) (z.1, z.2.1.insert a ⟨Q⟩, z.2.2) :=
  ⟨join_emp z.1, FMap.join_single_of_not_mem ha, join_emp z.2.2⟩

/-- A part without one of its handles. -/
theorem join_hdl_erase {a : 𝔸} {Q : Fml} {z : Part 𝔸 W Fml} (e : z.2.1.val a = some ⟨Q⟩) :
    Join ((z.1, z.2.1.erase a, z.2.2) : Part 𝔸 W Fml) (hdl W a Q) z :=
  ⟨join_emp z.1, FMap.join_erase_single e, join_emp z.2.2⟩

/-- A cell of a new lock composes with any part. -/
theorem join_cell_of_not_mem {ℓ : 𝔸} (c : LCell Fml) {z : Part 𝔸 W Fml} (hl : ℓ ∉ z.2.2.1.dom) :
    Join z (cell W ℓ c) (z.1, z.2.1, z.2.2.1.insert ℓ c, z.2.2.2) :=
  ⟨join_emp z.1, join_emp z.2.1, FMap.join_single_of_not_mem hl, join_emp z.2.2.2⟩

/-- A part without one of its cells. -/
theorem join_cell_erase {ℓ : 𝔸} {c : LCell Fml} {z : Part 𝔸 W Fml} (e : z.2.2.1.val ℓ = some c) :
    Join ((z.1, z.2.1, z.2.2.1.erase ℓ, z.2.2.2) : Part 𝔸 W Fml) (cell W ℓ c) z :=
  ⟨join_emp z.1, join_emp z.2.1, FMap.join_erase_single e, join_emp z.2.2.2⟩

/-- A whole part with a run token `a ↦ Q` in a part of it has that run token. -/
theorem runTok_sub {a : 𝔸} {Q : Fml} {z : Part 𝔸 W Fml} (h : Sub (runTok W a Q) z) :
    z.2.2.2.val a = some ⟨Q⟩ :=
  proof_runTok_sub h

/-- A run token of an id that has none composes with any part. -/
theorem join_runTok_of_not_mem {a : 𝔸} (Q : Fml) {z : Part 𝔸 W Fml} (ha : a ∉ z.2.2.2.dom) :
    Join z (runTok W a Q) (z.1, z.2.1, z.2.2.1, z.2.2.2.insert a ⟨Q⟩) :=
  ⟨join_emp z.1, join_emp z.2.1, join_emp z.2.2.1, FMap.join_single_of_not_mem ha⟩

/-- A part without one of its run tokens. -/
theorem join_runTok_erase {a : 𝔸} {Q : Fml} {z : Part 𝔸 W Fml} (e : z.2.2.2.val a = some ⟨Q⟩) :
    Join ((z.1, z.2.1, z.2.2.1, z.2.2.2.erase a) : Part 𝔸 W Fml) (runTok W a Q) z :=
  ⟨join_emp z.1, join_emp z.2.1, join_emp z.2.2.1, FMap.join_erase_single e⟩

/-- A part that composes with a run token of `a` has none of `a`. -/
theorem not_mem_of_join_runTok {a : 𝔸} {Q : Fml} {p z : Part 𝔸 W Fml}
    (h : Join p (runTok W a Q) z) : p.2.2.2.val a = none :=
  proof_not_mem_of_join_runTok h

/-- A share of a lock is made held, or not held.  The whole cell changes with it.  The other
shares are not held: this share is, or none is. -/
theorem cell_flip {ℓ : 𝔸} {c : LCell Fml} {e z : Part 𝔸 W Fml} {s : Bool} {R : Fml}
    (hj : Join e (cell W ℓ c) z) (hz : z.2.2.1.val ℓ = some (LCell.full s R))
    (hs : c.held = true ∨ s = false) (b : Bool) :
    Join e (cell W ℓ (c.setHeld b)) (z.1, z.2.1, z.2.2.1.insert ℓ (LCell.full b R), z.2.2.2) :=
  proof_cell_flip hj hz hs b

/-- The names of a handle. -/
theorem supp_hdl (a : 𝔸) (Q : Fml) : supp (𝔸 := 𝔸) (hdl W a Q) = insert a (supp Q) :=
  proof_supp_hdl a Q

/-- The names of a cell. -/
theorem supp_cell (ℓ : 𝔸) (c : LCell Fml) : supp (𝔸 := 𝔸) (cell W ℓ c) = insert ℓ (supp c.fml) :=
  proof_supp_cell ℓ c

/-- The names of a run token. -/
theorem supp_runTok (a : 𝔸) (Q : Fml) : supp (𝔸 := 𝔸) (runTok W a Q) = insert a (supp Q) :=
  proof_supp_runTok a Q

end Parts

end SSA
