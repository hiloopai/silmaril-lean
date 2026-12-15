module

public import Silmaril.SSA.Krishnaswami.Run.Prefix.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Prefix

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Prefix.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- Outcomes compose. -/
theorem ExitsTo.bind (hE : M.Equivariant) (hI : M.NoInvent) {sd : Finset 𝔸}
    {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d) {c : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} {x : X} {o' : Res 𝔸 (Y × W)} (h : M.ExitsTo c w (Res.mk B (x, w')))
    (hB : Disjoint B sd) (h' : M.ExitsTo (d x) w' o') : M.ExitsTo (Tree.bind c d) w (Res.nu B o') :=
  ExitsTo.proof_bind hE hI hd h hB h'

theorem out_bind_congr_aux (hE : M.Equivariant) (hI : M.NoInvent) {c c' : Tree S.R X}
    {d : X → Tree S.R Y} {s sd : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) {w : W} (h : M.out c w = M.out c' w) :
    (M.Faults (Tree.bind c d) w → M.Faults (Tree.bind c' d) w) ∧
    (¬ M.Faults (Tree.bind c d) w →
      (∀ o, M.ExitsTo (Tree.bind c d) w o → M.ExitsTo (Tree.bind c' d) w o) ∧
      (M.Diverges (Tree.bind c d) w → M.Diverges (Tree.bind c' d) w)) :=
  proof_out_bind_congr_aux hE hI hs hd h

/-- Two prefixes with the same `out` from a state give the same `out` before any continuation. -/
theorem out_bind_congr (hE : M.Equivariant) (hI : M.NoInvent) {c c' : Tree S.R X}
    {d : X → Tree S.R Y} {s s' sd : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hs' : Supports (↑s' : Set 𝔸) c') (hd : FunSupports (↑sd : Set 𝔸) d) {w : W}
    (h : M.out c w = M.out c' w) : M.out (Tree.bind c d) w = M.out (Tree.bind c' d) w :=
  proof_out_bind_congr hE hI hs hs' hd h

/-- Agreement of two prefixes is agreement before any continuation. -/
theorem Agree.prefix (hE : M.Equivariant) (hI : M.NoInvent) {c c' : Tree S.R X}
    {d : X → Tree S.R Y} {s s' sd : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hs' : Supports (↑s' : Set 𝔸) c') (hd : FunSupports (↑sd : Set 𝔸) d) {P : Set W}
    (h : M.Agree c c' P) : M.Agree (Tree.bind c d) (Tree.bind c' d) P :=
  Agree.proof_prefix hE hI hs hs' hd h

/-- Two trees that neither fault nor diverge, with the same outcomes. -/
theorem out_eq_of_exits {c c' : Tree S.R X} {w : W} (hf : ¬ M.Faults c w)
    (hf' : ¬ M.Faults c' w) (hd : ¬ M.Diverges c w) (hd' : ¬ M.Diverges c' w)
    (h : ∀ o, M.ExitsTo c w o ↔ M.ExitsTo c' w o) : M.out c w = M.out c' w :=
  proof_out_eq_of_exits hf hf' hd hd' h

/-- A step and then trees that do not diverge: no divergence. -/
theorem not_diverges_op_bind (hE : M.Equivariant) {a : S.Act}
    {d : S.R a → Tree S.R Y} (hd : ∀ x w', ¬ M.Diverges (d x) w') (w : W) :
    ¬ M.Diverges (Tree.bind (Tree.op a) d) w :=
  proof_not_diverges_op_bind hE hd w

/-- The prefix of a tree that does not fault does not fault. -/
theorem not_faults_of_bind (hE : M.Equivariant) {c : Tree S.R X} {d : X → Tree S.R Y}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) {w : W}
    (h : ¬ M.Faults (Tree.bind c d) w) : ¬ M.Faults c w :=
  proof_not_faults_of_bind hE hd h

/-! ### A prefix with one outcome -/

theorem _root_.SSA.Nom.Res.nu_empty {α : Type*} [Nominal 𝔸 α] (o : Res 𝔸 α) : Res.nu ∅ o = o :=
  _root_.SSA.Nom.Res.proof_nu_empty o

/-- `out` at two states. -/
theorem out_eq_iff' {c c' : Tree S.R X} {w w' : W} :
    M.out c w = M.out c' w' ↔ (M.Faults c w ↔ M.Faults c' w') ∧
      (¬ M.Faults c w → (∀ o, M.ExitsTo c w o ↔ M.ExitsTo c' w' o) ∧
        (M.Diverges c w ↔ M.Diverges c' w')) :=
  proof_out_eq_iff'

theorem ExitsTo.halts_bind (hE : M.Equivariant) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) {sd : Finset 𝔸}
    {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d) {c : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} {x : X} (h : M.ExitsTo c w (Res.mk B (x, w'))) (hB : Disjoint B sd)
    (h' : M.Halts P (d x) w') : M.Halts P (Tree.bind c d) w :=
  ExitsTo.proof_halts_bind hE hP hd h hB h'

theorem ExitsTo.diverges_bind (hE : M.Equivariant) {sd : Finset 𝔸}
    {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d) {c : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} {x : X} (h : M.ExitsTo c w (Res.mk B (x, w'))) (hB : Disjoint B sd)
    (h' : M.Diverges (d x) w') : M.Diverges (Tree.bind c d) w :=
  ExitsTo.proof_diverges_bind hE hd h hB h'

section Uniq

variable {c : Tree S.R X} {d : X → Tree S.R Y} {s sd : Finset 𝔸} {w w₁ : W} {B₁ : Finset 𝔸}
  {x : X}

/-- After a prefix with the one outcome `νB₁. (x, w₁)`, the behaviour is that of the
continuation at `x` from `w₁`, under `νB₁`. -/
theorem bind_uniq (hE : M.Equivariant) (hI : M.NoInvent)
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hnf : ¬ M.Faults c w) (hnd : ¬ M.Diverges c w) (hex : M.ExitsTo c w (Res.mk B₁ (x, w₁)))
    (huniq : ∀ o', M.ExitsTo c w o' → o' = Res.mk B₁ (x, w₁)) (hB₁ : Disjoint B₁ sd) :
    (M.Faults (Tree.bind c d) w ↔ M.Faults (d x) w₁) ∧
    (∀ o, M.ExitsTo (Tree.bind c d) w o ↔ ∃ o', M.ExitsTo (d x) w₁ o' ∧ o = Res.nu B₁ o') ∧
    (M.Diverges (Tree.bind c d) w ↔ M.Diverges (d x) w₁) :=
  proof_bind_uniq hE hI hs hd hnf hnd hex huniq hB₁

/-- The case of an outcome without private names. -/
theorem out_bind_uniq (hE : M.Equivariant) (hI : M.NoInvent)
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hnf : ¬ M.Faults c w) (hnd : ¬ M.Diverges c w) (hex : M.ExitsTo c w (Res.mk ∅ (x, w₁)))
    (huniq : ∀ o', M.ExitsTo c w o' → o' = Res.mk ∅ (x, w₁)) :
    M.out (Tree.bind c d) w = M.out (d x) w₁ :=
  proof_out_bind_uniq hE hI hs hd hnf hnd hex huniq

end Uniq

/-- A step with the one outcome `ν∅. (x, w₁)`, and then `d`. -/
theorem out_op_bind_uniq (hE : M.Equivariant) (hI : M.NoInvent) {a : S.Act}
    {d : S.R a → Tree S.R Y} {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) {w w₁ : W}
    {x : S.R a} (h : M.step a w = some {Res.mk ∅ (x, w₁)}) :
    M.out (Tree.bind (Tree.op a) d) w = M.out (d x) w₁ :=
  proof_out_op_bind_uniq hE hI hd h

/-- The same with `ret` for the continuation. -/
theorem out_op_uniq (hE : M.Equivariant) (hI : M.NoInvent) {a : S.Act} {w w₁ : W}
    {x : S.R a} (h : M.step a w = some {Res.mk ∅ (x, w₁)}) :
    M.out (Tree.op a) w = M.out (Tree.ret x : Tree S.R (S.R a)) w₁ := by
  have := out_op_bind_uniq hE hI (d := Tree.ret) (sd := ∅) (fun π _ y => Tree.smul_ret π y) h
  rwa [Tree.bind_ret] at this

theorem OutIs.out_eq {c c' : Tree S.R X} {w w' : W} {O : Set (Res 𝔸 (X × W))}
    (h : M.OutIs c w O) (h' : M.OutIs c' w' O) : M.out c w = M.out c' w' :=
  out_eq_iff'.2 ⟨⟨fun hf => (h.1 hf).elim, fun hf => (h'.1 hf).elim⟩, fun _ =>
    ⟨fun o => (h.2.2 o).trans (h'.2.2 o).symm,
      ⟨fun hd => (h.2.1 hd).elim, fun hd => (h'.2.1 hd).elim⟩⟩⟩

theorem OutIs.congr {c : Tree S.R X} {w : W} {O O' : Set (Res 𝔸 (X × W))}
    (h : M.OutIs c w O) (hO : O = O') : M.OutIs c w O' := hO ▸ h

theorem outIs_ret (x : X) (w : W) : M.OutIs (Tree.ret x : Tree S.R X) w {Res.mk ∅ (x, w)} :=
  proof_outIs_ret x w

theorem outIs_op {a : S.Act} {w : W} {O : Set (Res 𝔸 (S.R a × W))} (h : M.step a w = some O) :
    M.OutIs (Tree.op a) w O :=
  proof_outIs_op h

/-- The outcomes of `c ; d`, from those of `c` and of `d` at the exits of `c`.  The exits of `c`
may be taken with private names off any finite set `D` that has the names of `d`. -/
theorem OutIs.bind (hE : M.Equivariant) (hI : M.NoInvent) {c : Tree S.R X}
    {d : X → Tree S.R Y} {s sd : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) {w : W} {O : Set (Res 𝔸 (X × W))} (hc : M.OutIs c w O)
    (D : Finset 𝔸) (hD : sd ⊆ D) {O' : Finset 𝔸 → X → W → Set (Res 𝔸 (Y × W))}
    (hdd : ∀ B x w', M.Exits c w B x w' → Disjoint B D → M.OutIs (d x) w' (O' B x w')) :
    M.OutIs (Tree.bind c d) w {o | ∃ B x w' o', M.Exits c w B x w' ∧ Disjoint B D ∧
      o' ∈ O' B x w' ∧ o = Res.nu B o'} :=
  OutIs.proof_bind hE hI hs hd hc D hD hdd

/-- If the whole does not fault, neither does the continuation at an exit of the prefix. -/
theorem not_faults_cont {c : Tree S.R X}
    {d : X → Tree S.R Y} {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) {w w' : W}
    {B : Finset 𝔸} {x : X} (hnf : ¬ M.Faults (Tree.bind c d) w) (hex : M.Exits c w B x w')
    (hB : Disjoint B sd) : ¬ M.Faults (d x) w' :=
  fun hf => hnf (Halts.bind_right hd hex hB hf)

section Two

variable {Z : Type u} [Nominal 𝔸 Z]

variable {a b : S.Act} {f : S.R a → S.R b → Z}

theorem funSupports_two_inner (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) :
    FunSupports (↑(supp (𝔸 := 𝔸) b) : Set 𝔸)
      (fun x : S.R a => Tree.bind (Tree.op b) fun y : S.R b => (Tree.ret (f x y) : Tree S.R Z)) :=
  proof_funSupports_two_inner hf

theorem supports_two (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) :
    Supports (↑(supp (𝔸 := 𝔸) a ∪ supp b) : Set 𝔸) (two a b f) :=
  proof_supports_two hf

theorem not_diverges_two (hE : M.Equivariant) (w : W) :
    ¬ M.Diverges (two a b f) w :=
  proof_not_diverges_two hE w

/-- An outcome of two steps, from outcomes of each. -/
theorem exitsTo_two (hE : M.Equivariant) (hI : M.NoInvent)
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {w w' w₂ : W}
    {B B' : Finset 𝔸} {x : S.R a} {y : S.R b} {Oa : Set (Res 𝔸 (S.R a × W))}
    {Ob : Set (Res 𝔸 (S.R b × W))} (ha : M.step a w = some Oa) (hx : Res.mk B (x, w') ∈ Oa)
    (hb : M.step b w' = some Ob) (hy : Res.mk B' (y, w₂) ∈ Ob) (hB : Disjoint B (supp b))
    (hB' : Disjoint B' (supp x)) : M.ExitsTo (two a b f) w (Res.mk (B ∪ B') (f x y, w₂)) :=
  proof_exitsTo_two hE hI hf ha hx hb hy hB hB'

/-- An outcome of two steps comes from outcomes of each, with private names off any finite
set. -/
theorem exitsTo_two_inv (hE : M.Equivariant)
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {w : W}
    {o : Res 𝔸 (Z × W)} (h : M.ExitsTo (two a b f) w o) (D : Finset 𝔸) :
    ∃ B x w' B' y w₂ Oa Ob, o = Res.mk (B ∪ B') (f x y, w₂) ∧ M.step a w = some Oa ∧
      Res.mk B (x, w') ∈ Oa ∧ B ⊆ supp (x, w') ∧ Disjoint B (D ∪ supp w ∪ supp a) ∧
      M.step b w' = some Ob ∧ Res.mk B' (y, w₂) ∈ Ob ∧ B' ⊆ supp (y, w₂) ∧
      Disjoint B' (D ∪ B ∪ supp x ∪ supp w ∪ supp w' ∪ supp b) :=
  proof_exitsTo_two_inv hE hf h D

/-- Two steps commute when their outcomes do. -/
theorem exitsTo_two_comm (hE : M.Equivariant) (hI : M.NoInvent) {f : S.R a → S.R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {w : W} (D : Finset 𝔸)
    (h12 : ∀ B x w' B' y w₂ Oa Ob, M.step a w = some Oa → Res.mk B (x, w') ∈ Oa →
      B ⊆ supp (x, w') → Disjoint B (D ∪ supp w ∪ supp a) → M.step b w' = some Ob →
      Res.mk B' (y, w₂) ∈ Ob → B' ⊆ supp (y, w₂) →
      Disjoint B' (D ∪ B ∪ supp x ∪ supp w ∪ supp w' ∪ supp b) →
      ∃ v Ob' Oa', M.step b w = some Ob' ∧ Res.mk B' (y, v) ∈ Ob' ∧ M.step a v = some Oa' ∧
        Res.mk B (x, w₂) ∈ Oa' ∧ Disjoint B' (supp a) ∧ Disjoint B (supp y))
    {o : Res 𝔸 (Z × W)} (h : M.ExitsTo (two a b f) w o) :
    M.ExitsTo (two b a fun y x => f x y) w o :=
  proof_exitsTo_two_comm hE hI hf D h12 h

theorem OutIs.of_out_eq {c c' : Tree S.R X} {w w' : W} {O : Set (Res 𝔸 (X × W))}
    (h' : M.OutIs c' w' O) (h : M.out c w = M.out c' w') : M.OutIs c w O :=
  OutIs.proof_of_out_eq h' h

section TwoComm

variable {Z : Type u} [Nominal 𝔸 Z] {a b : S.Act} {f : S.R a → S.R b → Z}

theorem two_bind (k : Z → Tree S.R Y) :
    Tree.bind (two a b f) k =
      Tree.bind (Tree.op a) fun x => Tree.bind (Tree.op b) fun y => k (f x y) :=
  proof_two_bind k

/-- Two steps with the same outcomes in either order, before a continuation that does not
fault. -/
theorem Agree.two_comm (hE : M.Equivariant) (hI : M.NoInvent)
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {k : Z → Tree S.R Y}
    {sk : Finset 𝔸} (hk : FunSupports (↑sk : Set 𝔸) k) {P : Set W}
    (hnf₁ : ∀ h ∈ P, ∀ g w, SepAlg.Join h g w → ¬ M.Faults (Tree.bind (two a b f) k) w)
    (hnf₂ : ∀ h ∈ P, ∀ g w, SepAlg.Join h g w →
      ¬ M.Faults (Tree.bind (two b a fun y x => f x y) k) w)
    (hex : ∀ w o, M.ExitsTo (two a b f) w o ↔ M.ExitsTo (two b a fun y x => f x y) w o) :
    M.Agree (Tree.bind (two a b f) k) (Tree.bind (two b a fun y x => f x y) k) P :=
  Agree.proof_two_comm hE hI hf hk hnf₁ hnf₂ hex

end TwoComm

end Two

end Machine

end SSA
