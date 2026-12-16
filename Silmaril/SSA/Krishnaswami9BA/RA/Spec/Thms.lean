module

public import Silmaril.SSA.Krishnaswami9BA.RA.Spec.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Spec

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Spec.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace Over

variable {S : ActSig.{0}} {W : Type} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M Mem)

variable {R} {k : S.Kind} {a : S.Arg k} {n : Finset 𝔸} {Pre : Set W} {Post : S.Ret k → Set W}
  {fr : Prop}

/-- **(RA-H), for every step.**  If the SC action has the specification, then at a view that is
current for a part whose erasure is in the precondition, the action does not fault from `p · g`,
and every step whose new names avoid the names of the specification is to `p' · g`, at a view that
is not before and is current for `p'`, with `erase p'` in the postcondition. -/
theorem spec_step (hn : supp (𝔸 := 𝔸) a ⊆ n)
    (hPost : ∀ π : FinPerm 𝔸, (∀ c ∈ n, π c = c) → ∀ x h, h ∈ Post x → π • h ∈ Post (π • x))
    (hsp : M.SpecAt k a n Pre Post fr) {V : RA.View 𝔸} {p : Mem} (hc : R.Cur V p)
    (hpre : R.erase p ∈ Pre) {g m : Mem} (hj : Join p g m) :
    R.MR.step (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m ≠ none ∧
      ∀ (B : Finset 𝔸) (x : S.Ret k) (V' : RA.View 𝔸) (m' : Mem),
        R.MR.ActStep (⟨k, (a, V)⟩ : (S.withView 𝔸).Act) m B (x, V') m' → Disjoint B n →
          ∃ p', Join p' g m' ∧ V ≤ V' ∧ R.Cur V' p' ∧ R.erase p' ∈ Post x ∧
            supp (𝔸 := 𝔸) (((x, V'), p') : (S.Ret k × RA.View 𝔸) × Mem) ⊆
              n ∪ supp V ∪ supp p ∪ B ∧ (fr → supp x ⊆ B) :=
  proof_spec_step hn hPost hsp hc hpre hj

/-- **(RA-H)**: an action with a specification in the SC machine has it in the RA machine. -/
theorem spec_ra (hn : supp (𝔸 := 𝔸) a ⊆ n)
    (hPost : ∀ π : FinPerm 𝔸, (∀ c ∈ n, π c = c) → ∀ x h, h ∈ Post x → π • h ∈ Post (π • x))
    (hsp : M.SpecAt k a n Pre Post fr) : R.RSpecAt k a n Pre Post fr :=
  proof_spec_ra hn hPost hsp

end Over

end RAV

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] {f : S.EOp}

namespace SpecD16

/-- The postcondition of a specification is kept by the permutations that fix the names of the
argument and of the ghost. -/
theorem post_fix (sp : SpecD16 I f) (a : I.ty (S.esrc f)) (b : I.ty sp.G) (π : FinPerm 𝔸)
    (hπ : ∀ c ∈ supp (𝔸 := 𝔸) a ∪ supp b, π c = c) (x : I.ty (S.etrg f)) (h : W)
    (hh : h ∈ sp.post a b x) : π • h ∈ sp.post a b (π • x) := by
  have := sp.post_smul π a b x h hh
  rwa [smul_eq_of_fixes_supp fun c hc => hπ c (Finset.mem_union_left _ hc),
    smul_eq_of_fixes_supp fun c hc => hπ c (Finset.mem_union_right _ hc)] at this

/-- A valid specification, at one argument and one ghost, as `Machine.SpecAt` of the machine of the
model. -/
theorem Valid.specAt {sp : SpecD16 I f} {fr : Prop} (h : sp.Valid fr) (a : I.ty (S.esrc f))
    (b : I.ty sp.G) :
    I.mach.SpecAt f a (supp a ∪ supp b) (sp.pre a b) (sp.post a b) fr :=
  h a b

/-- The same of the machine of threads. -/
theorem Valid.specAt_mt {sp : SpecD16 I f} {fr : Prop} (h : sp.Valid fr) (a : I.ty (S.esrc f))
    (b : I.ty sp.G) :
    I.Mt.SpecAt (.inl f) a (supp a ∪ supp b) (sp.pre a b) (sp.post a b) fr :=
  fun h₀ hh g w hj => by
    obtain ⟨O, hO, hrest⟩ := h a b h₀ hh g w hj
    exact ⟨O, (mt_step_actD16 f a w).trans hO, hrest⟩

/-- **(RA-H)**: a valid specification is valid in every RA machine over the machine of threads. -/
theorem Valid.rValid (R : RAV.Over I.Mt Mem) {sp : SpecD16 I f} {fr : Prop} (h : sp.Valid fr) :
    sp.RValid R fr := fun a b =>
  RAV.Over.spec_ra (R := R) (k := .inl f) (a := a) Finset.subset_union_left (sp.post_fix a b)
    (h.specAt_mt a b)

/-- **(RA-H)**: a valid specification is valid in every RA machine over the machine of the
model. -/
theorem Valid.rValid₀ (R : RAV.Over I.mach Mem) {sp : SpecD16 I f} {fr : Prop} (h : sp.Valid fr) :
    sp.RValid₀ R fr := fun a b =>
  RAV.Over.spec_ra (R := R) (k := f) (a := a) Finset.subset_union_left (sp.post_fix a b)
    (h.specAt a b)

end SpecD16

end Ref

/-! ## The standard model -/

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(RA-H) at the standard model**: `read`, `write`, `alloc`, `free` and `flip` have their
specifications in the RA machine with the ghost step. -/
theorem specs_rValid (f : SEOpD16) :
    ((Std.specsD16 𝔸).sp f).RValid (overT 𝔸) ((Std.specsD16 𝔸).fresh f) :=
  (Std.specs_validD16 f).rValid (overT 𝔸)

/-- **(RA-H) at the standard model**, in the RA machine of `RA/Act.lean`. -/
theorem specs_rValid₀ (f : SEOpD16) :
    ((Std.specsD16 𝔸).sp f).RValid₀ (over 𝔸) ((Std.specsD16 𝔸).fresh f) :=
  (Std.specs_validD16 f).rValid₀ (over 𝔸)

/-! ### The view after, as in the table of (RA-H) -/

section Views

variable {V V' : RA.View 𝔸} {p g m m' : Mem 𝔸} {l : 𝔸} {B : Finset 𝔸}

/-- `read`, at a view that is current for a part with the cell: the view and the memory are as
they were. -/
theorem spec_read_view (hc : Cur V p) (hj : Join p g m) (hl : l ∈ p.dom) {x : Val 𝔸}
    (hs : (mach 𝔸).ActStep ⟨SEOpD16.read, (l, V)⟩ m B (x, V') m') : V' = V ∧ m' = m :=
  proof_spec_read_view hc hj hl hs

/-- `write`: the view after is `V[l ↦ t]` for a timestamp `t` above `V(l)`. -/
theorem spec_write_view (hj : Join p g m) (hl : l ∈ p.dom) {w : Val 𝔸} {x : PUnit}
    (hs : (mach 𝔸).ActStep ⟨SEOpD16.write, ((l, w), V)⟩ m B (x, V') m') :
    ∃ t, V.ts l < t ∧ V' = V.set l t :=
  proof_spec_write_view hj hl hs

/-- `alloc`: the view after is `V[x ↦ t]` for the new name `x`. -/
theorem spec_alloc_view {w : Val 𝔸} {x : 𝔸}
    (hs : (mach 𝔸).ActStep ⟨SEOpD16.alloc, (w, V)⟩ m B (x, V') m') : ∃ t, 0 < t ∧ V' = V.set x t := by
  obtain ⟨O, hstep, hmem, hsub, -⟩ := hs
  obtain ⟨-, -, -, -, t, ht, rfl, -⟩ := alloc_mem hstep hmem hsub
  exact ⟨t, ht, rfl⟩

/-- `free`: the view is as it was. -/
theorem spec_free_view (hj : Join p g m) (hl : l ∈ p.dom) {x : PUnit}
    (hs : (mach 𝔸).ActStep ⟨SEOpD16.free, (l, V)⟩ m B (x, V') m') : V' = V := by
  obtain ⟨h, e⟩ := exists_hist hl
  obtain ⟨O, hstep, hmem, hsub, -⟩ := hs
  exact (free_mem (FMap.excl_join_val_left hj e) hstep hmem hsub).2.2.1

end Views

/-! ## The ghost step `observe` -/

namespace Over

variable {S₀ : ActSig.{0}} {Srt : Type} {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)]
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {Mem : Type} [NomSepAlg 𝔸 Mem] (R : Over M₀ Mem)

open Machine in
/-- `observe` of a functional family at a view, from a part whose erasure is in the family: the
one outcome, with the view and the memory as they were.  The RA form of `Ref.observe_step`; the
view need not be current. -/
theorem machT_observe_step {s : Srt} {𝓟 : Fam 𝔸 (El s) W} {e : El s} (V : RA.View 𝔸)
    {p g m : Mem} (hd : 𝓟.Functional) (hp : R.erase p ∈ 𝓟.sat e) (hj : Join p g m) :
    (R.machT El).step (⟨.inr (.observe s), (𝓟, V)⟩ : ((ghostSig 𝔸 S₀ El W).withView 𝔸).Act) m =
      some {Res.mk ∅ ((e, V), m)} :=
  proof_machT_observe_step R V hd hp hj

end Over

end RAV

end SSA
