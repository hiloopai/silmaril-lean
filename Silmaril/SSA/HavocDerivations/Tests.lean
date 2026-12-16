module

import Silmaril.SSA.HavocDerivations.Thms
import Silmaril.SSA.SpawnLaws.Havoc.Thms

/-! Public client of the pinned §4.8 derivations in Neel Krishnaswami's SSA. -/

namespace SSA.HavocDerivations.Client

open Ref SSA.Std ContextsComparison
open scoped ProdAlg

local notation "T" => thr ℕ
local notation "D" => CDer (specs ℕ) (eff ℕ) (ax ℕ)

open FreeGuard in
example (b : Bool) :
    ¬ D (.eqReg b target havocFirst freeFirst FreeGuard.input) ∧
      D (.eqReg b target (CTm.havoc footprint freeFirst) freeFirst FreeGuard.input) :=
  ⟨not_pinned b, HavocDerivations.repeated b⟩

open FreeGuard in
example : PoolEqAt (CTm.havoc footprint freeFirst) freeFirst FreeGuard.input :=
  (ActionRules.region (ActionRules.of_pinned (HavocDerivations.repeated false))).2.2

-- Return the value read. The remainder may contain arbitrary concurrent resources.
variable {Γ : Ctx sig} {Q : Assn (model ℕ) Γ} (l : Tm sig .pure Γ (.base .loc))
  (w : Tm sig .pure Γ (.base .val)) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)

include hd in
example (b : Bool) :
    let ret : CTm T (.base .val :: Γ) (.arr (.base .val)) .reg := .app .stoup (.var .z)
    let L : LTyR (thr ℕ).parts Γ (.arr (.base .val)) := .arr _ .top Fx.one
    let pre := (liftA T (Q.star (pt l w))).star .top
    let s := CTm.op SEOp.read l (CTm.havoc Q.wk ret)
    D (.eqReg b L (CTm.havoc Q (.op SEOp.read l ret)) s pre) ∧
      D (.eqReg b L (CTm.havoc Q s) s pre) := by
  dsimp only
  rw [← input_eq]
  constructor
  · exact read_commute hd (SSA.Std.CDer.exit (ε := Fx.one) .part (.var .z) (Fx.le_refl _) (fun _ _ _ => trivial))
  · exact read_past hd (SSA.Std.CDer.exit (ε := Fx.one) .part (.var .z) (Fx.le_refl _) (fun _ _ _ => trivial))

-- A write of the value already present on an independent cell.
include hd in
example (p : Placement) (b : Bool) :
    let L : LTyR (thr ℕ).parts Γ (.arr .unit) := .arr .unit .top Fx.one
    let r := response (𝔸 := ℕ) (Γ := Γ) .unit
    D (.eqReg b L (p.region Q SEOp.write (.pair l w) r)
      (.op SEOp.write (.pair l w) (CTm.havoc Q.wk r)) (input Q (pt l w) .top)) :=
  write_same p hd (SSA.Std.CDer.exit (ε := Fx.one) .part (.var .z) (Fx.le_refl _) (fun _ _ _ => trivial))

-- A precise refill available beside every heap has to be empty.
-- In particular the scheduler's choice can cross it without discarding its result.
include hd in
example (av : (Q.wk (A := .unit)).Avail) (b : Bool) :
    let r := response (𝔸 := ℕ) (Γ := Γ) (sig.etrg SEOp.ch)
    let L : LTyR (thr ℕ).parts Γ (.arr (sig.etrg SEOp.ch)) := .arr _ .top Fx.one
    D (.eqReg b L (CTm.havoc Q (.op SEOp.ch .unit r)) (.op SEOp.ch .unit (CTm.havoc Q.wk r))
      (input Q (((specs ℕ).sp SEOp.ch).preAt .unit .unit) .top)) := by
  have empty : Q.Entails .emp := (available_iff_emp hd).mp av ▸ entails_refl _
  exact empty_placement (f := SEOp.ch) (v := .unit) (e := .unit) .before .after empty
    (SSA.Std.CDer.exit (ε := Fx.one) .part (.var .z) (Fx.le_refl _) (fun _ _ _ => trivial))

-- The unframed test follows from the general read derivation.
include hd in
example (b : Bool) :
    let ret := response (𝔸 := ℕ) (Γ := Γ) (.base .val)
    D (.eqReg b (resultType Q SEOp.read l w)
      (CTm.havoc Q (.op SEOp.read l ret)) (.op SEOp.read l (CTm.havoc Q.wk ret))
      (liftA T (Q.star (pt l w)))) := by
  have pre : (pt (𝔸 := ℕ) l w).Entails (((specs ℕ).sp SEOp.read).preAt l w) := by
    rw [read_preAt]
    exact entails_refl _
  exact (response_iff (p := .before) (t := .after) hd pre).mpr (fun _ _ _ _ _ h => read_commute hd h)

-- Even without a value term the response can be used as the exit argument.
include hd in
example (p : Placement) (b : Bool) :
    let r := response (𝔸 := ℕ) (Γ := Γ) (.base .val)
    let L : LTyR (thr ℕ).parts Γ (.arr (.base .val)) := .arr _ .top Fx.one
    D (.eqReg b L (p.region Q SEOp.read l r) (.op SEOp.read l (CTm.havoc Q.wk r))
      (input Q (ptAny l) .top)) :=
  read_any p hd (SSA.Std.CDer.exit (ε := Fx.one) .part (.var .z) (Fx.le_refl _) (fun _ _ _ => trivial))

-- Return the allocated name. The reset can choose new contents at l.
example (b : Bool) :
    let r := response (𝔸 := ℕ) (Γ := Γ) (.base .loc)
    let L : LTyR (thr ℕ).parts Γ (.arr (.base .loc)) := .arr _ .top Fx.one
    let part := ptAny (𝔸 := ℕ) l
    let pre := (liftA T part).star .top
    let s := CTm.op SEOp.alloc w (CTm.havoc part.wk r)
    D (.eqReg b L (CTm.havoc part (.op SEOp.alloc w r)) s pre) ∧
      D (.eqReg b L (CTm.havoc part s) s pre) := by
  constructor
  · exact alloc_commute (entails_refl _) (SSA.Std.CDer.exit (ε := Fx.one) .part (.var .z)
      (Fx.le_refl _) (fun _ _ _ => trivial))
  · exact alloc_past (entails_refl _) (SSA.Std.CDer.exit (ε := Fx.one) .part (.var .z)
      (Fx.le_refl _) (fun _ _ _ => trivial))

-- A write may change the *other* cell. The second reset absorbs the first.
example (x : Tm sig .pure Γ (.base .loc)) (b : Bool) :
    let r := response (𝔸 := ℕ) (Γ := Γ) .unit
    let L : LTyR (thr ℕ).parts Γ (.arr .unit) := .arr .unit .top Fx.one
    let part := ptAny (𝔸 := ℕ) l
    let s := CTm.op SEOp.write (.pair x w) (CTm.havoc part.wk r)
    D (.eqReg b L (CTm.havoc part s) s (input part (ptAny x) .top)) := by
  have h := cell_past (L := .arr .unit .top Fx.one) (Q := ptAny (𝔸 := ℕ) l)
    (f := SEOp.write) (v := .pair x w) (e := .unit) (F := .top) (b := b) (entails_refl _)
    (SSA.Std.CDer.exit (ε := Fx.one) .part (.var .z) (Fx.le_refl _) (fun _ _ _ => trivial))
  rwa [write_preAt] at h

-- The choice result is still returned.
example (b : Bool) :
    let t := sig.etrg SEOp.ch
    let L : LTyR (thr ℕ).parts Γ (.arr t) := .arr t .top Fx.one
    let part := ptAny (𝔸 := ℕ) l
    let s := CTm.op SEOp.ch .unit (CTm.havoc part.wk (response t))
    D (.eqReg b L (CTm.havoc part s) s (input part (((specs ℕ).sp SEOp.ch).preAt .unit .unit) .top)) :=
  cell_past (entails_refl _) (SSA.Std.CDer.exit (ε := Fx.one) .part (.var .z)
    (Fx.le_refl _) (fun _ _ _ => trivial))

-- The same predicate used in the standard free/havoc example can
-- grow on refill. Only the smaller incoming part is bounded here.
open Silmaril.SSA.SpawnLaws.Havoc in
example (b : Bool) (p : Placement) (w' : Tm sig .pure context (.base .val)) :
    let Q' := alternatives ℕ
    let r := response (𝔸 := ℕ) (Γ := context) (.base .loc)
    let L : LTyR (thr ℕ).parts context (.arr (.base .loc)) := .arr _ .top Fx.one
    D (.eqReg b L (p.region Q' SEOp.alloc w' r)
      (.op SEOp.alloc w' (CTm.havoc Q'.wk r)) ((liftA T (first ℕ)).star .top)) := by
  have size : ∀ γ u, u ∈ (first ℕ).sat γ → u.dom.card ≤ 1 := by
    rintro γ u rfl
    simp
  exact alloc_small p determinate (fun _ _ h => Or.inl h) size
    (SSA.Std.CDer.exit (ε := Fx.one) .part (.var .z) (Fx.le_refl _) (fun _ _ _ => trivial))

-- With thread laws both alternatives are also allowed *at entry*.
open Silmaril.SSA.SpawnLaws.Havoc in
example (p : Placement) (w' : Tm sig .pure context (.base .val)) :
    let Q' := alternatives ℕ
    let r := response (𝔸 := ℕ) (Γ := context) (.base .loc)
    let L : LTyR (thr ℕ).parts context (.arr (.base .loc)) := .arr _ .top Fx.one
    D (.eqReg true L (p.region Q' SEOp.alloc w' r)
      (.op SEOp.alloc w' (CTm.havoc Q'.wk r)) ((liftA T Q').star .top)) := by
  have size : ∀ γ u, u ∈ (alternatives ℕ).sat γ → u.dom.card ≤ 2 := by
    rintro γ u (rfl | ⟨a, c, rfl, rfl, j⟩)
    · simp
    · rw [Heap.join_dom j, Finset.card_union_of_disjoint j.1]
      simp
  exact alloc_bounded p 2 determinate (entails_refl _) size
    (SSA.Std.CDer.exit (ε := Fx.one) .part (.var .z) (Fx.le_refl _) (fun _ _ _ => trivial))

-- No single value type can list the required keys for every chain.
example :
    ¬ ∃ (A : sig.Ty) (φ : FmlIn (thr ℕ) [A, .base .loc]) (U : Assn (model ℕ) [A, .base .loc]),
      φ.assn = liftA T U ∧ (chains (𝔸 := ℕ)).Entails U.ex :=
  chains_no_cover

-- Use the increasing cover of derivations on the unbounded predicate.
-- The judgement on the whole input is semantic and includes both validities.
example (p : Placement) (v : Tm sig .pure [.base .loc] (.base .val)) :
    let Q' := chains (𝔸 := ℕ)
    let r := response (𝔸 := ℕ) (Γ := [.base .loc]) (.base .loc)
    let L : LTyR (thr ℕ).parts [.base .loc] (.arr (.base .loc)) := .arr _ .top Fx.one
    let s := p.region Q' SEOp.alloc v r
    let t := CTm.op SEOp.alloc v (CTm.havoc Q'.wk r)
    let entry := (liftA T Q').star .top
    CValidReg L s entry ∧ CValidReg L t entry ∧ PoolEqAt s t entry :=
  pools_of_cover (fun n => alloc_cover p n chains_determinate
    (SSA.Std.CDer.exit (ε := Fx.one) .part (.var .z) (Fx.le_refl _) (fun _ _ _ => trivial)))

end SSA.HavocDerivations.Client
