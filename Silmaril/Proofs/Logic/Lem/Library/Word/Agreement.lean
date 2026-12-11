module

public import Silmaril.Logic.Lem.Library.Word.Laws
public import Silmaril.Logic.Lem.Library.Word.StandardValues
public import Silmaril.Logic.Lem.Library.Word.Agreement.Defs

/-! # Comparing visible bit positions and the two Standard exports -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Proofs
variable {w v : Nat}

theorem extract_agree_iff (c : HolIndex) (n lo hi : Nat) (x : BitVec w) :
    (Backend.hol c).extract n lo hi x = Backend.isabelle.extract n lo hi x ↔
      ∀ i, i < n → hi < lo+i → x.getLsbD (lo+i) = false := by
  constructor
  · intro e i lt h
    have a := congrArg (·.getLsbD i) e.symm
    simpa only [hol_extract_bit, isabelle_extract_bit, lt, Nat.not_le_of_gt h,
      decide_true, decide_false, Bool.true_and, Bool.false_and] using a
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    rw [hol_extract_bit, isabelle_extract_bit]
    by_cases ok : lo+i ≤ hi
    · simp [ok]
    · simp [h i lt (by omega)]

theorem extract_uniform_iff (c : HolIndex) (n lo hi : Nat) :
    (∀ x : BitVec w, (Backend.hol c).extract n lo hi x = Backend.isabelle.extract n lo hi x) ↔
      min n (w-lo) ≤ hi+1-lo := by
  constructor
  · intro e
    apply Classical.byContradiction; intro bad
    let i := hi+1-lo
    have h := (extract_agree_iff c n lo hi _).1 (e (tabulate w fun _ => true)) i
      (by dsimp [i]; omega) (by dsimp [i]; omega)
    rw [tabulate_bit w _ (by dsimp [i]; omega)] at h
    cases h
  · intro h x
    exact (extract_agree_iff c n lo hi x).2 fun i lt high => BitVec.getLsbD_of_ge _ _ (by omega)

private theorem read_true (c : HolIndex) (pos : 0 < v) (i : Nat) :
    c.read (tabulate v fun _ => true) i = true := by
  unfold HolIndex.read
  split
  · exact tabulate_bit _ _ (by assumption)
  · apply tabulate_bit
    have := (c.outside (v-1) i).isLt
    omega

theorem update_uniform_iff (c : HolIndex) (lo hi : Nat) (pos : 0 < v) :
    (∀ (x : BitVec w) (y : BitVec v), (Backend.hol c).update x lo hi y = Backend.isabelle.update x lo hi y) ↔
      min v (w-lo) = min (hi+1-lo) (w-lo) := by
  constructor
  · intro e
    let y := tabulate v fun _ => true
    have test (i : Nat) (lt : i < w-lo) : i < v ↔ i < hi+1-lo := by
      have a := congrArg (·.getLsbD (lo+i)) (e 0#w y)
      have inside : lo+i < w := by omega
      change ((Backend.hol c).update 0#w lo hi y).getLsbD (lo+i) = _ at a
      rw [hol_update_bit _ _ _ _ _ _ inside, Word.isabelle_update_bit _ _ _ _ _ inside] at a
      by_cases a₁ : i < v <;> by_cases a₂ : lo+i ≤ hi
      · omega
      · have fix : y.getLsbD i = true := tabulate_bit _ _ a₁
        simp only [a₂, and_false, show ¬ lo+i < lo by omega, show lo+i < lo+v by omega,
          ↓reduceIte, Nat.add_sub_cancel_left, fix, BitVec.getLsbD_zero] at a
        cases a
      · have fix : c.read y i = true := read_true c pos i
        simp only [a₂, show lo ≤ lo+i by omega, true_and, show ¬ lo+i < lo by omega,
          show ¬lo+i < lo+v by omega, ↓reduceIte, Nat.add_sub_cancel_left, fix, BitVec.getLsbD_zero] at a
        cases a
      · omega
    by_cases h : v < w-lo
    · have := test v h
      have := test (v-1) (by omega)
      omega
    · by_cases bound : w ≤ lo
      · omega
      · have := test (w-lo-1) (by omega)
        omega
  · exact Word.update_visible c lo hi pos

theorem extract_function (c : HolIndex) (pos : 0 < v) :
    (Backend.hol c).extract (w := w) v = Backend.isabelle.extract v ↔ w ≤ 1 := by
  constructor
  · intro h
    have a := (extract_uniform_iff (w := w) c v 1 0).1
      (fun x => congrFun (congrFun (congrFun h 1) 0) x)
    omega
  · intro h
    funext lo hi x
    exact (extract_uniform_iff c v lo hi).2 (by omega) x

theorem update_function (c : HolIndex) (pos : 0 < v) :
    (Backend.hol c).update (w := w) (v := v) = Backend.isabelle.update ↔ w ≤ 1 := by
  constructor
  · intro h
    have a := (update_uniform_iff (w := w) c 1 0 pos).1
      (fun x y => congrFun (congrFun (congrFun (congrFun h x) 1) 0) y)
    omega
  · intro h
    funext x lo hi y
    exact (update_uniform_iff c lo hi pos).2 (by omega) x y

open Core Elaboration
variable (P : Profile) (D E : TypeModel) (c : HolIndex)

theorem agree_iff (e : Symbol) (δ : TyEnv e.scheme.arity) :
    HEq (e.meaning (.hol c) P D δ) (e.meaning .isabelle P E δ) ↔ e.FieldBound P δ := by
  cases e
  case extract =>
    let w := P.width (δ (0 : Fin 2))
    let v := P.width (δ (1 : Fin 2))
    have pos : 0 < w := P.positive _
    change HEq ((Backend.hol c).extract (w := w) v) (Backend.isabelle.extract (w := w) v) ↔ w = 1
    rw [heq_iff_eq, extract_function c (P.positive _)]
    omega
  case update =>
    let w := P.width (δ (0 : Fin 2))
    let v := P.width (δ (1 : Fin 2))
    have pos : 0 < w := P.positive _
    change HEq ((Backend.hol c).update (w := w) (v := v)) (Backend.isabelle.update (w := w) (v := v)) ↔ w = 1
    rw [heq_iff_eq, update_function c (P.positive _)]
    omega
  case compat32 o | int32 o | int64 o | bits o => cases o <;> exact ⟨fun _ => .intro, fun _ => .refl _⟩
  case sized o => cases o <;> exact ⟨fun _ => .intro, fun _ => .refl _⟩
  all_goals exact ⟨fun _ => .intro, fun _ => .refl _⟩

theorem standard_cross_target {hs isrc sh si lh li xh xi ah ai} {e : Symbol}
    (h : Standard.Linked .hol hs) (i : Standard.Linked .isabelle isrc)
    (jobH : Job.install sh ⟨lh, .spec xh none ah⟩ e.publication ∈ h.development.files.jobs)
    (jobI : Job.install si ⟨li, .spec xi none ai⟩ e.publication ∈ i.development.files.jobs)
    (findH : find? .hol (sh.key xh.val) = some e) (findI : find? .isabelle (si.key xi.val) = some e)
    (size : h.prepared.size = i.prepared.size) :
    let P := Standard.wordProfile h.prepared.size
    let Q := Standard.wordProfile i.prepared.size
    let D := P.types h.prepared.types
    let E := Q.types i.prepared.types
    let u := h.development.world.frame
    let v := i.development.world.frame
    ∃ (hd : u.types = D) (di : v.types = E) (a : u.frag.Const e.scheme) (b : v.frag.Const e.scheme),
      u.lookup e.key = some ⟨_, a⟩ ∧ v.lookup e.key = some ⟨_, b⟩ ∧
      ∀ (V : HOL4.FromLem.Family.Vocabulary e.scheme.arity) (δ : TyEnv e.scheme.arity),
        let hol := HOL4.FromLem.Family.read V (.global ⟨_,a,Ty.param⟩) e.name (u.runtimeAt hd) δ
        let isa := ToIsabelle.value (ToIsabelle.encodeTable (v.runtimeAt di)) (.global ⟨_,b,Ty.param⟩) δ
        HEq hol ((ToIsabelle.nativeEquiv E δ _).symm isa) ↔ e.FieldBound P δ := by
  obtain ⟨hd,a,ha,lawH⟩ := standard_values h jobH findH
  obtain ⟨di,b,hb,lawI⟩ := standard_values i jobI findI
  refine ⟨hd, di, a, b, ha, hb, fun V δ => ?_⟩
  dsimp only
  erw [(lawH Ty.param δ).1 V, (lawI Ty.param δ).2, Equiv.symm_apply_apply]
  have hH := h.prepared.selected
  have hI := i.prepared.selected
  cases eq : h.prepared.backend with
  | isabelle => simp [eq, Backend.target] at hH
  | hol c =>
    cases eq' : i.prepared.backend with
    | hol _ => simp [eq', Backend.target] at hI
    | isabelle =>
      let P := Standard.wordProfile h.prepared.size
      let Q := Standard.wordProfile i.prepared.size
      let X := h.prepared.types
      let Y := i.prepared.types
      have l : HEq (e.instanceValue (.hol c) P X Ty.param δ) (e.meaning (.hol c) P X δ) := cast_heq _ _
      have r : HEq (e.instanceValue .isabelle Q Y Ty.param δ) (e.meaning .isabelle Q Y δ) := cast_heq _ _
      have eP : Q = P := congrArg Standard.wordProfile size.symm
      have key : HEq (e.meaning (.hol c) P X δ) (e.meaning .isabelle Q Y δ) ↔ e.FieldBound P δ := by
        rw [eP]; exact agree_iff P X Y c e δ
      exact ⟨fun k => key.mp (l.symm.trans (k.trans r)), fun k => l.trans ((key.mpr k).trans r.symm)⟩

end Silmaril.Logic.Lem.Library.Word.Proofs
