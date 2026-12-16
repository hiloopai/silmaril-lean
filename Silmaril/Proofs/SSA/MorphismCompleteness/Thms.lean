module

public import Silmaril.SSA.MorphismCompleteness.Defs

/-!
# Relative completeness of nominal point tests

New proofs for Neel Krishnaswami's *ssa-v2*, assertions §6.4 and ideas §6.8.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness.Proofs

open _root_.SSA Ref Nom

variable {X : Type*}

/-- On a safe computation, the test decides absence of the given outcome. -/
theorem excludes_some (U : Set X) (x : X) : excludes (some U) x ↔ x ∉ U := by
  change (∀ y ∈ U, y ≠ x) ↔ _
  exact ⟨fun h hx => h x hx rfl, fun h y hy e => h (e ▸ hy)⟩

/-- The extra safety bit is essential off the typed domain. -/
theorem outcome_ext {d e : Option (Set X)} :
    d = e ↔ (d = none ↔ e = none) ∧ ∀ x, excludes d x ↔ excludes e x := by
  refine ⟨fun h => by subst e; exact ⟨Iff.rfl, fun _ => Iff.rfl⟩, ?_⟩
  rintro ⟨safe, tests⟩
  cases d with
  | none => exact (safe.mp rfl).symm
  | some U =>
    cases e with
    | none => cases safe.mpr rfl
    | some V =>
      congr 1
      ext x
      exact not_iff_not.mp ((excludes_some U x).symm.trans ((tests x).trans (excludes_some V x)))

/-- A fault and a safe computation that can produce every outcome fail all point tests. -/
theorem fault_full (x : X) : excludes none x ↔ excludes (some Set.univ) x := by
  rw [excludes_some]
  exact ⟨False.elim, fun h => (h trivial).elim⟩

/-- Testing only ordinary returns confuses blocking with divergence. -/
theorem missing_divergence (x : X) :
    excludes (some ∅) (some x) ↔ excludes (some {none}) (some x) := by
  simp [excludes_some]

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l k : S.LTy}
    {L : LTyR I Γ l} {P : Assn I Γ} {r s : RTm I Γ l .reg}
    {M : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}

/-- The point parameter must move with the environment and state. -/
theorem query_smul (h : I.M.Equivariant) (π : FinPerm N) (γ : I.env Γ) (w : W)
    (o : Outcome I l) :
    (γ, w, o) ∈ query P r → (π • γ, π • w, o.map (π • ·)) ∈ query P r := by
  rintro ⟨⟨a, ha, g, hg⟩, test⟩
  refine ⟨⟨π • a, (P.mem_smul_iff π γ a).mpr ha, π • g, NomSepAlg.join_smul π hg⟩, ?_⟩
  change excludes (I.M.out (r.den (π • γ)) (π • w)) _
  rw [← (show π • r.den γ = r.den (π • γ) from RTm.den_smul π r γ), Machine.out_smul h]
  cases hd : I.M.out (r.den γ) w with
  | none => rw [hd] at test; exact test.elim
  | some U =>
    rw [hd, excludes_some] at test
    rw [Option.map_some, excludes_some]
    rintro ⟨y, hy, eq⟩
    have : y = o := by
      cases y <;> cases o <;> simp_all
    exact test (this ▸ hy)

private theorem recover {c d : I.T (I.lab l)} {U : Set W} {Q : Set (I.lab l × W)}
    (a : I.M.Triple c U Q) (b : I.M.Triple d U Q)
    (test : ∀ w ∈ extensions U, ∀ o, excludes (I.M.out c w) o ↔ excludes (I.M.out d w) o) :
    I.M.Agree c d U := by
  intro h hh g w join
  apply outcome_ext.mpr
  refine ⟨?_, test w ⟨h, hh, g, join⟩⟩
  simp only [Machine.out, ite_eq_right (a h hh g w join).1, ite_eq_right (b h hh g w join).1,
    Option.some_ne_none]


/-- Exact decomposition of the port's framed equation, for all refined regions. -/
theorem eqReg_iff :
    EqReg L r s P ↔ TypReg L r P ∧ TypReg L s P ∧ query P r = query P s := by
  rw [EqReg, validReg_none_iff, validReg_none_iff]
  constructor
  · rintro ⟨a, b, eq⟩
    refine ⟨a, b, Set.ext ?_⟩
    rintro ⟨γ, w, o⟩
    change (_ ∧ excludes (I.M.out (r.den γ) w) o) ↔ (_ ∧ excludes (I.M.out (s.den γ) w) o)
    apply and_congr_right
    rintro ⟨h, hh, g, hg⟩
    rw [eq γ h hh g w hg]
  · rintro ⟨a, b, eq⟩
    refine ⟨a, b, fun γ => recover (a γ) (b γ) ?_⟩
    intro w hw o
    have q := Set.ext_iff.mp eq (γ, w, o)
    exact ⟨fun h => (q.mp ⟨hw, h⟩).2, fun h => (q.mpr ⟨hw, h⟩).2⟩

/-- Records of labels are compared entry by entry. -/
theorem eqLab_iff :
    EqLab L t u M ↔ TypLab L t M ∧ TypLab L u M ∧ labQuery M t = labQuery M u := by
  rw [EqLab, validLab_none_iff, validLab_none_iff]
  constructor
  · rintro ⟨a, b, eq⟩
    refine ⟨a, b, Set.ext ?_⟩
    rintro ⟨γ, x, w, o⟩
    change (_ ∧ excludes (I.M.out (t.den γ x) w) o) ↔ (_ ∧ excludes (I.M.out (u.den γ x) w) o)
    apply and_congr_right
    rintro ⟨h, hh, g, hg⟩
    rw [eq γ x h hh g w hg]
  · rintro ⟨a, b, eq⟩
    refine ⟨a, b, fun γ x => recover (a γ x) (b γ x) ?_⟩
    intro w hw o
    have q := Set.ext_iff.mp eq (γ, x, w, o)
    exact ⟨fun h => (q.mp ⟨hw, h⟩).2, fun h => (q.mpr ⟨hw, h⟩).2⟩

variable {sg : Specs I} {e : EffAlg I}

/-- Supply `Ref.Der.sound` at any model with valid specifications and equations. -/
theorem extReg_iff (sound : ∀ {j}, Der sg e j → j.Valid) :
    ExtReg sg e L r s P ↔ Typed sg e L r P ∧ Typed sg e L s P ∧ EqReg L r s P := by
  constructor
  · rintro ⟨a, b, f, g⟩
    exact ⟨a, b, eqReg_iff.mpr
      ⟨(sound a.choose_spec).typ, (sound b.choose_spec).typ, Set.Subset.antisymm f g⟩⟩
  · rintro ⟨a, b, eq⟩
    have h := (eqReg_iff.mp eq).2.2
    exact ⟨a, b, h.subset, h.symm.subset⟩

theorem extLab_iff (sound : ∀ {j}, Der sg e j → j.Valid) :
    ExtLab sg e L t u M ↔ Der sg e (.lab .part L t (M.set .none)) ∧
      Der sg e (.lab .part L u (M.set .none)) ∧ EqLab L t u M := by
  constructor
  · rintro ⟨a, b, f, g⟩
    exact ⟨a, b, eqLab_iff.mpr
      ⟨validLab_none_iff.mp (sound a), validLab_none_iff.mp (sound b), Set.Subset.antisymm f g⟩⟩
  · rintro ⟨a, b, eq⟩
    have h := (eqLab_iff.mp eq).2.2
    exact ⟨a, b, h.subset, h.symm.subset⟩

/-- For any fragment, typing completeness at the very same contract is necessary
and sufficient for completeness by a final (Ext). Necessity uses self-equations. -/
theorem complete_iff (F : RTm I Γ l .reg → Prop) :
    (∀ r s, F r → F s → EqReg L r s P → ExtReg sg e L r s P) ↔
      ∀ r, F r → TypReg L r P → Typed sg e L r P := by
  constructor
  · intro h r hr t
    exact (h r r hr hr (eqReg_iff.mpr ⟨t, t, rfl⟩)).left
  · intro h r s hr hs eq
    obtain ⟨a, b, q⟩ := eqReg_iff.mp eq
    exact ⟨h r hr a, h s hs b, q.subset, q.symm.subset⟩

end Silmaril.SSA.MorphismCompleteness.Proofs
