module

public import Silmaril.Proofs.SSA.MorphismCompleteness.ObservedSquare
public import Silmaril.Proofs.SSA.MorphismCompleteness.Correspondence
public import Silmaril.Proofs.SSA.MorphismCompleteness.RigidLabels

/-! Neel Krishnaswami's C3. Both simulation guards supply the size bounds and forward steps needed for cycle transport. -/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness.Counter.Proofs

open _root_.SSA Ref Nom
open scoped Conservativity.Uniformity

variable {Γ : Ctx sig} {l k j i : sig.LTy} {γ : model.env Γ}

def LabSame (M : LTyR model Γ k) (t u : RTm model Γ l (.lab k)) : Prop :=
  ∀ γ x, PUnit.unit ∈ M.at γ x → see t γ x = see u γ x

def RegSame (P : Assn model Γ) (r s : RTm model Γ l .reg) : Prop :=
  ∀ γ, PUnit.unit ∈ P.sat γ → see r γ = see s γ

theorem lab_out {t : RTm model Γ l (.lab k)} {x y} :
    (see t γ x).out y ↔ Returns (t.den γ x) y := (correct t γ x).exits y

theorem lab_post {t : RTm model Γ l (.lab k)} {L : LTyR model Γ l} {M : LTyR model Γ k}
    (ht : TypLab L t M) {x y} (hx : PUnit.unit ∈ M.at γ x) (p : (see t γ x).out y) :
    PUnit.unit ∈ L.at γ y := post (ht γ x) hx (lab_out.mp p)

private theorem unique_out {t : RTm model Γ l (.lab k)} {x a b}
    (one : model.M.OneOut (t.den γ x) .unit) (ha : (see t γ x).out a) (hb : (see t γ x).out b) :
    a = b := same_value (one.exits_eq (lab_out.mp ha).choose_spec (lab_out.mp hb).choose_spec)

private theorem size_eq {L : LTyR model Γ l} {M : LTyR model Γ k} {t : RTm model Γ l (.lab k)}
    {m : Mode} {φ : Fx} (d : Der specs (Grades.blind model) (.lab m (L.set .one) t (M.set φ)))
    {π} (p : φ.has π) {x y} (hx : PUnit.unit ∈ M.at γ x) (q : (see t γ x).out y) :
    size l.erase y = size k.erase x :=
  size_preserved (π := π) d (by rwa [LTyR.at_set]) (by rwa [LTyR.fx_set_apply]) (lab_out.mp q)

variable {K : LTyR model Γ k} {M : LTyR model Γ j} {M' : LTyR model Γ i}
    {t : RTm model Γ (.prod k j) (.lab j)} {u : RTm model Γ (.prod k i) (.lab i)}
    {h : RTm model Γ i (.lab j)} {m n : Mode} {φ ψ χ : Fx}

noncomputable abbrev left (t : RTm model Γ (.prod k j) (.lab j)) (h : RTm model Γ i (.lab j)) :
    RTm model Γ (.prod k i) (.lab j) :=
  t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))

theorem observed_square (eq : LabSame M (left t h) (h.ssubst u)) :
    Obs.Square (fun x => PUnit.unit ∈ M.at γ x) (see t γ) (see u γ) (see h γ) := by
  intro x hx
  have e := eq γ x hx
  simp only [left, see_stoup, compose, see] at e
  exact e

variable (dt : Der specs (Grades.blind model) (.lab m ((LTyR.prod K M).set .one) t (M.set φ)))
    (du : Der specs (Grades.blind model) (.lab n ((LTyR.prod K M').set .one) u (M'.set ψ)))
    (dh : Der specs (Grades.blind model) (.lab .tot (M'.set .one) h (M.set χ)))
    (sq : EqLab (.prod K M') (left t h) (h.ssubst u) M)
    (guard : χ.det ∨ (φ.det ∧ ψ.nb)) (eq : LabSame M (left t h) (h.ssubst u))

/-- A deterministic source step rules out divergence anywhere on
the other side of the square, even before selecting a target output. -/
private theorem no_div (dh : Der specs (Grades.blind model) (.lab .tot (M'.set .one) h (M.set χ)))
    (sq : EqLab (.prod K M') (left t h) (h.ssubst u) M)
    {a b c} (ha : PUnit.unit ∈ M.at γ a) (hc : PUnit.unit ∈ M.at γ c)
    (one : model.M.OneOut (t.den γ a) .unit)
    (r : (see t γ a).out (.inr c)) (p : (see h γ a).out b) :
    ¬ model.M.Diverges (u.den γ b) .unit := by
  intro hd
  have dr : model.M.Diverges ((h.ssubst u).den γ a) .unit := by
    rw [RTm.den_ssubst]
    exact Machine.Diverges.bind_right (label_sup u γ) (lab_out.mp p).choose_spec
      (Finset.disjoint_empty_right _) hd
  have ab := eqLab_iff.mp sq
  have nf := (ab.1 γ a _ ha .unit .unit trivial).1
  have e := Machine.out_eq_iff.mp (ab.2.2 γ a _ ha .unit .unit trivial)
  have dl := (e.2 nf).2.mpr dr
  rw [left, RTm.den_sim_left] at dl
  have hr := (lab_out.mp r).choose_spec
  rcases Machine.Diverges.of_bind equiv ((label_sup t γ).apply a) dl ∅ with bad | ⟨_, z, _, s, _, bad⟩
  · rcases one.2 with ⟨_, no⟩ | ⟨_, _, no, _⟩
    · exact no _ ⟨_, _, _, hr, rfl⟩
    · exact no bad
  · have e : z = .inr c := same_value (one.exits_eq s hr)
    subst z
    rcases Machine.Diverges.of_bind equiv ((label_sup h γ).apply c) bad ∅ with bad | ⟨_, _, _, _, _, bad⟩
    · exact (((validLab_one_iff.mp (sound dh) γ c).1.2 _ hc .unit .unit trivial).1) bad
    · exact model.M.not_diverges_ret bad

include dt du dh sq guard eq in
theorem guarded {a} (ha : PUnit.unit ∈ M.at γ a) :
    Obs.iter (see t γ) a = (see h γ a).bind (Obs.iter (see u γ)) := by
  let I := fun a => PUnit.unit ∈ M.at γ a
  have ht := validLab_one_iff.mp (sound dt)
  have hu := validLab_one_iff.mp (sound du)
  have hh := validLab_one_iff.mp (sound dh)
  have inv (a c) (ia : I a) (r : Obs.back (see t γ) a c) : I c :=
    post (ht γ a).triple ia (lab_out.mp r)
  have med {a b} (ia : I a) (p : (see h γ a).out b) : PUnit.unit ∈ M'.at γ b :=
    post (hh γ a).triple ia (lab_out.mp p)
  have total (a) (ia : I a) : ∃ b, (see h γ a).out b := by
    obtain ⟨b, p⟩ := total_return dh ia
    exact ⟨b, lab_out.mpr p⟩
  have none (a) (ia : I a) : ¬ (see h γ a).marked :=
    fun p => ((hh γ a).1.2 _ ia .unit .unit trivial).1 ((correct h γ a).diverges p)
  have s := observed_square (γ := γ) eq
  apply s.iterate ha inv (size j.erase) (size i.erase) (finite_size _) (finite_size _) total none
  · intro a b c ia p r
    have ic := inv a c ia r
    rcases guard with det | ⟨det, nb⟩
    · obtain ⟨d, q⟩ := total c ic
      obtain ⟨b', p', u'⟩ := (s.step ia d).mp ⟨c, r, q⟩
      have o := (hh γ a).2.2.1 det _ ia .unit .unit trivial
      obtain rfl := unique_out o p' p
      exact ⟨d, u', q⟩
    · have o := (ht γ a).2.2.1 det _ ia .unit .unit trivial
      have n := (hu γ b).2.2.2 nb _ (med ia p) .unit .unit trivial
      obtain ⟨_, _, y, _, q, _⟩ := n.2.1.resolve_left (no_div dh sq ia ic o r p)
      have ret : (see u γ b).out y := lab_out.mpr ⟨_, q⟩
      cases y with
      | inl y =>
        have exit := (s.exit ia y).mpr ⟨b, p, ret⟩
        exact (Sum.inl_ne_inr (unique_out o exit r)).elim
      | inr d =>
        obtain ⟨v, r', p'⟩ := (s.step ia d).mpr ⟨b, p, ret⟩
        obtain rfl := Sum.inr.inj (unique_out o r' r)
        exact ⟨d, ret, p'⟩
  · intro a b c d ia p r v q
    rcases guard with det | ⟨det, nb⟩
    · exact .inl (size_eq dh (π := .det) det (inv _ _ ia r) q).symm
    · exact .inr ⟨size_eq dt (π := .det) det ia r, size_eq du (π := .nb) nb (med ia p) v⟩

end Silmaril.SSA.MorphismCompleteness.Counter.Proofs
