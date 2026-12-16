module

public import Silmaril.SSA.AssertionPowerset.Lifting.Thms

public section

namespace Silmaril.SSA.AssertionPowerset.Proofs

open _root_.SSA SSA.SepAlg
universe u
variable {H X Y Z : Type u} [SepAlg H]

theorem star_comm (U V : Set H) : star U V = star V U := by
  ext w
  exact ⟨fun ⟨a, b, u, v, j⟩ => ⟨b, a, v, u, join_comm j⟩,
    fun ⟨a, b, u, v, j⟩ => ⟨b, a, v, u, join_comm j⟩⟩

theorem star_emp (U : Set H) : star U {emp} = U := by
  ext w
  exact ⟨fun ⟨a, _, h, e, j⟩ => join_func (join_emp a) (e ▸ j) ▸ h,
    fun h => ⟨w, emp, h, rfl, join_emp w⟩⟩

theorem star_union {I : Type*} (U : I → Set H) (F : Set H) :
    star (⋃ i, U i) F = ⋃ i, star (U i) F := by
  ext w
  constructor
  · rintro ⟨a, b, h, f, j⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨i, a, b, hi, f, j⟩
  · intro h
    obtain ⟨i, a, b, hi, f, j⟩ := Set.mem_iUnion.mp h
    exact ⟨a, b, Set.mem_iUnion.mpr ⟨i, hi⟩, f, j⟩

theorem commute_equal {U V F : Set H} {c : Beh H X} {d : Beh H Y}
    {P : Post H X} {Q : Post H Y} {R : Post H Z} {k : X → Y → Beh H Z}
    (tc : Triple U c P) (td : Triple V d Q) (comm : Commutes (star U V) c d)
    (tk : ∀ x y, Triple (star (star (P x) (Q y)) F) (k x y) R) :
    Equal (star (star U V) F) (seq c fun x => seq d (k x)) (seq d fun y => seq c fun x => k x y) R := by
  have e := agree_frame (comm Z k) F
  have left : Triple (star (star U V) F) (seq c fun x => seq d (k x)) R := by
    apply triple_seq (triple_frame (triple_frame tc V) F)
    intro x
    rw [star_comm (P x) V]
    apply triple_seq (triple_frame (triple_frame td (P x)) F)
    intro y
    rw [star_comm (Q y) (P x)]
    exact tk x y
  refine ⟨left, ?_, e⟩
  intro h hh g w j
  rw [← e h hh g w j]
  exact left hh g w j

variable {S : Sig} {C : Spec H S} {G : C.Schemas} {Γ : Ctx S}
    {L M : S.LTy} {A B : S.Ty} {P : S.CTy} {ext : Bool}

theorem sub_meet (U V W : C.Refine Γ (.lab L)) :
    C.Sub W (U ⊔ V) ↔ C.Sub W U ∧ C.Sub W V :=
  sup_le_iff

theorem branch_left (t : Reg S (A :: Γ) L) (s : Reg S (B :: Γ) L)
    (v : Tm S .pure Γ (.sum A B)) (w : Tm S .pure Γ A)
    {U : C.Refine Γ .reg} {Q : C.Refine Γ (.lab L)}
    (test : ∀ γ a, a ∈ U γ .unit → C.interp.interpP v γ = .inl (C.interp.interpP w γ))
    (d : C.Typed (.case v t s) U Q) : C.Proves G ext (.case v t s) (t.subst₁ w) U Q := by
  rintro γ ⟨⟩
  apply Spec.EqDer.cover
  intro a ha
  have left := Spec.Step.caseL v t s (test γ a ha)
  have ty := (Spec.step_der left ..).mp (Spec.remove_frame (d γ .unit))
  refine Spec.lift_steps left (.subst _ t) ?_
  rw [C.interp.subst_cons, C.interp.subst_id]
  exact .refl (.conseq ty (Set.singleton_subset_iff.mpr ha) le_rfl)

theorem dead_block (t s : Lbl S Γ L M) (r : LTm S Γ (.prod L M) P)
    {U : C.Refine Γ P} {Q : C.Refine Γ (.lab L)}
    (h : C.Typed r U (fun γ => Sum.elim (Q γ) (fun _ => ∅))) :
    C.Proves G ext (.slet (.pair .stoup t) r) (.slet (.pair .stoup s) r) U Q := by
  intro γ x
  refine .slet _ (.refl (Spec.remove_frame (h γ x))) ?_
  rintro (z | a)
  · exact Spec.lift_steps (.left .stoup t) (.left .stoup s) (.refl (.stoup (Q := Q γ)))
  · exact .cover fun _ h => h.elim

theorem label_ext (t s : Lbl S Γ L (.arr A)) {U : C.Refine Γ (.lab (.arr A))}
    {Q : C.Refine Γ (.lab L)}
    (e : C.Proves G ext (.app t.wk (.var .z)) (.app s.wk (.var .z))
      (fun p _ => U p.1 p.2) (fun p => Q p.1)) : C.Proves G ext t s U Q := by
  intro γ x
  have a := Spec.lift_steps (.lam _) (.lam _) (e (γ, x) .unit)
  exact .trans (.symm (.step (.plain (.arr_eta t)) (Spec.eqder_typed a).1))
    (.trans a (.step (.plain (.arr_eta s)) (Spec.eqder_typed a).2))

end Silmaril.SSA.AssertionPowerset.Proofs
