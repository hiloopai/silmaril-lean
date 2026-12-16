module

public import Silmaril.Proofs.SSA.RecordObstruction.Record

/-! A name-free tag turns an arbitrary meet failure into a failure of
existential hiding with the same terms, stoup, and context. -/

@[expose] public noncomputable section
namespace SSA.RecordObstruction.Proofs
open Ref Nom BaseStructure BaseRuleRepair
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy}
  {L : LTyR I Γ l} {M N : LTyR I Γ k} {t u : RTm I Γ l (.lab k)}

theorem sub (h : ∀ γ x, N.at γ x ⊆ M.at γ x) : SubD M (N.set .none) := by
  induction M with
  | top => cases N; exact .top
  | arr A P φ =>
    cases N
    exact .arr (fun δ => h δ.1 δ.2) (Fx.le_none _)
  | prod a b ih ik =>
    cases N with
    | prod x y =>
      exact .prod (ih (N := x) fun γ z => h γ (.inl z)) (ik (N := y) fun γ z => h γ (.inr z))

theorem down (h : ∀ γ x, N.at γ x ⊆ M.at γ x) (d : Der Sg E (.eqLab L t u M)) :
    Der Sg E (.eqLab L t u N) :=
  (d.subEq (sub h)).effEqLab rfl (N.set_set .none .none)

theorem transfer (h : ∀ γ x, M.at γ x = N.at γ x) (d : Separation Sg E L t u M) :
    Separation Sg E L t u N := by
  have s : SubD (M.set .none) (N.set .none) := sub (by intro γ x; rw [LTyR.at_set, h])
  exact ⟨d.left.subLab s, d.right.subLab s, fun e => d.fails (down (fun γ x => (h γ x).subset) e)⟩

theorem typed_meet (d : TypedEquation Sg E L t u M) (e : TypedEquation Sg E L t u N) :
    Der Sg E (.lab .part L t ((M.meet N).set .none)) ∧
    Der Sg E (.lab .part L u ((M.meet N).set .none)) := by
  have v : SubD ((M.set .none).meet (N.set .none)) ((M.meet N).set .none) :=
    sub (by intro γ x; rw [LTyR.at_meet, LTyR.at_meet, LTyR.at_set, LTyR.at_set])
  exact ⟨(d.left.meet e.left).subLab v, (d.right.meet e.right).subLab v⟩

private theorem mark (g : EffectSubst E) (d : TypedEquation Sg E L t u M) (v : Tm S .pure Γ Bit) :
    TypedEquation Sg E L.wk t.wk u.wk (M.wk.and (Assn.eqTop v)) := by
  have a : SubD (M.set .none).wk ((M.wk.and (Assn.eqTop v)).set .none) := sub (by
    intro γ x
    rw [LTyR.at_and, LTyR.at_wk, LTyR.at_wk, LTyR.at_set]
    exact Set.inter_subset_left)
  exact ⟨.subLab (weaken_nameFree g d.left Bit bit_free) a,
    .subLab (weaken_nameFree g d.right Bit bit_free) a,
    down (by intro γ x; rw [LTyR.at_and]; exact Set.inter_subset_left)
      (weaken_nameFree g d.equation Bit bit_free)⟩

theorem tagged_eq (g : EffectSubst E) (d : TypedEquation Sg E L t u M)
    (e : TypedEquation Sg E L t u N) :
    TypedEquation Sg E L.wk t.wk u.wk (tagged M N) := by
  have p := mark g d yes
  have q := mark g e no
  obtain ⟨a, b⟩ := typed_meet p q
  refine ⟨a, b, separated g p q ?_⟩
  intro γ x
  rw [LTyR.at_and, LTyR.at_and]
  rintro ⟨_, ⟨⟨_, ha⟩, _⟩, _, ⟨⟨_, hb⟩, _⟩, _⟩
  have h := ha.symm.trans hb
  simp [Model.val] at h

theorem hide (γ : I.env Γ) (x : I.lab k) :
    (M.meet N).at γ x = (tagged M N).ex.at γ x := by
  ext w
  simp only [tagged, LTyR.at_ex, LTyR.at_meet, LTyR.at_and, LTyR.at_wk]
  constructor
  · rintro (h | h)
    · exact ⟨I.val yes γ, .inl ⟨h, rfl⟩⟩
    · exact ⟨I.val no γ, .inr ⟨h, rfl⟩⟩
  · rintro ⟨_, h | h⟩
    · exact .inl h.1
    · exact .inr h.1

end SSA.RecordObstruction.Proofs
