module

public import Silmaril.Proofs.SSA.RegionExchange.Bind

@[expose] public section

namespace Silmaril.SSA.RegionExchange.Proofs

open _root_.SSA AssertionPowerset AssertionPowerset.Spec SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L M N : S.LTy} {P : S.CTy} {A B : S.Ty}
    {γ : C.Env Γ} {x : C.Arg P} {U V : Set H}
    {Q : Post H (C.Exit L)} {K : Post H (C.Exit M)}

variable {s : Code C (.arr B)} {k : C.Exit (.arr B) → C.Exit M → Code C L}

theorem Binary.together (hk : Binary k) (hs : Term s) :
    ∃ (Γ : Ctx S) (t : Lbl S (B :: Γ) L M) (r : Reg S Γ (.arr B)) (γ : C.Env Γ),
      (fun b => atC (C := C) t (γ, b)) = k ∧ atC r γ .unit = s := by
  obtain ⟨_, t, γ, rfl⟩ := hk
  obtain ⟨_, r, _, δ, rfl, _⟩ := together hs (label .stoup γ)
  obtain ⟨_, ρ, σ, θ, hρ, hσ⟩ := common γ δ
  exact ⟨_, t.ren ρ.lift, r.ren σ, θ, funext (at_lift ρ hρ t),
    congrFun (at_rename σ hσ r) .unit⟩

theorem Binary.delay (hk : Binary k) (hs : Term s) :
    Label (fun a => bind s (fun b => k b a)) := by
  obtain ⟨_, t, r, γ, rfl, rfl⟩ := hk.together hs
  exact ⟨_, Proofs.delay r t, γ, at_delay r t γ⟩

theorem Binary.start (hk : Binary k) {a : Code C M} (ha : Term a) :
    Label (M := .arr B) (fun b => bind a (k b)) := by
  obtain ⟨_, t, γ, rfl⟩ := hk
  obtain ⟨_, r, _, δ, rfl, _⟩ := Proofs.together ha (label .stoup γ)
  obtain ⟨_, ρ, σ, θ, hρ, hσ⟩ := common γ δ
  refine ⟨_, .lam ((r.ren σ).wk.ssubst (t.ren ρ.lift)), θ, ?_⟩
  funext b
  rw [at_lam, at_sub, at_wk, at_lift ρ hρ, at_rename σ hσ]

theorem Binary.prepend (hk : Binary k) {l : C.Exit N → Code C M} (hl : Label l) :
    Binary (B := B) (fun b x => bind (l x) (k b)) := by
  obtain ⟨_, t, γ, rfl⟩ := hk
  obtain ⟨_, r, δ, rfl⟩ := hl
  obtain ⟨_, ρ, σ, θ, hρ, hσ⟩ := common γ δ
  refine ⟨_, (r.ren σ).wk.ssubst (t.ren ρ.lift), θ, ?_⟩
  funext b x
  rw [at_sub, at_wk, at_lift ρ hρ, at_rename σ hσ]

theorem Binary.swap {k : C.Exit (.arr B) → C.Exit (.arr A) → Code C L} (hk : Binary k) :
    Binary (B := A) (M := .arr B) (fun a b => k b a) := by
  obtain ⟨_, t, γ, rfl⟩ := hk
  exact ⟨_, flip t, γ, funext (at_flip t γ)⟩

theorem Label.comp {l : C.Exit N → Code C M} {j : C.Exit M → Code C L}
    (hl : Label l) (hj : Label j) : Label (fun a => bind (l a) j) := by
  obtain ⟨_, t, γ, rfl⟩ := hl
  obtain ⟨_, r, δ, rfl⟩ := hj
  obtain ⟨_, ρ, σ, θ, hρ, hσ⟩ := common γ δ
  exact ⟨_, (t.ren ρ).ssubst (r.ren σ), θ, by
    funext x; rw [at_sub, at_rename ρ hρ, at_rename σ hσ]⟩

/-- The induction invariant admits a label with arbitrary exits on the
left. The other term returns one value. The continuation must be expressible. -/
structure Moves (G : C.Schemas) (t : Code C M) (s : Code C (.arr B)) (U V : Set H)
    (K : Post H (C.Exit M)) (D : Post H (C.Exit (.arr B))) : Prop where
  lhs : TypedAt t U K
  rhs : TypedAt s V D
  eqn {L : S.LTy} (k : C.Exit (.arr B) → C.Exit M → Code C L) {Q : Post H (C.Exit L)} :
    Binary k → (∀ b a, TypedAt (k b a) (star (K a) (D b)) Q) →
    E G (bind t (fun a => bind s (fun b => k b a)))
      (bind s (fun b => bind t (k b))) (star U V) Q

variable {t : Code C M} {D : Post H (C.Exit (.arr B))}

theorem TypedAt.frame_left {a : Code C M} (d : TypedAt a U K) (F : Set H) :
    TypedAt a (star F U) (fun y => star F (K y)) := by
  simpa only [star_comm F] using d.frame F

theorem Moves.symm {r : Code C (.arr A)} {R : Post H (C.Exit (.arr A))}
    (h : Moves G r s U V R D) : Moves G s r V U D R := by
  refine ⟨h.rhs, h.lhs, fun {_} k {Q} hk d => ?_⟩
  rw [star_comm V]
  exact (h.eqn _ hk.swap (fun b a => by rw [star_comm]; exact d a b)).symm

theorem Moves.pure (a : C.Exit M) (ds : TypedAt s V D) :
    Moves G (pureC a) s (K a) V K D := by
  refine ⟨typed_pure a, ds, fun {_} k {Q} hk d => ?_⟩
  rw [bind_pure a (hk.delay ds.term)]
  simp only [bind_pure a (hk.row _)]
  exact E.refl (TypedAt.bind (hk.col a) (ds.frame_left (K a)) (fun b => d b a))

theorem Moves.conseq {U' : Set H} {K' : Post H (C.Exit M)} (h : Moves G t s U V K D)
    (p : U' ⊆ U) (q : K ≤ K') : Moves G t s U' V K' D := by
  refine ⟨h.lhs.conseq p q, h.rhs, fun {_} k {Q} hk d => ?_⟩
  exact (h.eqn k hk (fun b a => (d b a).conseq (star_mono_left (q a) _) le_rfl)).conseq
    (star_mono_left p V)

theorem Moves.bind {l : C.Exit M → Code C N} {R : Post H (C.Exit N)}
    (ht : Moves G t s U V K D) (hl : Label l) (hh : ∀ a, Moves G (l a) s (K a) V R D) :
    Moves G (bind t l) s U V R D := by
  refine ⟨TypedAt.bind hl ht.lhs (fun a => (hh a).lhs), ht.rhs, fun {_} k {Q} hk d => ?_⟩
  rw [bind_assoc ht.lhs.term hl (hk.delay ht.rhs.term)]
  simp only [bind_assoc ht.lhs.term hl (hk.row _)]
  have h := hk.prepend hl
  refine (E.bind (hl.comp (hk.delay ht.rhs.term)) (h.delay ht.rhs.term)
    (E.refl (ht.lhs.frame V)) (fun a => (hh a).eqn k hk d)).trans (ht.eqn _ h ?_)
  exact fun b a => TypedAt.bind (hk.row b) ((hh a).lhs.frame (D b)) (d b)

end Silmaril.SSA.RegionExchange.Proofs
