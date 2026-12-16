module

public import Silmaril.SSA.FixIgnores.Thms
public import Silmaril.SSA.LocalOutcomes.Independence.Thms
public import Silmaril.SSA.Krishnaswami.Par.Ghost.Thms

/-! Neel Krishnaswami's λ_lab with assertions, theory §§5.2–5.4 and 8.4.
New proofs for the original ghost machine. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws.Proofs

open Nom SepAlg Ref LocalOutcomes Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {A : S.Ty} {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- Exactly when a nominal inhale can step, even if compatible parts mention old names. -/
theorem inhale_iff (h2 : NomSepAlg.W2 𝔸 W) (F : Fam 𝔸 X W) (w : W) :
    (inhaleSet F w).Nonempty ↔ ∃ x p, p ∈ F.sat x ∧ ∃ v, Join w p v := by
  constructor
  · rintro ⟨_, x, p, v, hp, j, _⟩
    exact ⟨x, p, hp, v, j⟩
  · rintro ⟨x, p, hp, j⟩
    exact inhaleSet_nonempty h2 F hp j

/-- Room is necessary and sufficient for a nonempty refill at every possible remainder. -/
theorem room_iff (h2 : NomSepAlg.W2 𝔸 W) (P : Assn I Γ) (Q : Assn I (A :: Γ)) :
    P.Room Q ↔ ∀ γ p, p ∈ P.sat γ → ∀ g w, Join g p w → (inhaleSet (Q.fam γ) g).Nonempty := by
  simp only [inhale_iff h2]
  rfl

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (h1 : NomSepAlg.W1 𝔸 W)
  (h2 : NomSepAlg.W2 𝔸 W) {P Q R : Assn I Γ} (γ : I.env Γ)

include h1 in
theorem remove_step (hq : Precise Q) {q g w : W} (hq' : q ∈ Q.sat γ) (j : Join g q w) :
    I.M.step (exhA (actSigOf S I.base) (.unit : S.Ty) ((Q.wk (A := .unit)).fam γ)) w =
      some {Res.mk ∅ ((PUnit.unit : I.ty .unit), g)} := by
  change orFault (exhaleSet ((Q.wk (A := .unit)).fam γ) w) = _
  rw [exhaleSet_eq (e := .unit) (hq γ) j hq' h1, orFault_singleton]
  rfl

include he hi h1 in
theorem remove (hq : Precise Q) {q g w : W} (hq' : q ∈ Q.sat γ) (j : Join g q w)
    {r : I.T X} {d : Finset 𝔸} (hr : Supports (↑d : Set 𝔸) r) :
    I.M.out ((I.exhale .unit (Q.wk.fam γ)).bind fun _ => r) w = I.M.out r g := by
  exact Machine.out_op_bind_uniq (Machine.withGhost_equivariant he)
    (Machine.withGhost_noInvent hi h1) (fun π hπ _ => hr π hπ) (remove_step h1 γ hq hq' j)

include he hi h1 h2 in
/-- Availability only at the remainder suffices. The private names of the refill vanish. -/
theorem cancel_at (hq : Precise Q) {g : W}
    (room : ∃ q ∈ Q.sat γ, ∃ w, Join g q w) {r : I.T X} {d : Finset 𝔸}
    (hr : Supports (↑d : Set 𝔸) r) :
    I.M.out ((I.inhale .unit (Q.wk.fam γ)).bind fun _ =>
      (I.exhale .unit (Q.wk.fam γ)).bind fun _ => r) g = I.M.out r g := by
  obtain ⟨q, hq', w, j⟩ := room
  let pt : RTm I Γ (.arr .unit) .reg :=
    .inhale .unit Q.wk (.exhale .unit Q.wk.wk (RTm.exit .unit))
  have H := outIs_inhaleExhale he hi h1 h2 (P := Q.wk (A := .unit))
    (fun δ => hq δ.1) γ g ⟨.unit, q, hq', w, j⟩
  have e := Machine.out_bind_congr (Machine.withGhost_equivariant he)
    (Machine.withGhost_noInvent hi h1) (pt.supports_den γ) (s' := ∅)
    (fun π _ => Tree.smul_ret π _) (d := fun _ => r) (fun π hπ _ => hr π hπ)
    (H.out_eq (Machine.outIs_ret (PUnit.unit : I.ty .unit) g))
  change I.M.out (((I.inhale .unit (Q.wk.fam γ)).bind fun _ =>
    (I.exhale .unit (Q.wk.fam γ)).bind fun _ => Tree.ret (PUnit.unit : I.ty .unit)).bind
      fun _ => r) g = _ at e
  simpa only [Tree.bind_assoc, Tree.ret_bind] using e

theorem supports_then {c : I.T X} {k : X → I.T Y} {a b : Finset 𝔸}
    (hc : Supports (↑a : Set 𝔸) c) (hk : FunSupports (↑b : Set 𝔸) k) :
    Supports (↑(a ∪ b) : Set 𝔸) (c.bind k) := by
  rw [Finset.coe_union]
  exact Tree.supports_bind hc hk

theorem supports_before {c : I.T (I.ty .unit)} {k : X → I.T Y} {a b : Finset 𝔸}
    (hc : Supports (↑a : Set 𝔸) c) (hk : FunSupports (↑b : Set 𝔸) k) :
    FunSupports (↑(a ∪ b) : Set 𝔸) (fun x => c.bind fun _ => k x) := by
  intro π hf x
  have e := hc π (fun i h => hf i (Finset.mem_union_left _ h))
  have f := hk π (fun i h => hf i (Finset.mem_union_right _ h)) x
  simp only [Tree.smul_bind, e, f]

include he hi h1 in
theorem after_inhale {c d : I.T X} {a b t : Finset 𝔸} {D : Set W}
    (hc : Supports (↑a : Set 𝔸) c) (hd : Supports (↑b : Set 𝔸) d)
    (hD : Supports (↑t : Set 𝔸) D) (e : I.M.Agree c d (star (Q.sat γ) D)) :
    I.M.Agree ((I.inhale .unit (Q.wk.fam γ)).bind fun _ => c)
      ((I.inhale .unit (Q.wk.fam γ)).bind fun _ => d) D := by
  have h := supports_inhale (Q.wk (A := .unit)) γ
  exact Machine.Agree.bind (Machine.withGhost_equivariant he) (Machine.withGhost_noInvent hi h1)
    h h (fun π hf _ => hc π hf) (fun π hf _ => hd π hf)
    (supports_inhalePost _ hD) (triple_inhale h1 _ hD) (fun _ _ _ _ _ => rfl) (fun _ => e)

include he hi h1 h2 in
/-- Discard an intermediate refill. The last exhale may forget information
about the refilled part. Room is relative to the part removed first. -/
theorem discard_refill (hp : Precise P) (hr : Precise R) (hqr : Q.Entails R)
    (room : P.Room (Q.wk (A := .unit))) {r : I.T X} {a : Finset 𝔸}
    (hs : Supports (↑a : Set 𝔸) r) :
    I.M.Agree ((I.exhale .unit (P.wk.fam γ)).bind fun _ =>
      (I.inhale .unit (Q.wk.fam γ)).bind fun _ => (I.exhale .unit (R.wk.fam γ)).bind fun _ => r)
      ((I.exhale .unit (P.wk.fam γ)).bind fun _ => r) (P.sat γ) := by
  have hq : Precise Q := fun γ _ _ _ _ _ _ _ j k h h' => hr γ j k (hqr γ h) (hqr γ h')
  have sr := supports_then (supports_exhale (R.wk (A := .unit)) γ) (fun π hf _ => hs π hf)
  have sq := supports_then (supports_exhale (Q.wk (A := .unit)) γ) (fun π hf _ => hs π hf)
  have si := supports_then (supports_inhale (Q.wk (A := .unit)) γ) (fun π hf _ => sr π hf)
  intro p hm g w j
  rw [remove he hi h1 γ hp hm (join_comm j) si, remove he hi h1 γ hp hm (join_comm j) hs]
  have e := after_inhale he hi h1 γ (Q := Q) sr sq (D := Set.univ) (t := ∅)
    (fun _ _ => Set.smul_set_univ) (by
      rintro _ ⟨q, f, hq', _, l⟩ t v k
      obtain ⟨u, _, ju⟩ := join_assoc l k
      exact (remove he hi h1 γ hr (hqr γ hq') (join_comm ju) hs).trans
        (remove he hi h1 γ hq hq' (join_comm ju) hs).symm)
  obtain ⟨_, q, hq', w', j'⟩ := room γ p hm g w (join_comm j)
  exact (e g (Set.mem_univ g) _ _ (join_emp g)).trans
    (cancel_at he hi h1 h2 γ hq ⟨q, hq', w', j'⟩ hs)

include he hi h1 in
theorem exhale_commutes (hq : Precise Q) {c : I.T X} {r : X → I.T Y}
    {s t : Finset 𝔸} {D : Set W} (hc : Supports (↑s : Set 𝔸) c)
    (hr : FunSupports (↑t : Set 𝔸) r) (hl : Local I.M c D)
    (hn : ∀ p ∈ D, I.M.Diverges c p ∨ ∃ o, I.M.ExitsTo c p o) :
    I.M.Agree ((I.exhale .unit (Q.wk.fam γ)).bind fun _ => c.bind r)
      (c.bind fun x => (I.exhale .unit (Q.wk.fam γ)).bind fun _ => r x)
      (star (Q.sat γ) D) := by
  have e := Machine.withGhost_equivariant (El := TyDen I.base) he
  have n := Machine.withGhost_noInvent (El := TyDen I.base) hi h1
  refine commute e n h1 (supports_exhale (Q.wk (A := .unit)) γ) hc
    (r := fun _ x => r x) (fun π hf z => hr π hf z.2) ?_ hl ?_ hn
  · intro p h
    apply of_localAct e (Machine.localAct_exhale h1 (hq γ))
    exact (remove_step h1 γ hq h (join_comm (join_emp p))).trans_ne (Option.some_ne_none _)
  · intro p h
    have H := Machine.outIs_op (remove_step h1 γ hq h (join_comm (join_emp p)))
    exact Or.inr ⟨_, (H.2.2 _).mpr rfl⟩

include he hi h1 h2 in
/-- Havoc before a disjoint local prefix disappears if repeated afterwards.
The prefix may free cells, make choices or diverge. -/
theorem havoc_past (hq : Precise Q) {c : I.T X} {r : X → I.T Y}
    {s t u : Finset 𝔸} {D : Set W} (hc : Supports (↑s : Set 𝔸) c)
    (hr : FunSupports (↑t : Set 𝔸) r) (hD : Supports (↑u : Set 𝔸) D) (hl : Local I.M c D)
    (hn : ∀ p ∈ D, I.M.Diverges c p ∨ ∃ o, I.M.ExitsTo c p o) :
    I.M.Agree ((I.havocT (Q.wk.fam γ)).bind fun _ =>
      c.bind fun x => (I.havocT (Q.wk.fam γ)).bind fun _ => r x)
      (c.bind fun x => (I.havocT (Q.wk.fam γ)).bind fun _ => r x)
      (star (Q.sat γ) D) := by
  have se := supports_exhale (Q.wk (A := .unit)) γ
  have si := supports_inhale (Q.wk (A := .unit)) γ
  have sk := supports_before si hr
  have sc := supports_then hc sk
  have sl := supports_then hc (supports_before se sk)
  have sr := supports_then se (fun π hf _ => sc π hf)
  have ex := exhale_commutes he hi h1 γ hq hc sk hl hn
  have a := after_inhale he hi h1 γ sl sr hD ex.symm
  simp only [Model.havocT, Tree.bind_assoc]
  rintro h ⟨q, p, hq', hp, j⟩ f w k
  obtain ⟨g, jg, l⟩ := join_assoc j k
  exact (remove he hi h1 γ hq hq' (join_comm l) (supports_then si (fun π hf _ => sl π hf))).trans
    ((a p hp f g jg).trans ((cancel_at he hi h1 h2 γ hq ⟨q, hq', w, join_comm l⟩ sc).trans
      ((remove he hi h1 γ hq hq' (join_comm l) sc).symm.trans (ex h ⟨q, p, hq', hp, j⟩ f w k))))

end SSA.ResourceLaws.Proofs
