module

public import Silmaril.SSA.AssertionPowerset.Independence.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Proofs

open SSA.SepAlg Silmaril.Relational.UB

universe u
variable {H X Y Z : Type u} [SSA.SepAlg H] {S T : Set H}
    {A B : Set (Action H)} {c : Beh H X} {d : Beh H Y} {P : Post H X} {Q : Post H Y}

theorem region_valid (va : ∀ a ∈ A, Triple a.pre a.run a.post) (hc : Region A S c P) :
    Triple S c P := by
  induction hc with
  | pure Q x => exact triple_ret Q x
  | op a h => exact va a h
  | bind _ _ tc tk => exact triple_seq tc tk
  | loop _ x ti => exact triple_dagger ti x
  | frame F _ tc => exact triple_frame tc F
  | conseq _ p q tc => exact triple_mono tc p q
  | cover _ ih => exact fun h hs => ih h hs rfl

theorem commutes_iff (S : Set H) (c : Beh H X) (d : Beh H Y) :
    Commutes S c d ↔ Agree S (seq c fun x => seq d fun y => ret (x, y))
      (seq d fun y => seq c fun x => ret (x, y)) := by
  constructor
  · exact fun h => h _ _
  · intro h Z k a ha g w j
    have e := congrArg (fun v => Catastrophic.bind v (fun p => k p.1.1 p.1.2 p.2)) (h a ha g w j)
    change seq (seq c fun x => seq d fun y => ret (x, y)) (fun p => k p.1 p.2) w =
      seq (seq d fun y => seq c fun x => ret (x, y)) (fun p => k p.1 p.2) w at e
    simpa only [seq_assoc, ret_seq] using e

private theorem flip (h : Commutes (star S T) c d) : Commutes (star T S) d c := by
  rintro Z k v ⟨b, a, hb, ha, j⟩ g w l
  exact (h Z (fun x y => k y x) v ⟨a, b, ha, hb, join_comm j⟩ g w l).symm

private theorem pure_commutes (x : X) : Commutes S (ret x) d := by
  intro Z k a ha g w j
  simp only [ret_seq]

theorem seq_commutes (tc : Triple S c P) (cc : Commutes (star S T) c d)
    {k : X → Beh H Z} (ck : ∀ x, Commutes (star (P x) T) (k x) d) :
    Commutes (star S T) (seq c k) d := by
  intro W l
  simp only [seq_assoc]
  intro a ha g w j
  have e := agree_seq (triple_frame tc T) (fun _ _ _ _ _ => rfl)
    (fun x => ck x W l) a ha g w j
  exact e.trans (cc W (fun x y => seq (k x) (fun z => l z y)) a ha g w j)

theorem dagger_commutes {I : Post H X} {R : Post H Z} {f : X → Beh H (Z ⊕ X)}
    (tc : Invariant I f R) (td : Triple T d Q) (cc : ∀ x, Commutes (star (I x) T) (f x) d)
    (x : X) : Commutes (star (I x) T) (dagger f x) d := by
  have e (n : Nat) (z : X) : Commutes (star (I z) T) (approx f n z) d := by
    induction n generalizing z with
    | zero =>
      rintro W k t ⟨a, b, _, hb, j⟩ g w l
      obtain ⟨ag, _, jw⟩ := join_assoc (join_comm j) l
      have safe := ((Catastrophic.wp_iff _).mp (td hb ag w jw)).1
      change seq ⊥ _ w = seq d (fun y => seq ⊥ fun v => k v y) w
      simp only [bot_seq]
      exact ((seq_bot_iff d w).mpr safe).symm
    | succ n ih =>
      apply seq_commutes (tc z) (cc z)
      rintro (v | a)
      · exact pure_commutes v
      · exact ih a
  have sup : dagger f x = ⨆ n, approx f n x := by funext h; simp only [dagger, iSup_apply]
  intro W k a ha g w j
  rw [sup, seq_iSup_left]
  have right : (fun y => seq (⨆ n, approx f n x) (fun z => k z y)) =
      ⨆ n, fun y => seq (approx f n x) (fun z => k z y) := by
    funext y
    rw [iSup_apply, seq_iSup_left]
  rw [right, seq_iSup_right, iSup_apply, iSup_apply]
  exact iSup_congr fun n => e n x W k a ha g w j

private theorem move_region (va : ∀ a ∈ A, Triple a.pre a.run a.post)
    (hc : Region A S c P) (td : Triple T d Q)
    (comm : ∀ a ∈ A, Commutes (star a.pre T) a.run d) : Commutes (star S T) c d := by
  induction hc with
  | pure Q x => exact pure_commutes x
  | op a h => exact comm a h
  | bind tc _ hc hk => exact seq_commutes (region_valid va tc) hc hk
  | loop tf x ih => exact dagger_commutes (fun a => region_valid va (tf a)) td ih x
  | frame F _ ih =>
    rintro Z k t ⟨af, b, ⟨a, f, ha, hf, jaf⟩, hb, jt⟩ g w j
    obtain ⟨ab, jab, jt'⟩ := join_assoc (join_comm jaf) jt
    exact agree_frame (ih Z k) F t ⟨ab, f, ⟨a, b, ha, hb, jab⟩, hf, join_comm jt'⟩ g w j
  | conseq _ p _ ih =>
    rintro Z k t ⟨a, b, ha, hb, j⟩
    exact ih Z k t ⟨a, b, p ha, hb, j⟩
  | cover _ ih =>
    rintro Z k t ⟨a, b, ha, hb, j⟩
    exact ih a ha Z k t ⟨a, b, rfl, hb, j⟩

theorem regions_commute (va : ∀ a ∈ A, Triple a.pre a.run a.post)
    (vb : ∀ b ∈ B, Triple b.pre b.run b.post)
    (comm : ∀ a ∈ A, ∀ b ∈ B, Commutes (star a.pre b.pre) a.run b.run)
    (hc : Region A S c P) (hd : Region B T d Q) : Commutes (star S T) c d :=
  move_region va hc (region_valid vb hd) fun a ha =>
    flip (move_region vb hd (va a ha) (fun b hb => flip (comm a ha b hb)))

end Silmaril.SSA.AssertionPowerset.Proofs
