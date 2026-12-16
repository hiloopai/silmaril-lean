module

public import Silmaril.SSA.AssertionPowerset.Exact.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Proofs

open Silmaril.Relational.UB SSA.SepAlg

universe u
variable {H X Y Z : Type u} [SSA.SepAlg H] {S T : Set H}
    {c : Beh H X} {d : Beh H Y} {k : X → Beh H Y} {P : Post H X} {R : Post H Y}

theorem exact_iff (S : Set H) (c : Beh H X) :
    Exact S c ↔ ∀ h ∈ S, ∀ g w, Join h g w →
      c w = Catastrophic.defined {p | ∃ a, Out c h p.1 a ∧ Join a g p.2} := by
  have test (h g : H) (Q : X × H → Prop) :
      Catastrophic.wp Q (Catastrophic.defined {p | ∃ a, Out c h p.1 a ∧ Join a g p.2}) ↔
        ∀ x a, Out c h x a → ∀ v, Join a g v → Q (x, v) := by
    exact ⟨fun f x a o v j => f (x, v) ⟨a, o, j⟩,
      fun f p ⟨a, o, j⟩ => f p.1 a o p.2 j⟩
  constructor
  · exact fun e h hs g w j => wp_ext fun Q => (e h hs g w j Q).trans (test h g Q).symm
  · intro e h hs g w j Q
    rw [e h hs g w j, test]

theorem triple_out (hc : Triple S c P) {h : H} (hs : h ∈ S) {x : X} {a : H}
    (o : Out c h x a) : a ∈ P x := by
  obtain ⟨v, hv, j⟩ := ((Catastrophic.wp_iff _).mp (hc hs emp h (join_emp h))).2 (x, a) o
  have e : a = v := join_func j (join_emp v)
  exact e.symm ▸ hv

theorem exact_triple (hc : Exact S c)
    (post : ∀ h ∈ S, ∀ x a, Out c h x a → a ∈ P x) : Triple S c P :=
  fun h hs g w j => (hc h hs g w j _).mpr fun x a o _ v => ⟨a, post h hs x a o, v⟩

theorem out_seq (tc : Triple S c P) (tk : ∀ x, Triple (P x) (k x) R)
    {h : H} (hs : h ∈ S) (y : Y) (b : H) :
    Out (seq c k) h y b ↔ ∃ x a, Out c h x a ∧ Out (k x) a y b := by
  have safe := ((Catastrophic.wp_iff _).mp (triple_seq tc tk hs emp h (join_emp h))).1
  unfold Out seq
  rw [Catastrophic.forget_bind_of_ne_top safe]
  simp only [Set.mem_iUnion, Prod.exists, exists_prop]

/-- It suffices that the intermediate heap fits alongside the frame.
The prefix may shrink the domain or the suffix may grow it. -/
theorem exact_seq (tc : Triple S c P) (tk : ∀ x, Triple (P x) (k x) R)
    (ec : Exact S c) (ek : ∀ x, Exact (P x) (k x))
    (fit : NoAlloc S c ∨ ∀ x, NoFree (P x) (k x)) : Exact S (seq c k) := by
  intro h hs g w j Q
  rw [seq, Catastrophic.wp_bind, ec h hs g w j]
  constructor
  · intro f y b o v jb
    obtain ⟨x, a, o₁, o₂⟩ := (out_seq tc tk hs y b).mp o
    have ha := triple_out tc hs o₁
    obtain ⟨m, jm⟩ : Compatible a g := fit.elim
      (fun nf => nf h hs x a o₁ g ⟨w, j⟩) (fun ng => ng x a ha y b o₂ g ⟨v, jb⟩)
    exact (ek x a ha g m jm Q).mp (f x a o₁ m jm) y b o₂ v jb
  · intro f x a o₁ m jm
    apply (ek x a (triple_out tc hs o₁) g m jm Q).mpr
    exact fun y b o₂ v jb => f y b ((out_seq tc tk hs y b).mpr ⟨x, a, o₁, o₂⟩) v jb

private theorem rotate {a b r br w : H} (j : Join b r br) (k : Join a br w) :
    ∃ ar, Join a r ar ∧ Join b ar w := by
  obtain ⟨ab, l, m⟩ := join_assoc' k j
  exact join_assoc (join_comm l) m

private theorem swap_wp (ec : Exact S c) (ed : Exact T d)
    (fit : NoFree S c ∨ NoAlloc T d) (k : X → Y → Beh H Z)
    {a b t r w : H} (ha : a ∈ S) (hb : b ∈ T) (j : Join a b t) (l : Join t r w)
    (Q : Z × H → Prop)
    (h : Catastrophic.wp Q (seq d (fun y => seq c (fun x => k x y)) w)) :
    Catastrophic.wp Q (seq c (fun x => seq d (k x)) w) := by
  obtain ⟨br, jbr, jw⟩ := join_assoc j l
  obtain ⟨ar, jar, kw⟩ := rotate jbr jw
  rw [seq, Catastrophic.wp_bind, ec a ha br w jw]
  intro x v oc m jm
  obtain ⟨vr, jvr, km⟩ := rotate jbr jm
  change Catastrophic.wp Q (seq d (k x) m)
  rw [seq, Catastrophic.wp_bind, ed b hb vr m km]
  intro y s od z kz
  obtain ⟨sr, jsr, jz⟩ := rotate jvr kz
  obtain ⟨n, kn⟩ : Compatible s ar := by
    rcases fit with nf | na
    · obtain ⟨n, jn⟩ := nf a ha x v oc sr ⟨z, jz⟩
      obtain ⟨ar', jar', kn⟩ := rotate jsr jn
      exact ⟨n, join_func jar' jar ▸ kn⟩
    · exact na b hb y s od ar ⟨w, kw⟩
  obtain ⟨sr', jsr', jn⟩ := rotate jar kn
  have jn' : Join a sr n := join_func jsr' jsr ▸ jn
  rw [seq, Catastrophic.wp_bind, ed b hb ar w kw] at h
  have h' : Catastrophic.wp Q (seq c (fun x => k x y) n) := h y s od n kn
  rw [seq, Catastrophic.wp_bind, ec a ha sr n jn'] at h'
  exact h' x v oc z jz

theorem exact_commutes (ec : Exact S c) (ed : Exact T d)
    (cd : NoFree S c ∨ NoAlloc T d) (dc : NoFree T d ∨ NoAlloc S c) :
    Commutes (star S T) c d := by
  rintro Z k _ ⟨a, b, ha, hb, j⟩ r w l
  exact wp_ext fun Q => ⟨swap_wp ed ec dc (fun y x => k x y) hb ha (join_comm j) l Q,
    swap_wp ec ed cd k ha hb j l Q⟩

theorem noFree_seq (tc : Triple S c P) (tk : ∀ x, Triple (P x) (k x) R)
    (hc : NoFree S c) (hk : ∀ x, NoFree (P x) (k x)) : NoFree S (seq c k) := by
  intro h hs y b o g j
  obtain ⟨x, a, oc, ok⟩ := (out_seq tc tk hs y b).mp o
  exact hc h hs x a oc g (hk x a (triple_out tc hs oc) y b ok g j)

theorem noAlloc_seq (tc : Triple S c P) (tk : ∀ x, Triple (P x) (k x) R)
    (hc : NoAlloc S c) (hk : ∀ x, NoAlloc (P x) (k x)) : NoAlloc S (seq c k) := by
  intro h hs y b o g j
  obtain ⟨x, a, oc, ok⟩ := (out_seq tc tk hs y b).mp o
  exact hk x a (triple_out tc hs oc) y b ok g (hc h hs x a oc g j)

end Silmaril.SSA.AssertionPowerset.Proofs
