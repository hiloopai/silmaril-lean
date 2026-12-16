module

public import Silmaril.SSA.SeparationComparison.Named.Defs
public import Silmaril.Proofs.SSA.SeparationComparison.Routes

/-! Equivariant tests of one branch at a time for Neel Krishnaswami's
`AgreeNom`. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom SepAlg Machine

variable {A W : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  {X : Type} [Nominal A X] {M : Machine A S W} {E F : Env A W}
  {D B N : Finset A} {c d : Tree S.R X} {h k : W} {q r : E.Q}

section Maps
variable {f : E.Q → F.Q}

private theorem map_runs (g : Routes E F (fun q t => f q = t)) (run : M.ARuns E D c h q B N d k r) :
    M.ARuns F D c h (f q) B N d k (f r) := by
  obtain ⟨_, rfl, rr⟩ := route_runs g rfl run
  exact rr

private theorem map_exit (g : Routes E F (fun q t => f q = t)) {o : Res A (X × W)}
    (ex : M.AExitsTo E D c h q N r o) : M.AExitsTo F D c h (f q) N (f r) o := by
  obtain ⟨B, x, k, e, rfl⟩ := ex
  exact ⟨B, x, k, (map_runs g e.runs).exits rfl, rfl⟩

private theorem map_cover (g : Routes E F (fun q t => f q = t))
    (hc : M.ACovers E D c h q r) : M.ACovers F D c h (f q) (f r) := by
  obtain ⟨_, _, _, _, hr⟩ := aCovers_iff.mp hc
  exact (map_runs g hr).covers

private theorem map_div (g : Routes E F (fun q t => f q = t))
    (hd : M.ADivAt E D c h q r) : M.ADivAt F D c h (f q) (f r) := by
  obtain ⟨_, _, _, _, hr, tail⟩ := aDivAt_iff.mp hd
  exact (map_runs g hr).divAt (same_frame_div (g.frame r _ rfl) tail)

end Maps

section Orbit
variable [MulAction (FinPerm A) E.Q]

omit [Infinite A] in
private theorem edge_orbit (n : E.Named D) (p : Branch E) {t u : (p.orbit D).Q} {b : Bool}
    (m : (p.orbit D).move t N b u) : E.move t.2 N b u.2 := by
  obtain ⟨i, π, L, fix, ev, eq, rfl, er⟩ := m
  rw [eq, er, i]
  exact n.move π fix _ _ _ _ (p.edge _ _ _ ev)

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] in
private theorem support_orbit (p : Branch E) (t : (p.orbit D).Q) (s : Finset A) :
    Supports (↑s : Set A) t ↔ Supports (↑s : Set A) t.2 :=
  ⟨fun ht π fix => congrArg Prod.snd (ht π fix),
   fun ht π fix => congrArg (Prod.mk t.1) (ht π fix)⟩

omit [Infinite A] in
theorem orbit_named (p : Branch E) (n : E.Named D) : (p.orbit D).Named D := by
  constructor
  · exact fun π fix t => n.frame π fix t.2
  · rintro σ fs t N b u ⟨i, π, L, fp, ev, eq, rfl, er⟩
    refine ⟨i, σ * π, L, fun a ha => by rw [FinPerm.mul_apply, fp a ha, fs a ha], ev, ?_, ?_, ?_⟩
    · change σ • t.2 = (σ * π) • p.state t.1
      rw [eq, mul_smul]
    · rw [Finset.map_map]
      rfl
    · change σ • u.2 = (σ * π) • p.state u.1
      rw [er, mul_smul]
  · intro s t N b u sub ht m
    exact (support_orbit p _ _).mpr
      (n.made s _ _ _ _ sub ((support_orbit p _ _).mp ht) (edge_orbit n p m))

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] in
private theorem visit (p : Branch E) (D : Finset A) :
    Routes p.line (p.orbit D) (fun i t => (i, p.state i) = t) := by
  constructor
  · rintro i _ rfl
    rfl
  · rintro i _ N b j rfl ⟨eq, m⟩
    refine ⟨(j, p.state j), ⟨eq, 1, N, fun _ _ => rfl, m, (one_smul _ _).symm, ?_,
      (one_smul _ _).symm⟩, rfl⟩
    exact Finset.map_refl.symm

omit [Infinite A] in
private theorem project (n : E.Named D) (p : Branch E) :
    Routes (p.orbit D) E (fun t q => t.2 = q) := by
  constructor
  · rintro t _ rfl
    rfl
  · rintro t _ _ _ _ rfl m
    exact ⟨_, edge_orbit n p m, rfl⟩

theorem includes_of_orbits (n : E.Named D)
    (test : ∀ p : Branch E, p.state 0 = q → Includes M (p.orbit D) D c d h (0, q)) :
    Includes M E D c d h q := by
  constructor
  · intro N r o ex
    obtain ⟨p, i, rfl, rfl, _, e⟩ := exits_branch_iff.mp ex
    exact map_exit (project n p) ((test p rfl).exits _ _ _ (map_exit (visit p D) e))
  · intro r hc
    obtain ⟨p, i, rfl, rfl, _, e⟩ := covers_branch_iff.mp hc
    have e' := map_cover (visit p D) e
    exact map_cover (project n p) ((test p rfl).covers _ e')
  · intro r hd
    obtain ⟨p, i, rfl, rfl, _, e⟩ := divAt_branch_iff.mp hd
    have e' := map_div (visit p D) e
    exact map_div (project n p) ((test p rfl).divAt _ e')
  · intro hi
    obtain ⟨p, rfl, e⟩ := infs_branch_iff.mp hi
    exact route_infs (project n p) rfl ((test p rfl).infs (route_infs (visit p D) rfl e))

end Orbit

theorem refNom_iff_orbits {s : Finset A} :
    M.RefNom s c d h ↔
      ∀ (E : Env A W) [MulAction (FinPerm A) E.Q] (p : Branch E) (D : Finset A),
        s ⊆ D → E.Named D → Supports (↑D : Set A) (p.state 0) → E.Fits h (p.state 0) →
        Includes M (p.orbit D) D c d h (0, p.state 0) := by
  constructor
  · intro a E _ p D sub n hq fit
    have t := orbit_named p n
    have k := (support_orbit (D := D) p (0, p.state 0) D).mpr hq
    exact ⟨a.exits _ _ _ sub t k fit, a.covers _ _ _ sub t k fit,
      a.divAt _ _ _ sub t k fit, a.infs _ _ _ sub t k fit⟩
  · intro test
    have inc (E : Env A W) [MulAction (FinPerm A) E.Q] (D : Finset A) (q : E.Q)
        (sub : s ⊆ D) (n : E.Named D) (hq : Supports (↑D : Set A) q) (fit : E.Fits h q) :
        Includes M E D c d h q := by
      apply includes_of_orbits n
      rintro p rfl
      exact test E p D sub n hq fit
    exact ⟨fun E _ D q sub n hq fit => (inc E D q sub n hq fit).exits,
      fun E _ D q sub n hq fit => (inc E D q sub n hq fit).covers,
      fun E _ D q sub n hq fit => (inc E D q sub n hq fit).divAt,
      fun E _ D q sub n hq fit => (inc E D q sub n hq fit).infs⟩

theorem agreeNom_iff_orbits {s : Finset A} :
    M.AgreeNom s c d h ↔
      ∀ (E : Env A W) [MulAction (FinPerm A) E.Q] (p : Branch E) (D : Finset A),
        s ⊆ D → E.Named D → Supports (↑D : Set A) (p.state 0) → E.Fits h (p.state 0) →
        Includes M (p.orbit D) D c d h (0, p.state 0) ∧
          Includes M (p.orbit D) D d c h (0, p.state 0) := by
  rw [agreeNom_iff, refNom_iff_orbits, refNom_iff_orbits]
  exact ⟨fun a E _ p D sub n k j => ⟨a.1 E p D sub n k j, a.2 E p D sub n k j⟩,
    fun a => ⟨fun E _ p D sub n k j => (a E p D sub n k j).1,
      fun E _ p D sub n k j => (a E p D sub n k j).2⟩⟩

theorem named_line_no_fresh {f : ℕ → W} {e : ℕ → Option (Finset A × Bool)}
    [MulAction (FinPerm A) (line f e).Q] {i j : (line f e).Q} {b : Bool}
    (n : (line f e).Named D) (k : Supports (↑D : Set A) i)
    (m : (line f e).move i N b j) (fresh : Disjoint N D) : N = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (D ∪ N)
  let π := FinPerm.swap a l
  have fix (x : A) (hx : x ∈ D) : π x = x :=
    FinPerm.swap_apply_of_ne_of_ne (fun eq => Finset.disjoint_left.mp fresh ha (eq ▸ hx))
      (fun eq => hl (Finset.mem_union_left _ (eq ▸ hx)))
  have m' := n.move π fix _ _ _ _ m
  rw [k π fix] at m'
  have eq := (Prod.mk.inj (Option.some.inj (m.2.symm.trans m'.2))).1
  have hm : l ∈ N.map π.toEmbedding := Finset.mem_map.mpr ⟨a, ha, FinPerm.swap_apply_left ..⟩
  exact hl (Finset.mem_union_right _ (eq.symm ▸ hm))

end SSA.SeparationComparison.Proofs
