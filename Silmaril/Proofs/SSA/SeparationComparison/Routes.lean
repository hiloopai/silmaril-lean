module

public import Silmaril.SSA.SeparationComparison.Frames.Defs

/-! Transport at unchanged known names, for Neel Krishnaswami's *ssa-v2*
along-frame semantics. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom SepAlg Machine

variable {A W : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  {X : Type} [Nominal A X] {M : Machine A S W} {E F : Env A W}
  {D B N : Finset A} {c d : Tree S.R X} {h k : W} {q r : E.Q}

variable {R : E.Q → F.Q → Prop} {t : F.Q}

theorem route_runs (g : Routes E F R) (e : R q t)
    (run : M.ARuns E D c h q B N d k r) :
    ∃ u, R r u ∧ M.ARuns F D c h t B N d k u := by
  induction run generalizing t with
  | refl => exact ⟨_, e, .refl ..⟩
  | step j s j' hd _ ih =>
    obtain ⟨u, eq, tail⟩ := ih e
    rw [g.frame _ _ e] at j j'
    exact ⟨u, eq, .step j s j' hd tail⟩
  | move m j hd hh _ ih =>
    obtain ⟨v, m', ev⟩ := g.move _ _ _ _ _ e m
    obtain ⟨u, eq, tail⟩ := ih ev
    rw [g.frame _ _ ev] at j
    exact ⟨u, eq, .move m' j hd hh tail⟩

theorem same_frame_div (eq : E.frame q = F.frame t)
    (div : M.ADiv E D c h q) : M.ADiv F D c h t := by
  apply ADiv.coind (fun D c h u => E.frame q = F.frame u ∧ M.ADiv E D c h q) ⟨eq, div⟩
  rintro D c h u ⟨e, hd⟩
  rcases hd.unfold with bot | ⟨w, B, c', w', h', j, step, j', disj, tail⟩
  · exact .inl bot
  rw [e] at j j'
  exact .inr ⟨w, B, c', w', h', j, step, j', disj, e, tail⟩

theorem route_infs (g : Routes E F R) (e : R q t)
    (inf : M.AInfs E D c h q) : M.AInfs F D c h t := by
  refine ⟨fun s => ∃ q, R q s.2.2.2 ∧ M.AInfs E s.1 s.2.1 s.2.2.1 q, ⟨q, e, inf⟩, ?_⟩
  rintro ⟨D, c, h, t⟩ ⟨q, e, hi⟩
  obtain ⟨⟨D', c', h', r⟩, ⟨D'', c'', h'', r'⟩, reach, last, rest⟩ := Sys.Inf.unfold hi
  obtain ⟨B, N, run, rfl⟩ := ARuns.of_reach reach
  obtain ⟨u, eu, run'⟩ := route_runs g e run
  obtain ⟨L, w, m, j, hd, hh, rfl, rfl, rfl⟩ := asys_move_iff.mp last
  obtain ⟨v, m', ev⟩ := g.move _ _ _ _ _ eu m
  rw [g.frame _ _ ev] at j
  exact ⟨_, _, run'.reach, asys_move_iff.mpr ⟨L, w, m', j, hd, hh, rfl, rfl, rfl⟩, r', ev, rest⟩

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] in
theorem project_line (p : Branch E) : Routes p.line E (fun i q => p.state i = q) := by
  constructor
  · rintro i _ rfl
    rfl
  · rintro i _ N b j rfl ⟨rfl, ev⟩
    exact ⟨_, p.edge _ _ _ ev, rfl⟩

end SSA.SeparationComparison.Proofs
