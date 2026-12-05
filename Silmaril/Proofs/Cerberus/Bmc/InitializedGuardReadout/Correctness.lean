module

public import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Defs
import Silmaril.Cerberus.Bmc.ConcreteSelection.Thms
import Silmaril.Cerberus.Bmc.CoreGuard.Thms
import Silmaril.Cerberus.Bmc.CoreActionMetadata.Thms
import Silmaril.Cerberus.Bmc.ScopedBody.Thms
import Silmaril.Cerberus.Bmc.CoreVariadic.Thms
import Silmaril.Cerberus.Bmc.InitializedCandidate.Thms
import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Thms
import Silmaril.Cerberus.Bmc.Preexec.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedGuardReadout

open Silmaril.Cerberus Core Core.Dynamics
open Bmc Bmc.CoreAdapter Bmc.CorePreexec Bmc.CoreVariadic Bmc.Preexec Bmc.PreexecCat Bmc.InitializedGuardReadout
open Bmc.ConcreteSelection (Evaluates Erases)
open Bmc.DirectScalarCandidate (sequenceSites armSequenceSites SeqSite)

variable {σ a : Type}

theorem collects_unique {file : Program} {fuel : Nat} {results : ReadCells} {env : Env} {Row : Type}
    {emit : Env → Occurrence Codec.wireModel a → Row} {p : Path} {e : E Codec.wireModel a} {xs ys : List Row}
    (h : CollectsWith file fuel results emit env p e xs) (h' : CollectsWith file fuel results emit env p e ys) : xs = ys := by
  refine CollectsWith.rec
    (motive_1 := fun env p e xs _ => ∀ ys, CollectsWith file fuel results emit env p e ys → xs = ys)
    (motive_2 := fun env p i es xs _ => ∀ ys, CollectsWithArms file fuel results emit env p i es ys → xs = ys)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h ys h'
  · intro _ _ _ _ _ hh
    cases hh
    rfl
  · intro _ _ _ _ _ hh
    cases hh
    rfl
  · intro _ _ _ _ _ _ _ _ he _ ih _ hh
    cases hh with
    | branch he' hh => cases Evaluates.unique he he'; exact ih _ hh
  · intro _ _ _ _ _ _ _ _ _ _ he hm _ ih _ hh
    cases hh with
    | let_ he' hm' hh =>
      cases Evaluates.unique he he'
      rw [hm] at hm'
      cases hm'
      exact ih _ hh
  · intro _ _ _ _ _ _ _ _ _ hm _ _ ihl ihr _ hh
    cases hh with
    | weak hm' hl hr =>
      rw [hm] at hm'
      cases hm'
      rw [ihl _ hl, ihr _ hr]
  · intro _ _ _ _ _ _ _ _ _ hm _ _ ihl ihr _ hh
    cases hh with
    | strong hm' hl hr =>
      rw [hm] at hm'
      cases hm'
      rw [ihl _ hl, ihr _ hr]
  · intro _ _ _ _ _ _ ih _ hh
    cases hh with | bound hh => exact ih _ hh
  · intro _ _ _ _ _ _ ih _ hh
    cases hh with | par hh => exact ih _ hh
  · intro _ _ _ _ hh
    cases hh
    rfl
  · intro _ _ _ _ _ _ _ _ _ ihl ihr _ hh
    cases hh with | cons hl hr => rw [ihl _ hl, ihr _ hr]

private theorem collect_seq {file : Program} {fuel : Nat} {results : ReadCells} {env body : Env} {p : Path}
    {ann : List Annot} {pat : Pattern Sym} {x y : E Codec.wireModel a} {xs ys : List ActionId} (mode : SeqMode)
    (hm : sequenceEnv results p env pat = some body) (hl : Collects file fuel results env (child p 0) x xs)
    (hr : Collects file fuel results body (child p 1) y ys) :
    Collects file fuel results env p (.mk ann (CoreDirectData.seqNode mode pat x y)) (xs ++ ys) := by
  cases mode
  · exact .weak hm hl hr
  · exact .strong hm hl hr

private def selected (v : σ) (acts : List (Preexec.Action σ)) : List ActionId :=
  (acts.filter (fun a => a.guard v)).map Preexec.Action.id

private theorem selected_append (v : σ) (l r : List (Preexec.Action σ)) :
    selected v (l ++ r) = selected v l ++ selected v r := by simp [selected]

private theorem selected_guard (v : σ) (g : Guard σ) (acts : List (Preexec.Action σ)) :
    selected v (acts.map (guardAction g)) = if g v then selected v acts else [] := by
  induction acts with
  | nil => simp [selected]
  | cons a as ih =>
    cases hg : g v <;> cases ha : a.guard v <;>
      simp_all [selected, guardAction]

private theorem selected_branch (v : σ) (g : Guard σ) (l r : Result σ) :
    selected v (Result.branch g l r).plan.actions =
      if g v then selected v l.plan.actions else selected v r.plan.actions := by
  change selected v (l.plan.actions.map (guardAction g) ++
    r.plan.actions.map (guardAction (fun v => !(g v)))) = _
  rw [selected_append, selected_guard, selected_guard]
  cases g v <;> simp

private theorem selected_action {p : Path} {act : PolarizedAction Codec.wireModel a BaseType Sym}
    {entry : CoreActionMetadata.Entry} (h : CoreActionMetadata.classify (pathId p) act = some entry) (v : σ) :
    selected v (Result.action (σ := σ) p entry).plan.actions = [pathId p] := by
  have hc := (CoreActionMetadata.classify_iff _ _ _).mp h
  cases hc <;> rfl

private def Agrees (ρ : CoreGuard.Bindings Sym σ) (env : Env) (v : σ) : Prop :=
  ∀ s g, ρ s = some g → env.lookup s = some (boolean (g v))

private theorem ready_mono {results : ReadCells} {l r : List (SeqSite Codec.wireModel a)} {xs ys : List ActionId}
    (h : Ready results r ys) (hs : ∀ s ∈ l, s ∈ r) (hi : ∀ i ∈ xs, i ∈ ys) : Ready results l xs :=
  fun q pann s x y hm ha => h q pann s x y (hs _ hm) (hi _ ha)

private def Readout (ρ : CoreGuard.Bindings Sym σ) (p : Path) (e : E Codec.wireModel a) (r : Result σ) : Prop :=
  ∃ n, ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat) (results : ReadCells), n ≤ fuel → Agrees ρ env v →
    Ready results (sequenceSites p e) (selected v r.plan.actions) →
    Collects file fuel results env p e (selected v r.plan.actions)

private def ArmsReadout (ρ : CoreGuard.Bindings Sym σ) (p : Path) (i : Nat)
    (xs : List (E Codec.wireModel a)) (rs : List (Result σ)) : Prop :=
  ∃ n, ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat) (results : ReadCells), n ≤ fuel → Agrees ρ env v →
    Ready results (armSequenceSites p i xs) (selected v (rs.flatMap (fun r => r.plan.actions))) →
    CollectsArms file fuel results env p i xs (selected v (rs.flatMap (fun r => r.plan.actions)))

private theorem readout_discard {ρ : CoreGuard.Bindings Sym σ} {p : Path} {ann pann : List Annot} {ty : BaseType}
    {x y : E Codec.wireModel a} {l r : Result σ} (mode : SeqMode)
    (hl : Readout ρ (child p 0) x l) (hr : Readout ρ (child p 1) y r) :
    Readout ρ p (.mk ann (CoreDirectData.seqNode mode (.mk pann (.base (none, ty))) x y)) (l.seq mode r) := by
  obtain ⟨nl, hl⟩ := hl
  obtain ⟨nr, hr⟩ := hr
  refine ⟨max nl nr, fun file env v fuel results hn he hs => ?_⟩
  change Ready _ _ (selected v (l.plan.actions ++ r.plan.actions)) at hs
  change Collects file fuel results env p _ (selected v (l.plan.actions ++ r.plan.actions))
  rw [selected_append] at hs ⊢
  cases mode <;> rw [CoreDirectData.seqNode, sequenceSites] at hs <;>
    exact collect_seq _ rfl
      (hl file env v fuel results (by omega) he (ready_mono hs
        (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)) (fun _ h => List.mem_append_left _ h)))
      (hr file env v fuel results (by omega) he (ready_mono hs
        (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) (fun _ h => List.mem_append_right _ h)))

private theorem store_readout {ρ : CoreGuard.Bindings Sym σ} {p : Path} {e : E Codec.wireModel a} {r : Result σ}
    {shape : IntegerBaseType × Sym × Sym} (hs : CoreDirectData.storeShape e = some shape)
    (h : Lowers ρ p e r) (v : σ) : selected v r.plan.actions = [pathId p] ∧
    ∀ (file : Program) (env : Env) (fuel : Nat) (results : ReadCells),
      Collects file fuel results env p e (selected v r.plan.actions) := by
  unfold CoreDirectData.storeShape at hs
  split at hs
  · cases h with
    | action hc => exact ⟨selected_action hc v, by intros; rw [selected_action hc]; exact .action⟩
  · contradiction

private theorem load_sites {p : Path} {e : E Codec.wireModel a} {shape : IntegerBaseType × Sym}
    (hs : CoreDirectData.loadShape e = some shape) : sequenceSites p e = [] := by
  unfold CoreDirectData.loadShape at hs
  split at hs
  · simp [sequenceSites]
  · contradiction

private theorem readout_direct {ρ : CoreGuard.Bindings Sym σ} {p : Path} {ann pann : List Annot} {s : Sym}
    {x y : E Codec.wireModel a} {l r : Result σ} {keys : CoreDirectData.InputKeys} (mode : SeqMode)
    (hw : CoreDirectData.Link keys s x y) (hl : Readout ρ (child p 0) x l) (hr : Lowers ρ (child p 1) y r) :
    Readout ρ p (.mk ann (CoreDirectData.seqNode mode (.mk pann (.base (some s, .loaded .integer))) x y))
      (l.seq mode r) := by
  unfold CoreDirectData.Link at hw
  split at hw
  next hx hy =>
    obtain ⟨n, hl⟩ := hl
    refine ⟨n, fun file env v fuel results hn he hs => ?_⟩
    obtain ⟨hi, hstore⟩ := store_readout hy hr v
    change Ready _ _ (selected v (l.plan.actions ++ r.plan.actions)) at hs
    change Collects file fuel results env p _ (selected v (l.plan.actions ++ r.plan.actions))
    rw [selected_append] at hs ⊢
    have hsite : (p, .mk pann (.base (some s, .loaded .integer)), x, y) ∈
        sequenceSites p (.mk ann (CoreDirectData.seqNode mode (.mk pann (.base (some s, .loaded .integer))) x y)) := by
      cases mode <;> rw [CoreDirectData.seqNode, sequenceSites] <;> exact List.mem_cons_self
    obtain ⟨z, hz⟩ := hs _ _ _ _ _ hsite (List.mem_append_right _ (by simp [hi]))
    have hm : sequenceEnv results p env (.mk pann (.base (some s, .loaded .integer))) =
        some (extendEnv [(s, DirectScalarCandidate.specifiedInt z)] env) := by
      simp only [sequenceEnv, hz]; rfl
    exact collect_seq mode hm (hl file env v fuel results hn he (by simp [Ready, load_sites hx]))
      (hstore file _ fuel results)
  next => contradiction

private theorem lowers_readout {ρ : CoreGuard.Bindings Sym σ} {p : Path} {e : E Codec.wireModel a} {r : Result σ}
    (h : Lowers ρ p e r) : Readout ρ p e r := by
  refine Lowers.rec (motive_1 := fun ρ p e r _ => Readout ρ p e r)
    (motive_2 := fun ρ p i xs rs _ => ArmsReadout ρ p i xs rs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intros; exact ⟨0, fun _ _ _ _ _ _ _ _ => .pure⟩
  · intro ρ p ann act entry hc
    exact ⟨0, fun _ _ v _ _ _ _ _ => by rw [selected_action hc v]; exact .action⟩
  · intro ρ p ann pann ty x y l r _ _ hl hr
    exact readout_discard .weak hl hr
  · intro ρ p ann pann ty x y l r _ _ hl hr
    exact readout_discard .strong hl hr
  · intro ρ p ann pann s x y l r keys hlink _ hright hl _
    exact readout_direct .weak hlink hl hright
  · intro ρ p ann pann s x y l r keys hlink _ hright hl _
    exact readout_direct .strong hlink hl hright
  · intro ρ p ann c x y l r g hguard _ _ hl hr
    obtain ⟨c', nc, hc, heval⟩ := CoreGuard.produce_sound ρ c g hguard
    obtain ⟨nl, hl⟩ := hl
    obtain ⟨nr, hr⟩ := hr
    refine ⟨max nc (max nl nr), fun file env v fuel results hn he hs => ?_⟩
    have hv : Evaluates file fuel env c (g v) := ⟨c', .of_lowers hc, heval file env v fuel (by omega) he⟩
    rw [selected_branch] at hs ⊢
    rw [sequenceSites] at hs
    exact .branch hv (by
      cases hb : g v with
      | false =>
        exact hr file env v fuel results (by omega) he
          (ready_mono (by simpa [hb] using hs) (fun _ h => List.mem_append_right _ h) (fun _ h => h))
      | true =>
        exact hl file env v fuel results (by omega) he
          (ready_mono (by simpa [hb] using hs) (fun _ h => List.mem_append_left _ h) (fun _ h => h)))
  · intro ρ p ann pann s rhs x r g hguard _ ih
    obtain ⟨rhs', ng, hg, hs⟩ := ScopedBody.let_rhs_sound ρ s pann rhs g hguard
    obtain ⟨nx, ih⟩ := ih
    refine ⟨max ng nx, fun file env v fuel results hn he hready => ?_⟩
    rw [sequenceSites] at hready
    obtain ⟨hv, hp, hchild⟩ := hs file env v fuel (by omega) he
    exact .let_ ⟨rhs', .of_lowers hg, hv⟩ hp (ih file _ v fuel results (by omega) hchild hready)
  · intro ρ p ann x r _ hx
    obtain ⟨n, hx⟩ := hx
    refine ⟨n, fun file env v fuel results hn he hs => .bound ?_⟩
    rw [sequenceSites] at hs
    exact hx file env v fuel results hn he hs
  · intro ρ p ann xs rs _ _ hx
    obtain ⟨n, hx⟩ := hx
    refine ⟨n, fun file env v fuel results hn he hs => .par ?_⟩
    simp only [sequenceSites, Result.par, Plan.par, List.flatMap_map] at hs ⊢
    exact hx file env v fuel results hn he hs
  · intros; exact ⟨0, fun _ _ _ _ _ _ _ _ => .nil⟩
  · intro ρ p i x xs r rs _ _ hx hrs
    obtain ⟨nx, hx⟩ := hx
    obtain ⟨nr, hrs⟩ := hrs
    refine ⟨max nx nr, fun file env v fuel results hn he hs => ?_⟩
    rw [List.flatMap_cons, selected_append] at hs ⊢
    rw [armSequenceSites] at hs
    exact .cons (hx file env v fuel results (by omega) he (ready_mono hs
      (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h)))
      (hrs file env v fuel results (by omega) he (ready_mono hs
        (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_right _ h)))

theorem profile_readout {param : Bmc.ScalarParamInit.Parameter} {input : ScalarParamInit.ScalarInputs param}
    {keys : CoreDirectData.InputKeys} {e : E Codec.wireModel a}
    (p : InitializedCandidate.Profile σ param input keys e) :
    ∃ n, ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat) (results : ReadCells), n ≤ fuel →
      Ready results (sequenceSites [] e) (ordinaryIds p v) → Collects file fuel results env [] e (ordinaryIds p v) := by
  have hd := (generate_direct_closed _ _ _ p.body.checked).1
  obtain ⟨n, hn⟩ := lowers_readout hd
  refine ⟨n, fun file env v fuel results hf hs => ?_⟩
  have hall := source_carrier p.body.generated.val.body.plan (CoreDirectData.candidates p.body.generated.val.data)
  have hactions : p.metadata.preexec.actions = p.body.generated.val.body.plan.actions := by
    rw [p.ordinary_actions]
    change p.body.generated.val.preexec.actions = _
    unfold DirectResult.preexec
    simpa [allActions, hall.1] using hall.2
  rw [ordinaryIds, hactions] at hs ⊢
  exact hn file env v fuel results hf (by simp [Agrees]) hs

theorem ordinary_active_iff {param : ScalarParamInit.Parameter} {input : ScalarParamInit.ScalarInputs param}
    {keys : CoreDirectData.InputKeys} {e : E Codec.wireModel a}
    (p : InitializedCandidate.Profile σ param input keys e) (v : σ) (obs : InitializedCandidate.Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (i : Vertex p.body.metadata.preexec) :
    actionId p.metadata.preexec (p.lift i) ∈ ordinaryIds p v ↔ (p.fixed v obs loc).active (p.lift i) = true := by
  change _ ↔ activeB p.metadata.preexec v (actionId p.metadata.preexec (p.lift i)) = true
  rw [p.lift_active, p.lift_action, activeB_iff, ordinaryIds, p.ordinary_actions]
  have hin : p.body.metadata.preexec.initialActions = [] :=
    (source_carrier p.body.generated.val.body.plan (CoreDirectData.candidates p.body.generated.val.data)).1
  simp only [List.mem_map, List.mem_filter, Active, allActions, hin, List.nil_append]
  constructor
  · rintro ⟨a, ⟨ha, hg⟩, hi⟩
    exact ⟨a, ha, hi, hg⟩
  · rintro ⟨a, ha, hi, hg⟩
    exact ⟨a, ⟨ha, hg⟩, hi⟩

theorem motif_pointer_frame {keys : CoreDirectData.InputKeys} {s ptr : Sym} {x y : E Codec.wireModel a}
    (h : CoreDirectData.Link keys s x y) (hptr : keys ptr.key = true) (p : Path) (pann : List Annot)
    (results : ReadCells) (env body : Env)
    (hb : sequenceEnv results p env (.mk pann (.base (some s, .loaded .integer))) = some body) :
    body.lookup ptr = env.lookup ptr := by
  unfold CoreDirectData.Link at h
  split at h <;> try contradiction
  have hne : ptr.key ≠ s.key := fun he => by rw [he, h.2.2.2.2] at hptr; contradiction
  cases hz : results p with
  | none => simp [sequenceEnv, hz] at hb
  | some z =>
    simp only [sequenceEnv, hz] at hb
    change some (extendEnv [(s, DirectScalarCandidate.specifiedInt z)] env) = some body at hb
    cases hb
    exact InitializedPointerEnv.named_scope_frame env ptr s pann (.loaded .integer) _ _ rfl hne

end Silmaril.Proofs.Cerberus.Bmc.InitializedGuardReadout
