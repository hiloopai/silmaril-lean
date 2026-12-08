module

public import Silmaril.Cli.Jq.Defs
public import Silmaril.Cli.Institution.Thms

/-!
# The `jq` 1.8.1 CLI specification: laws and institution level transfers

PROVED (standard axioms):

* **Lexical & parsing laws**: `isOptish_*`, `parseIndent_*`, `addBinding_first_wins`,
  `parseArgs_help_early`, `parseArgs_version_early`, `parseArgs_buildConfig_early`,
  `parseArgs_runTests_early`, `parseArgs_double_dash_stops_options`.
* **Normalization & precedence laws**:
  - color precedence: `-M` always wins (`resolveColor_monochrome_wins`), `-C` overrides `NO_COLOR`
    (`resolveColor_color_overrides_noColor`), non-empty `NO_COLOR` disables TTY color
    (`resolveColor_noColor_nonempty_disables_tty`), empty `NO_COLOR=""` preserves TTY color
    (`resolveColor_noColor_empty_keeps_tty`);
  - output modes: `-r -a` → `.rawAscii`, `--raw-output0` → `.nul`, `-j` → `.none`;
  - input modes: `-R` ignores `--stream`/`--stream-errors`, `--stream-errors` implies streaming;
  - filter default: `.` on pipes (`resolveFilterSource_pipes_default`), missing on interactive TTY
    (`resolveFilterSource_interactive_missing`) or with `-f` (`resolveFilterSource_fromFile_missing`).
* **Exit status laws**: normal vs. `-e` exit codes (`0`, `1`, `2`, `3`, `4`, `5`), and
  `updateLastResult_noOutput` (multi-input empty output preserves prior `LastResult`).
* **Institution level transfers**: `spec_anti`, `spec_le_lift_cmdOn`, `spec_le_lift_cmd`, and
  `spec_le_lift_stdin`, relating `L3` (`spec`) to `L2` (`cmd`) and `L1` (`stdin`) via
  `Level.lift` and `Level.sat_lift_iff`.

A Silmaril addition.
-/

@[expose] public section

namespace Silmaril.Cli.Jq

open Silmaril.Cli
open Silmaril.Cli.Institution (Level Sen Out1 In2)

/-! ## Lexical and parsing laws -/

theorem isOptish_single_dash : isOptish "-" = false := rfl
theorem isOptish_negative_num : isOptish "-1" = false := rfl
theorem isOptish_double_dash : isOptish "--" = true := rfl
theorem isOptish_short_flag : isOptish "-n" = true := rfl

theorem parseIndent_neg1 : parseIndent "-1" = some .tab := rfl
theorem parseIndent_zero : parseIndent "0" = some (.spaces ⟨0, by decide⟩) := rfl
theorem parseIndent_two : parseIndent "2" = some (.spaces ⟨2, by decide⟩) := rfl
theorem parseIndent_seven : parseIndent "7" = some (.spaces ⟨7, by decide⟩) := rfl
theorem parseIndent_eight : parseIndent "8" = none := rfl
theorem parseIndent_neg2 : parseIndent "-2" = none := rfl

theorem addBinding_first_wins (bs : List VarBinding) (b : VarBinding)
    (h : bs.any (fun existing => existing.name == b.name) = true) :
    addBinding bs b = bs := by
  simp [addBinding, h]

theorem parseArgs_help_early (rest : List String) : parseArgs ("-h" :: rest) = .help := rfl
theorem parseArgs_help_long_early (rest : List String) :
    parseArgs ("--help" :: rest) = .help := by
  unfold parseArgs parseLoop
  have h1 : isOptish "--help" = true := rfl
  have h2 : "--help".toList = ['-', '-', 'h', 'e', 'l', 'p'] := rfl
  simp [h1, h2]
theorem parseArgs_version_early (rest : List String) : parseArgs ("-V" :: rest) = .version := rfl
theorem parseArgs_version_long_early (rest : List String) :
    parseArgs ("--version" :: rest) = .version := by
  unfold parseArgs parseLoop
  have h1 : isOptish "--version" = true := rfl
  have h2 : "--version".toList = ['-', '-', 'v', 'e', 'r', 's', 'i', 'o', 'n'] := rfl
  simp [h1, h2]
theorem parseArgs_buildConfig_early (rest : List String) :
    parseArgs ("--build-configuration" :: rest) = .buildConfiguration := by
  unfold parseArgs parseLoop
  have h1 : isOptish "--build-configuration" = true := rfl
  have h2 : "--build-configuration".toList =
      ['-', '-', 'b', 'u', 'i', 'l', 'd', '-', 'c', 'o', 'n', 'f', 'i', 'g', 'u', 'r', 'a', 't',
        'i', 'o', 'n'] := rfl
  simp [h1, h2]
theorem parseArgs_runTests_early (rest : List String) :
    parseArgs ("--run-tests" :: rest) = .runTests rest := by
  unfold parseArgs parseLoop
  have h1 : isOptish "--run-tests" = true := rfl
  have h2 : "--run-tests".toList = ['-', '-', 'r', 'u', 'n', '-', 't', 'e', 's', 't', 's'] := rfl
  simp [h1, h2]

theorem parseArgs_double_dash_stops_options :
    parseArgs ["--", "-h"] = .parsed { program := some "-h" } := rfl

/-! ## Normalization and precedence laws -/

theorem resolveColor_monochrome_wins (tty : TtyCtx) (env : Option String) (c : Bool) :
    resolveColor tty env c true = false := by
  simp [resolveColor]

theorem resolveColor_color_overrides_noColor (tty : TtyCtx) (env : Option String) :
    resolveColor tty env true false = true := by
  simp [resolveColor]

theorem resolveColor_noColor_nonempty_disables_tty (si : Bool) (s : String) (hs : s ≠ "") :
    resolveColor { stdinIsTty := si, stdoutIsTty := true } (some s) false false = false := by
  simp [resolveColor, hs]

theorem resolveColor_noColor_empty_keeps_tty (si : Bool) :
    resolveColor { stdinIsTty := si, stdoutIsTty := true } (some "") false false = true := rfl

theorem resolveColor_pipes_default (env : Option String) :
    resolveColor TtyCtx.pipes env false false = false := rfl

theorem resolveStringMode_raw_ascii : resolveStringMode true true = .rawAscii := rfl
theorem resolveStringMode_raw_only : resolveStringMode true false = .raw := rfl
theorem resolveStringMode_json (a : Bool) : resolveStringMode false a = .json := rfl

theorem resolveSeparator_nul_wins (nl : Bool) : resolveSeparator nl true = .nul := rfl
theorem resolveSeparator_join : resolveSeparator true false = .none := rfl
theorem resolveSeparator_default : resolveSeparator false false = .newline := rfl

theorem resolveInputMode_raw_lines_ignores_stream (st se seq : Bool) :
    resolveInputMode false true false st se seq = .rawLines := rfl

theorem resolveInputMode_raw_slurp_ignores_stream (st se seq : Bool) :
    resolveInputMode false true true st se seq = .rawSlurp := rfl

theorem resolveInputMode_streamErrors_implies_stream (sl st seq : Bool) :
    (resolveInputMode false false sl st true seq).isStreaming = true := by
  cases sl <;> cases st <;> rfl

theorem resolveInputMode_nullInput (r sl st se seq : Bool) :
    resolveInputMode true r sl st se seq = .nullInput r sl (st || se) se seq := rfl

theorem pullMode_nullInput_rawLines (st se seq : Bool) :
    (InputMode.nullInput true false st se seq).pullMode = .rawLines := rfl

theorem pullMode_nullInput_stream (se seq : Bool) :
    (InputMode.nullInput false false true se seq).pullMode = .jsonStream se seq := rfl

theorem resolveFilterSource_pipes_default :
    resolveFilterSource {} TtyCtx.pipes = some .defaultIdentity := rfl

theorem resolveFilterSource_interactive_missing :
    resolveFilterSource {} TtyCtx.interactive = none := rfl

theorem resolveFilterSource_fromFile_missing (tty : TtyCtx) :
    resolveFilterSource { fromFile := true } tty = none := rfl

/-! ## Exit status laws -/

theorem computeExitCode_normal_ok (last : LastResult) :
    computeExitCode .normal .ok last = 0 := rfl

theorem computeExitCode_normal_nullOrFalse (last : LastResult) :
    computeExitCode .normal .nullOrFalse last = 0 := rfl

theorem computeExitCode_normal_noOutput (last : LastResult) :
    computeExitCode .normal .noOutput last = 0 := rfl

theorem computeExitCode_exitStatus_ok (last : LastResult) :
    computeExitCode .exitStatus .ok last = 0 := rfl

theorem computeExitCode_exitStatus_nullOrFalse (last : LastResult) :
    computeExitCode .exitStatus .nullOrFalse last = 1 := rfl

theorem computeExitCode_exitStatus_noOutput_none :
    computeExitCode .exitStatus .noOutput .none = 4 := rfl

theorem computeExitCode_exitStatus_noOutput_falsy :
    computeExitCode .exitStatus .noOutput .falsy = 1 := rfl

theorem computeExitCode_exitStatus_noOutput_truthy :
    computeExitCode .exitStatus .noOutput .truthy = 0 := rfl

theorem computeExitCode_systemError (m : ExitStatusMode) (last : LastResult) :
    computeExitCode m .systemError last = 2 := by
  cases m <;> rfl

theorem computeExitCode_compileError (m : ExitStatusMode) (last : LastResult) :
    computeExitCode m .compileError last = 3 := by
  cases m <;> rfl

theorem computeExitCode_runtimeError (m : ExitStatusMode) (last : LastResult) :
    computeExitCode m .runtimeError last = 5 := by
  cases m <;> rfl

theorem updateLastResult_noOutput (last : LastResult) :
    updateLastResult last .noOutput = last := rfl

theorem updateLastResult_halt_neg1 (last : LastResult) :
    updateLastResult last (.halt (-1)) = .falsy := rfl

theorem updateLastResult_halt_neg4 (last : LastResult) :
    updateLastResult last (.halt (-4)) = last := rfl

theorem computeExitCode_exitStatus_halt_neg4_none :
    computeExitCode .exitStatus (.halt (-4)) .none = 4 := rfl

theorem computeExitCode_exitStatus_halt_neg4_falsy :
    computeExitCode .exitStatus (.halt (-4)) .falsy = 1 := rfl

theorem computeExitCode_exitStatus_halt_neg4_truthy :
    computeExitCode .exitStatus (.halt (-4)) .truthy = 0 := rfl

theorem computeExitCode_normal_halt_neg1 (last : LastResult) :
    computeExitCode .normal (.halt (-1)) last = 0 := rfl

/-! ## Operational and institution level-transfer laws -/

theorem readFile_empty (conv : PathConv) (i : Input) (hi : i.fs = Fs.empty) (path : String) :
    readFile conv i path = none := by
  unfold readFile; rw [hi]; cases conv path <;> rfl

theorem exec_eq_of_fs_empty (B : Backend) (tty : TtyCtx) (conv : PathConv) (i : Input)
    (hi : i.fs = Fs.empty) :
    exec B tty conv i = exec B tty (fun _ => none) i := by
  have hread : readFile conv i = readFile (fun _ => none) i := by
    funext p; rw [readFile_empty conv i hi p, readFile_empty (fun _ => none) i hi p]
  simp only [exec, execRunPlan, hread]

theorem exec_help_exit (B : Backend) (tty : TtyCtx) (conv : PathConv) (i : Input)
    (h : parseArgs i.args = .help) :
    (exec B tty conv i).exit = 0 := by
  simp [exec, normalize, h]

theorem exec_version_exit (B : Backend) (tty : TtyCtx) (conv : PathConv) (i : Input)
    (h : parseArgs i.args = .version) :
    (exec B tty conv i).exit = 0 := by
  simp [exec, normalize, h]

theorem exec_usageError_exit (B : Backend) (tty : TtyCtx) (conv : PathConv) (i : Input)
    (err : UsageError)
    (h : normalize tty (i.getEnv "NO_COLOR") (parseArgs i.args) = .usageError err) :
    (exec B tty conv i).exit = 2 := by
  simp [exec, h]

theorem spec_anti (B : Backend) (tty : TtyCtx) (conv : PathConv) {D D' : Dom}
    (h : ∀ i, D' i → D i) :
    spec B tty conv D ≤ spec B tty conv D' :=
  fun i _ H hD => H (h i hD)

/-- **`L3` refines `L2`** on every domain containing the default expansions of `D2`. -/
theorem spec_le_lift_cmdOn (B : Backend) (tty : TtyCtx) (conv : PathConv) {D : Dom}
    {D2 : In2 → Prop} (h : ∀ a, D2 a → D (Level.full.inProj (Level.command.embed a))) :
    spec B tty conv D ≤ Level.lift (cmdOn B tty D2) := by
  intro i o H a ha hD
  subst ha
  obtain ⟨h1, h2, h3, -⟩ := H (h a hD)
  rw [exec_eq_of_fs_empty B tty conv _ rfl] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **`L3` refines `L2`.** -/
theorem spec_le_lift_cmd (B : Backend) (tty : TtyCtx) (conv : PathConv) :
    spec B tty conv Dom.all ≤ Level.lift (cmd B tty) := by
  intro i o H a ha
  exact spec_le_lift_cmdOn B tty conv (D2 := fun _ => True) (fun _ _ => trivial) i o H a ha trivial

/-- **`L3` on `Dom.stdin` refines `L1`** (`stdin B tty`). -/
theorem spec_le_lift_stdin (B : Backend) (tty : TtyCtx) (conv : PathConv) :
    spec B tty conv Dom.stdin ≤ Level.lift (stdin B tty) := by
  intro i o H s hs
  subst hs
  obtain ⟨h1, -, h3, -⟩ := H rfl
  rw [exec_eq_of_fs_empty B tty conv _ rfl] at h1 h3
  exact ⟨h1, h3⟩

end Silmaril.Cli.Jq
