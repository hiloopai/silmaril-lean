# Lake owns Lean dependencies and incremental compilation. This file stages tools
# and provides short commands for the release checks.
.DEFAULT_GOAL := tools
LAKE ?= lake
PYTHON ?= python3
CARGO ?= cargo
PROJECT_TARGET = $(or $(CARGO_TARGET_DIR),tools/silmaril-project/target)
WASM_TOOLS := wasm-as wasm-dis wasm-opt wasm-merge wasm-shell wasm-ctor-eval wasm-metadce

.PHONY: compiler-explorer-check compiler-explorer-unit-check compiler-explorer-evidence-check compiler-explorer-serve logic-graph-check lean-ndjson-check tools stage library cache scope check release-check process-check process-gates project-lean project-tool project-registry project-check acceptor-report pages elf-check sqlelf-check demo demo-process demo-sha256 help

tools:
	$(LAKE) build --wfail $(WASM_TOOLS)
	$(MAKE) stage

stage:
	@mkdir -p build/bin
	@for tool in $(WASM_TOOLS); do \
		test -x ".lake/build/bin/$$tool" || { echo "Missing $$tool; run make tools" >&2; exit 1; }; \
	done
	@for tool in $(WASM_TOOLS); do ln -sf "../../.lake/build/bin/$$tool" "build/bin/$$tool"; done
	cp scripts/sil build/bin/sil
	chmod +x build/bin/sil

library:
	$(LAKE) build --wfail Silmaril SilmarilSpecTec SilmarilSpecTecMeta SilmarilWasiWit SilmarilWasmProject SilmarilLogicGraphData

# Everything `make check` builds; a recorded build publishes exactly these. A pull
# request narrows it to what its diff can change (`make scope`).
# The Cerberus tests and executables (docs/projects/cerberus.md).
CERBERUS_TARGETS := CerberusTests cerb-lean ail-lean core-lean core-elab cfront \
	ci_cerberus_genuine_oracle ci_cerberus_elaboration_oracle ci_cerberus_integer_cast \
	ci_cerberus_parameter_call ci_cjson_array_size_context ci_cjson_array_item_context ci_cjson_array_item_machine
# The C compiler's executables (docs/projects/compilers/ccomp.md).
CCOMP_TARGETS := ccomp ccomp-legacy ccomp-verified csem decompile
SQLITE_WRITER_TARGETS := sqlite_image_lean sqlite_write_profile_tests
CHECK_TARGETS ?= sqlite_file_format_compatibility sqlite_lean $(SQLITE_WRITER_TARGETS) sqlite_vacuum_lean Silmaril SilmarilSpecTec SilmarilSpecTecMeta SilmarilWasiWit SilmarilWasmProject SilmarilLogicGraphData ProjectSelfTest wasm-pages elf-pages sqlelf-pages wasm-region-map $(WASM_TOOLS) wasm-shell-lean $(CERBERUS_TARGETS) SysVTvExample CompilesToExamples cexplorer-export $(CCOMP_TARGETS)
MULTIPART_JSONL_TARGETS := MultipartJsonlPages MultipartJsonlConcordance \
	+Silmaril.Formats.Multipart.Jsonl.Concordance.Thms \
	+Silmaril.Formats.Multipart.Jsonl.Concordance.Capture
CHECK_TARGETS += $(MULTIPART_JSONL_TARGETS)
# Redis typed choice-trace proofs and executable fixture.
CHECK_TARGETS += +Silmaril.Servers.Redis.Trace.Typed.Thms
CHECK_TARGETS += +Silmaril.Formats.Car.Thms +Silmaril.Formats.Dasl.Car.Thms
CHECK_TARGETS += +Silmaril.Formats.Email.Eml.Audits
CHECK_TARGETS += sqlite-resolved-regression +Silmaril.Formats.Sqlite.Integrity.Resolved.Thms
CHECK_TARGETS += sqlite-whole-image-regression +Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms
CHECK_TARGETS += +Silmaril.Formats.Sqlite.Integrity.Rootless.Thms
CHECK_TARGETS += sqlite-reports-regression +Silmaril.Formats.Sqlite.Integrity.Report.Thms
CHECK_TARGETS += sqlar-lean +Silmaril.Cli.Spec.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Native.Thms +Silmaril.Apps.Sqlar.Thms
CHECK_TARGETS += sqlite-result-csv-regression +Silmaril.Formats.Sqlite.ResultInterop.Csv.Checks
CHECK_TARGETS += sqlite-result-parquet-regression +Silmaril.Formats.Sqlite.ResultInterop.Parquet.Checks
CHECK_TARGETS += sqlite-result-text-regression +Silmaril.Formats.Sqlite.ResultInterop.Utf8.Checks
CHECK_TARGETS += sqlite-result-text-parquet-regression +Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Checks
CHECK_TARGETS += sqlite-projection-parquet-regression +Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection.Checks
CHECK_TARGETS += +Silmaril.X86.PureLeaf.Thms +Silmaril.X86.PureLeaf.CFG.Thms sqlite-pure-propose
X86_ABI_TARGETS := +Silmaril.X86.ABI +Silmaril.X86.ABI.Examples +Silmaril.X86.ABI.Contract.Examples \
	+Silmaril.X86.ABI.Bridge.Examples \
	+Silmaril.X86.ABI.SysV.Examples.Thms +Silmaril.X86.ABI.SysV.Contract.Examples.Thms
X86_ABI_SCOPE := Silmaril +Silmaril.X86.ABI +Silmaril.X86.ABI.% +Silmaril.Proofs.X86.ABI.%
X86_ABI_TESTS := tests/x86/abi-indexed tests/x86/abi-linux tests/x86/abi-sysv
CHECK_TARGETS += +Silmaril.Proofs.Semantics.ModuleTranslation.Link.Checks \
	+Silmaril.Proofs.Elf.Link.Translation.Checks
CHECK_TARGETS += +Silmaril.Elf.Corpus.SqliteJulianDay.Thms
CHECK_TARGETS += +Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Thms
SQLITE_SOURCE_SPEC_TARGETS := +Silmaril.Compiler.C.PureSpec.Sqlite.Thms \
	+Silmaril.Semantics.FunctionBag.Spec.Thms +Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Thms
CHECK_TARGETS += $(SQLITE_SOURCE_SPEC_TARGETS)
SQLITE_NAMED_BAG_TARGET := +Silmaril.Semantics.FunctionBag.Spec.Typed.Defs
CHECK_TARGETS += $(SQLITE_NAMED_BAG_TARGET)
SQLITE_TIMEOUT_SOURCE_TARGET := +Silmaril.Compiler.C.PureSpec.Sqlite.Timeout.Thms
CHECK_TARGETS += $(SQLITE_TIMEOUT_SOURCE_TARGET)
SQLITE_DIAGNOSTIC_PREDICATE_TARGETS := +Silmaril.Elf.Corpus.SqliteDiagnosticPredicates.Thms \
	+Silmaril.Compiler.C.PureSpec.Sqlite.DiagnosticPredicates.Thms
CHECK_TARGETS += $(SQLITE_DIAGNOSTIC_PREDICATE_TARGETS)
CHECK_TARGETS += +Silmaril.Elf.Corpus.SqliteTranslationRecord.Checks
CHECK_TARGETS += +Silmaril.Elf.LeafBundle.Thms +Silmaril.Elf.LeafBundle.Dasl.Thms
CHECK_TARGETS += +Silmaril.Elf.LeafBundle.Canonical.Checks
# The STORELD1 preflight wrapper and its offline fixture suite (docs/projects/formats/storeld.md).
CHECK_TARGETS += storeld-preflight +Silmaril.Elf.Link.Storeld.Cli.Thms
CHECK_TARGETS += +Silmaril.Elf.Corpus.SqliteAssembly.Checks +Silmaril.Elf.Corpus.SqliteAssembly.MultiLineChecks
SQLITE_LEMON_ACTIONS_TARGET := +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Thms
SQLITE_LEMON_LOGICAL_TARGET := +Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Thms
SQLITE_LEMON_LOOKAHEAD_TARGET := +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Thms
SQLITE_LEMON_FIRST_TARGET := +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.Thms
SQLITE_LEMON_AUTOMATON_TARGET := +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Thms
SQLITE_LEMON_TARGETS := sqlite-lemon-tables +Silmaril.Formats.Lemon.Runtime.Tests \
	+Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Thms \
	+Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Emitted.Thms \
	+Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Pinned.Thms \
	+Silmaril.Formats.Lemon.Runtime.Execution.Thms +Silmaril.Formats.Lemon.Table.Thms \
	+Silmaril.Formats.Lemon.Table.Runtime.Thms +Silmaril.Formats.Lemon.Table.Runtime.Push.Thms \
	+Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Tests \
	+Silmaril.Formats.Lemon.Semantics.Tests
SQLITE_LEMON_TARGETS += $(SQLITE_LEMON_AUTOMATON_TARGET) $(SQLITE_LEMON_FIRST_TARGET) \
	$(SQLITE_LEMON_LOOKAHEAD_TARGET) $(SQLITE_LEMON_ACTIONS_TARGET) $(SQLITE_LEMON_LOGICAL_TARGET) \
	+Silmaril.Formats.Lemon.Table.Construction.Actions.Tests
CHECK_TARGETS += $(SQLITE_LEMON_TARGETS)
CHECK_TARGETS += +Silmaril.Proofs.Semantics.FunctionBag.Example +Silmaril.Machine.FunctionBag.Defs
CHECK_TARGETS += +Silmaril.Semantics.FunctionBag.Graph.Thms \
	+Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Graph.Examples
CHECK_TARGETS += +Silmaril.Wasm.Execution.Core.MemoryProfile.Thms LetIterPackingImportTests LetIterWeakTreeSoundnessTests PEGCoreTests
CHECK_TARGETS += WasmIndirectGraphEntryTests
CHECK_TARGETS += +Silmaril.Wasm.Link.Relational.Checks +Silmaril.Wasm.Link.JcoRef.Fixture.Thms
CHECK_TARGETS += RVSDGProofTests
CHECK_TARGETS += PEGIRBridgeTests PEGForwardCFGTests
CHECK_TARGETS += DuoidalTests
CHECK_TARGETS += BLCTuringExperiment
CHECK_TARGETS += PeggyDialectTests
CHECK_TARGETS += PeggyEggTests PeggySimpleValidationTests
CHECK_TARGETS += PeggyFieldHeapTests PeggyFieldHeapLinearizeTests
CHECK_TARGETS += +Silmaril.Logic.ACL2.Dependencies.Defs
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Step.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.PeripheralClock.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Tests
CHECK_TARGETS += +Silmaril.Languages.DateTime.Tests
CHECK_TARGETS += +Silmaril.Semantics.MaurerMachine.Audits

CHECK_TARGETS += PeggyInstitutionTests PeggySortMapTests
CHECK_TARGETS += PeggyEquationalTests
CHECK_TARGETS += PEGRulesTests
CHECK_TARGETS += PEGCanonicalWhileTests
CHECK_TARGETS += +Silmaril.SSA.Isotope.LetParIter.Refinement.Thms
CHECK_TARGETS += +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Axioms
CHECK_TARGETS += +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.Axioms
CHECK_TARGETS += +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Axioms
CHECK_TARGETS += +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Axioms
CHECK_TARGETS += +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Renaming.Axioms
CHECK_TARGETS += +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.ComparisonAxioms
CHECK_TARGETS += DatetimeFalsehoodClockTests
CHECK_TARGETS += +Silmaril.Formats.Tokenization.Institution.Thms
CHECK_TARGETS += +Silmaril.Formats.Tokenization.Institution.Examples
CHECK_TARGETS += +Silmaril.Formats.Tokenization.Category.Thms
CHECK_TARGETS += +Silmaril.Formats.Tokenization.Examples.SExpr

SQLITE_LEMON_SOURCE_TARGET := +Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Thms
SQLITE_LEMON_TARGETS += $(SQLITE_LEMON_SOURCE_TARGET)
SQLITE_LEMON_CONTROL := +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.Thms
SQLITE_LEMON_TARGETS += $(SQLITE_LEMON_CONTROL)
SQLITE_LEMON_TARGETS += +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.SourceLoop.Thms
SQLITE_LEMON_TARGETS += +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.SourceLoop.Sequence.Thms \
	+Silmaril.Formats.Lemon.Semantics.Execution.SourceLoop.Thms
SQLITE_LEMON_TARGETS += +Silmaril.Formats.Lemon.Semantics.Execution.SourceLoop.Acceptance.Thms
SQLITE_LEMON_TARGETS += +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.SourceLoop.Acceptance.Thms
SQLITE_LEMON_TARGETS += +Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.GrammarSource.Thms

# Files Lake never reads. Source gates and standalone tool checks are separate.
# tests/lem, tests/hol4 and tests/isabelle hold the Lem, HOL4 and Isabelle fixtures and drivers
# that the project guides (docs/projects/logic) run by hand against pinned external provers; no
# check recipe or workflow runs them, and their .lean files are no Lake module.
SCOPE_EXCLUDE := 'docs/**' '**/*.md' 'scripts/**' 'apps/**' 'problems/**' 'specs/wasm/**' \
	'tools/process-release/**' 'tools/verification-projects/**' 'tools/silmaril-project/**' \
	'tools/c-tv/**' 'tools/x86-lift/**' 'tools/litmus-x86/**' 'tools/litmus-run/**' 'examples/litmus-c/**' \
	'tools/sqlite-call-graph/**' 'references.bib' 'tests/lem/**' 'tests/hol4/**' 'tests/isabelle/**' \
	regions.toml $(foreach dir,$(X86_ABI_TESTS),'$(dir)/**')
# check.py loads check_memory for both modes. Only the shell suite starts
# transactions, file and rowid, which also imports matrix. Keep the exact
# inputs in the exclusion audit before routing them to their consumers.
SQLITE_SHELL_MEMORY := tests/formats/sqlite-shell/check_memory.py
SQLITE_SHELL_HELPERS := tests/formats/sqlite-shell/check_file.py tests/formats/sqlite-shell/check_matrix.py \
	tests/formats/sqlite-shell/check_rowid.py tests/formats/sqlite-shell/check_transactions.py
SCOPE_EXCLUDE += $(SQLITE_SHELL_MEMORY) $(SQLITE_SHELL_HELPERS)
LOGIC_GRAPH_PROBE := scripts/logic-graph/test-incremental.sh
# These standalone VEX/p-code adapters and handoff tests consume Lean outputs.
# No Lake target or make check recipe reads them. Keep the helper tests, Lean
# modules and fixtures in their usual scopes. New tool inputs still default to full.
SCOPE_EXCLUDE += $(addprefix tools/ghidra-varint/,\
	auto-pv/irsb.py auto-pv/sleigh.py auto-pv/test_sleigh.py \
	auto-vp/test_calls.py auto-vp/test_lift.py vex-ghidra/replay_bridge.py \
	chain/pvp.py chain/pvp_listing.py chain/pvp_test.py \
	chain/vpv.py chain/vpv_fixtures.py chain/vpv_test.py \
	chain/random_pvp.py chain/random_vpv.py chain/random_selftest.py chain/test_random.py \
	chain/sample.S chain/sweep.py chain/test_chain.py)
# `cov-lake-cache scope --exclude` drops even a file Lake reads, so `make scope` first checks that
# no exclusion covers a Lake configuration file, a module, a `needs` input or a file a module
# names (scripts/check-scope-exclusions.py). Accepted: the wasmComponentsBlobs directory hashes
# its README, which no module reads. policy.toml is not excluded: `sqlelf-check`'s self-test
# reads its standard axioms, so a change to it selects every target.
SCOPE_EXCLUDE_ALLOW := examples/wasm-components/README.md

# Inputs of standalone check recipes that no Lake target reads. A change to them selects
# every target, so the recipe that consumes them runs.
SCOPE_FULL := tests/formats/sqlite-split-leaf corpus/elf/sqlite/x86_64 \
	scripts/multipart-jsonl tools/multipart-jsonl tests/automata/life-universality \
	tests/ssa/RVSDG.lean tests/ssa/RVSDGLambdaSSAAcyclicSequentialTheta.lean \
	tests/ssa/RVSDGLambdaSSASerialCuts.lean tests/ssa/RVSDGLambdaSSALoopDiamond.lean

# A fixture declares its path, triggers (first the concrete Lake owner),
# strict prerequisites, optional Lean flags and an optional follow-up check.
# The same declaration is a shell case arm in scope and a check everywhere else.
fixture-lean = lean $(strip $(filter-out --run,$(2)) -DwarningAsError=true $(filter --run,$(2))) $(1)
check-fixture = $(if $(filter $(2),$(CHECK_TARGETS)),\
	$(if $(3),$(CHECK_GROUP_BUILD) $(3) && )$(fixture-env) $(call fixture-lean,$(1),$(4))$(if $(5), && $(5)))
fixture-owner = $(1)) target=$(firstword $(2)) ;;
FIXTURE_GROUPS := redis time ssa-registry lambda-ssa formats profiles brookes wasm-component wasm-lift \
	entry policy operational python python-runs wasm storeld

# Suites invoked by a script, loop or dedicated recipe. Use the same owners
# for direct edits/deletions and for changes to imports read by a fixture.
define suite-inputs
$(call $(1),benchmarks/json-kernel-bench/JsonFixture.lean,+Silmaril.Formats.JsonDemo.KParser.Defs)
$(call $(1),examples/sqlite-named-bag/SqliteNamedBag.lean,$(SQLITE_NAMED_BAG_TARGET))
$(call $(1),examples/sqlite-source-spec/SqliteSourceSpec/Checks.lean,$(firstword $(SQLITE_SOURCE_SPEC_TARGETS)) $(SQLITE_NAMED_BAG_TARGET))
$(call $(1),examples/sqlite-source-spec/SqliteSourceSpec/Negative.lean,$(firstword $(SQLITE_SOURCE_SPEC_TARGETS)))
$(call $(1),examples/sqlite-source-spec/SqliteSourceSpec/Timeout.lean,$(SQLITE_TIMEOUT_SOURCE_TARGET))
$(call $(1),tools/sqlite-diagnostic-predicates/DiagnosticPredicateResults.lean,$(firstword $(SQLITE_DIAGNOSTIC_PREDICATE_TARGETS)) $(SQLITE_NAMED_BAG_TARGET))
$(call $(1),tools/sqlite-leaf-bundle/SqliteLeafBundleChecks.lean,+Silmaril.Elf.LeafBundle.Thms)
$(call $(1),tools/sqlite-lemon/normalization-order.lean,$(SQLITE_LEMON_LOGICAL_TARGET))
$(call $(1),tools/sqlite-pure-leaf/Checks.lean,+Silmaril.X86.PureLeaf.Thms)
$(call $(1),tools/sqlite-pure-leaf/PosixError.lean,+Silmaril.X86.PureLeaf.CFG.Thms)
$(call $(1),tools/sqlite-pure-leaf/Timeout.lean,+Silmaril.X86.PureLeaf.Thms)
$(call $(1),tests/automata/life-universality/Audit.lean,+Silmaril.Automata.CA.Life.Universality.Thms)
$(call $(1),tests/formats/sqlite-split-leaf/SplitLeaf.lean,+Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks.Thms)
$(call $(1),tests/acl2/CheckPackageRecursion.lean,+Silmaril.ProofFormats.ACL2.Packages.Recursive.Thms)
$(call $(1),tests/acl2/Check*.lean,+Silmaril.ProofFormats.ACL2.Packages.Defs)
$(call $(1),tests/formats/arrow-ipc/Axioms.lean,arrow_ipc_metadata_tests)
$(call $(1),tests/formats/DatetimeInterop.lean,+Silmaril.Formats.DatetimeInterop.Thms)
$(call $(1),tests/formats/sqlite-shell/SqliteWriteProfile.lean,sqlite_write_profile_tests)
$(call $(1),tests/formats/sqlar/*.lean,sqlar-lean)
$(call $(1),tests/formats/sqlite-vacuum/Snapshot.lean,sqlite_vacuum_lean)
$(call $(1),tests/formats/sqlite-virtual-table/*.lean,+Silmaril.Formats.Sqlite.VirtualTable.Backed.Thms)
$(call $(1),tests/logic/abstraction/*.lean,+Silmaril.Logic.Abstraction)
$(call $(1),tests/semantics/tla-acp-source-acceptance/*.lean,+Silmaril.Logic.Temporal.TLA.DataBridge.Thms)
$(call $(1),tests/semantics/tla-collection-binders/*.lean,+Silmaril.Logic.Temporal.TLA.DataElab.Collections.Defs)
$(call $(1),tests/semantics/tla-integer-source/*.lean,+Silmaril.Logic.Temporal.TLA.DataElab.IntegerSource.Defs)
$(call $(1),tests/semantics/tla-named-functions/*.lean,+Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Thms)
$(call $(1),tests/semantics/tla-parser/*.lean,+Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs)
$(call $(1),tests/semantics/tla-quint/*.lean,+Silmaril.Logic.Temporal.TLA.Import.Defs)
$(call $(1),tests/semantics/tla-real-source/*.lean,+Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Thms)
$(call $(1),tests/semantics/tla-sequence-source/*.lean,+Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Thms)
$(call $(1),tests/semantics/tla-temporal-source/*.lean,+Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms)
$(call $(1),tests/wasm/binaryen-intrinsic/*.lean,+Silmaril.Wasm.Binaryen.Intrinsic.Observations.Thms)
$(call $(1),tests/ssa/RVSDG.lean,+Silmaril.SSA.RVSDG.Thms)
$(call $(1),tests/ssa/RVSDGLambdaSSAAcyclicSequentialTheta.lean,+Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.Categorical.Wires.Thms)
$(call $(1),tests/ssa/RVSDGLambdaSSASerialCuts.lean,+Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.Flat.Serial.Recognize.Thms)
$(call $(1),tests/ssa/RVSDGLambdaSSALoopDiamond.lean,+Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.LoopDiamond.Reverse.Thms)
$(call $(1),tests/x86/abi-linux/Contract.lean,+Silmaril.X86.ABI)
$(call $(1),tests/x86/abi-linux/Regression.lean,+Silmaril.X86.ABI)
$(call $(1),tests/x86/abi-indexed/Axioms.lean,+Silmaril.X86.ABI)
$(call $(1),tools/compiler-explorer/field-cast-runtime/Probe.lean,$(FIELD_CAST_TARGET))
endef

# The pinned selector accepts explicit +module roots even for files outside
# library globs. Affected explicit roots survive pruning of intermediate
# library modules. Use slashes for these scope-only roots so they cannot collide
# with an ordinary dotted +module that Lake selected for the strict build.
# The Check*.lean pattern includes the separately owned recursion test.
# SQLAR's Spelling.lean is not read by its reference checks.
fixture-path = $(1)
fixture-inputs = $(foreach g,$(FIXTURE_GROUPS),$(call $(g)-fixtures,fixture-path)) \
	$(call suite-inputs,fixture-path)
suite-owners = $(1)) target='$(2)' ;;

# Both scope and the proof-only shortcut use this lookup. Read complete
# paths, including deletions, without expanding glob characters in the diff.
define fixture_owners
while IFS= read -r input; do \
	case "$$input" in \
		$(strip $(foreach g,$(FIXTURE_GROUPS),$(call $(g)-fixtures,fixture-owner))) \
		$(strip $(call suite-inputs,suite-owners)) \
		$(SQLITE_SHELL_MEMORY)) target='sqlite_lean sqlite_write_profile_tests' ;; \
		$(foreach f,$(SQLITE_SHELL_HELPERS),$(call fixture-owner,$(f),sqlite_lean)) \
		$(LOGIC_GRAPH_PROBE)) target=+Silmaril.LogicGraph.Hets.Defs ;; \
		tools/compiler-explorer/Replay.lean) target=cexplorer-export ;; \
		scripts/elf-reader/gen.sh|scripts/elf-reader/test-pages.sh) target=elf-pages ;; \
		scripts/check-python-finite-numeric-equality.py|scripts/check-python-mixed-finite-addition.py) target=+Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms ;; \
		scripts/check-sqlite-translation-record.py) target=+Silmaril.Elf.Corpus.SqliteTranslationRecord.Checks ;; \
		*) continue ;; \
	esac; \
	printf '%s\n' "$$target"; \
done
endef

.PHONY: fixture-owners
fixture-owners:
	@$(fixture_owners)

# Keep all Lake targets and add each required owner once.
define scope_fixtures
if [ "$$targets" != "$(strip $(CHECK_TARGETS))" ]; then \
	changed=$$(git diff --no-renames --name-only "$(BASE)" -- 'benchmarks/*.lean' 'tests/*.lean' 'examples/*.lean' 'tools/*.lean' scripts $(SQLITE_SHELL_HELPERS) $(SQLITE_SHELL_MEMORY)) || exit; \
	if [ -n "$$changed$$affected" ]; then \
		owners=$$(printf '%s\n' "$$changed" $$affected | $(fixture_owners)) || exit; \
		for target in $$owners; do \
			case " $$targets " in *" $$target "*) ;; *) targets="$${targets:+$$targets }$$target" ;; esac; \
		done; \
	fi; \
fi
endef

check-scope-paths = case "$$targets" in */*) echo "unexpected path in scope" >&2; exit 1 ;; esac

# A probe can make a previously unknown asset look like a known include.
# On a probe hit with non-excluded data, ask the original graph for the
# strict roots (possibly full). Retain all probe hits for mixed diffs.
# The pinned tool ignores unowned Lean source files. Discovering one
# on a Lean-only diff can add consumers without hiding a full fallback.
# Names suffice. A quiet diff can fetch old blobs in a partial checkout.
define preserve_asset_scope
if [ -n "$$affected" ] && [ "$$targets" != "$(strip $(CHECK_TARGETS))" ]; then \
	set -- . ':(top,glob,exclude)**/*.lean' $(foreach g,$(SCOPE_EXCLUDE),':(top,glob,exclude)'$(g)); \
	other=$$(git diff --name-only --no-renames "$(BASE)" -- "$$@" && \
		git ls-files --others --exclude-standard -- "$$@") || exit; \
	if [ -n "$$other" ]; then \
		targets=$$(lake_scope) || exit; \
		$(check-scope-paths); \
	fi; \
fi
endef

# Print CHECK_TARGETS, narrowed to what the change from BASE can affect when BASE is set.
scope:
	@if [ -n "$(BASE)" ] && git diff --quiet "$(BASE)" -- $(SCOPE_FULL); then \
		targets=$$($(PYTHON) -I scripts/check-scope-exclusions.py \
			$(if $(filter cexplorer-export,$(CHECK_TARGETS)),--explorer-base "$(BASE)") \
			$(addprefix --allow ,$(SCOPE_EXCLUDE_ALLOW)) -- $(SCOPE_EXCLUDE)) || exit; \
		affected=; \
		if [ -z "$$targets" ]; then \
			set --; \
			for path in $(filter-out tests/acl2/CheckPackageRecursion.lean,$(sort $(fixture-inputs))); do \
				[ -f "$$path" ] || continue; \
				case "$$path" in tests/formats/sqlar/Spelling.lean) continue ;; \
					*[!a-zA-Z0-9_./-]*) echo 'invalid fixture path' >&2; exit 1 ;; esac; \
				set -- "$$@" "+$${path%.lean}"; \
			done; \
			lake_scope() { cov-lake-cache scope --base "$(BASE)" $(addprefix --exclude ,$(SCOPE_EXCLUDE)) -- "$$@" $(CHECK_TARGETS); }; \
			targets=$$(lake_scope "$$@") || exit; \
			probes=" $$* "; set -f; set -- $$targets; \
			while [ "$$#" -ne 0 ]; do \
				case "$$probes" in \
					*" $$1 "*) affected="$$affected $${1#+}.lean"; shift ;; \
					*) break ;; \
				esac; \
			done; \
			targets=$$*; \
			$(check-scope-paths); \
			$(preserve_asset_scope); \
		fi; \
		if ! git diff --quiet "$(BASE)" -- $(X86_ABI_TESTS); then \
			case " $$targets " in *" Silmaril "*|*" +Silmaril.X86.ABI "*) ;; \
				*) targets="$${targets:+$$targets }+Silmaril.X86.ABI" ;; esac; \
		fi; \
		$(scope_fixtures); \
		printf '%s\n' "$$targets"; \
	else \
		echo $(CHECK_TARGETS); \
	fi

# With the pool bucket, start from main's published seed (the whole recorded
# build in bulk streams, dependencies included) and build CHECK_TARGETS. Naming
# the targets installs only the mappings they need: 6 s, against 16 s for all.
cache:
	@if [ -n "$(LAKE_CI_BUCKET)" ]; then \
		cov-lake-cache get --seed --repository hiloopai/silmaril-lean -- $(CHECK_TARGETS); \
	else \
		cov-lake-cache dependencies; \
		echo 'No remote artifact bucket configured; public dependencies are ready.'; \
	fi

CHECK_TARGETS += PEGStructuredThetaTests
CHECK_TARGETS += DateTimeFalsehoodsZoneTests
CHECK_TARGETS += arrow_ipc_metadata_tests
CHECK_TARGETS += +Silmaril.Formats.IonTimestamp.Tests
CHECK_TARGETS += DatetimeFalsehoodsTimeScaleTests
CHECK_TARGETS += +Silmaril.Formats.MessagePack.Thms messagepack-timestamp-regression
CHECK_TARGETS += +Silmaril.Wasm.Wax.Tests +Silmaril.Wasm.Wax.Compile.Thms +Silmaril.Wasm.Wax.Fold.Thms +Silmaril.Wasm.Wax.Equiv.Thms wax-lean
CHECK_TARGETS += wax-full-lean
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.PrefixTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.PrefixThmsTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.StackStepTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.FoldTreeTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.ConvertTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.ModuleTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Fragment.Thms +Silmaril.Wasm.Wax.Full.Fragment.Parse.Tests +Silmaril.Wasm.Wax.Full.Fragment.Lower.Thms +Silmaril.Wasm.Wax.Full.Fragment.LowerCheck.Tests +Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Thms
CHECK_TARGETS += +Silmaril.Formats.Parquet.Footer.Thms parquet-footer-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.Page.Thms parquet-page-regression
CHECK_TARGETS += parquet-physical-writer-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.FlatScan.Thms parquet-flat-scan-regression
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Relocate.Thms
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.Thms +Silmaril.Wasm.Wax.Full.Conditions.Traversal.Tests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.TraversalInvariantTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.Tests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.VisitEquationsTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.VisitFirstChildTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.FixedOutcomeAccountingTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.SiblingAccountingTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.ReachableSiblingAccountingTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.ReachableVisitorIntervalTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.PrunedGuaranteesTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.Eval.Tests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.Bridge.Tests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.ExploreGreedyTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.BlockCertificateTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.InstrItemsTests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.DashD.Thms +Silmaril.Wasm.Wax.Full.DashD.Tests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Conditions.Defines.Tests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Fragment.Literal.Thms +Silmaril.Wasm.Wax.Full.Fragment.Literal.Tests
CHECK_TARGETS += +Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Thms +Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Tests
CHECK_TARGETS += +Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required.Thms parquet-timestamp-required-lz4-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Thms parquet-timestamp-lz4-dictionary-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Thms parquet-timestamp-lz4-dictionary-v2-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.Thms parquet-timestamp-required-lz4-dictionary-v1-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.Thms parquet-timestamp-required-lz4-dictionary-v2-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.Thms parquet-timestamp-mixed-codec-v2-lz4-regression
CHECK_TARGETS += +Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.Thms parquet-timestamp-mixed-lz4-plain-regression
CHECK_TARGETS += +Silmaril.SSA.MLIR.Arith.ModuleTranslation.Checks
CHECK_TARGETS += +Silmaril.SSA.LambdaRTL.ModuleTranslation.Checks
CHECK_TARGETS += +Silmaril.Semantics.RelationSandwich.Checks
CHECK_TARGETS += +Silmaril.Computability.CappedSpace.BinaryCountdown.Examples
CHECK_TARGETS += +Silmaril.Computability.CappedSpace.CountdownHandoff.Examples
CHECK_TARGETS += +Silmaril.Computability.CappedSpace.CountdownDriver.Examples
CHECK_TARGETS += +Silmaril.Computability.CappedSpace.NativeController.Examples
CHECK_TARGETS += +Silmaril.Computability.CappedSpace.Examples
CHECK_TARGETS += +Silmaril.Computability.CappedSpace.TapeWindow.Examples
CHECK_TARGETS += +Silmaril.Computability.CappedSpace.VisitedCells.Examples
CHECK_TARGETS += +Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling.SandwichChecks
CHECK_TARGETS += +Silmaril.Semantics.TranslationCeiling.Thms +Silmaril.Logic.Inst.TranslationCeiling.Thms
CHECK_TARGETS += +Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling.Checks
CHECK_TARGETS += +Silmaril.Proofs.Semantics.PureCallEvidence.Examples
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Thms
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Standard.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.RecordTests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.EnvironmentTests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.TlbTests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.Standard.Pure.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.Standard.BitSelection.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.Standard.FixedWidth.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.Standard.FixedLayout.Tests
CHECK_TARGETS += +Silmaril.Logic.ACL2.X86Schema.Tests
PROOF_SOLVER_TARGETS := +Silmaril.Logic.Institution.Specification.Examples \
	+Silmaril.Logic.Institution.Solving.Examples +Silmaril.Logic.Institution.Solving.Nonhalting.Examples \
	+Silmaril.Logic.SAT.Carrier.Examples +Silmaril.Logic.SAT.Institution.Examples \
	+Silmaril.Proofs.Logic.SAT.LRAT.Examples +Silmaril.Logic.ATP.LRAT.Examples \
	+Silmaril.ProofFormats.Alethe.Examples +Silmaril.ProofFormats.Alethe.RigidEquality.Examples \
	+Silmaril.ProofFormats.Alethe.Convention.Examples \
	+Silmaril.Logic.Tableau.Propositional.Tests +Silmaril.Logic.Tableau.Propositional.Search.Tests \
	+Silmaril.Logic.Tableau.FirstOrder.Tests +Silmaril.Logic.Smt.Euf.Tests \
	+Silmaril.Logic.Smt.DPLLT.Calculus.Tests +Silmaril.Logic.Smt.DPLLT.Calculus.Search.Tests \
	+Silmaril.Logic.Smt.DPLLT.Calculus.Uflia.Tests +Silmaril.Logic.Smt.DPLLT.Clausification.Tests \
	+Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Tests +Silmaril.Logic.Smt.DPLLT.Clausification.Uflia.Tests \
	+Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Uflia.Examples \
	+Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Uflia.Audits \
	+Silmaril.Logic.Smt.DPLLT.Clausification.Direct.Tests +Silmaril.Logic.Smt.DPLLT.Mixed.Example.Audits \
	+Silmaril.Logic.Temporal.TLA.Smt.Integer.Thms +Silmaril.ProofFormats.TLA.Integer.Audits \
	+Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Thms +Silmaril.ProofFormats.TLA.Integer.Leaf.Audits \
	+Silmaril.Logic.Temporal.TLA.LeafScope.Thms +Silmaril.ProofFormats.TLA.LeafScope.Audits \
	+Silmaril.Logic.Temporal.TLA.Smt.Integer.Profile.Defs +Silmaril.ProofFormats.TLA.Integer.Profile.Audits \
	+Silmaril.Logic.Temporal.TLA.Smt.Integer.Steps.Thms +Silmaril.ProofFormats.TLA.Integer.Steps.Audits \
	+Silmaril.ProofFormats.TLA.Integer.Suffices.Audits +Silmaril.ProofFormats.TLA.Integer.PlainSuffices.Audits \
	+Silmaril.ProofFormats.TLA.Integer.SequentSuffices.Audits +Silmaril.ProofFormats.TLA.Integer.Case.Audits \
	+Silmaril.ProofFormats.TLA.Integer.Have.Audits +Silmaril.ProofFormats.TLA.Integer.NamedHave.Audits \
	+Silmaril.ProofFormats.TLA.Integer.ExactHave.Audits \
	+Silmaril.Logic.Smt.NelsonOppen +Silmaril.Logic.Smt.NelsonOppen.Examples \
	+Silmaril.Logic.Smt.NelsonOppen.Audits \
	+Silmaril.Logic.LinArith.Integer.Examples +Silmaril.Logic.LinArith.Integer.Audits
CHECK_TARGETS += $(PROOF_SOLVER_TARGETS)
CHECK_TARGETS += +Silmaril.Formats.Tokenization.MonadicThms +Silmaril.Formats.Tokenization.StatefulThms
CHECK_TARGETS += +Silmaril.Formats.Tokenization.MonadicPolyThms +Silmaril.Formats.Tokenization.StatefulRelThms

.PHONY: check-proof-solvers
check-proof-solvers:
	$(MAKE) check CHECK_TARGETS='$(PROOF_SOLVER_TARGETS)'

SQLITE_SEAM_CHECK_TARGETS := \
	+Silmaril.Elf.Corpus.SqliteRead.Checks \
	+Silmaril.Elf.Corpus.SqliteMutex.Checks \
	+Silmaril.Machine.SQLite.CommandProcessor.Checks \
	+Silmaril.Machine.SQLite.CommandProcessor.Execute.Checks \
	+Silmaril.Machine.SQLite.Session.Thms \
	+Silmaril.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Thms \
	+Silmaril.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Examples \
	+Silmaril.Machine.SQLite.Session.WriteAdapter.Checks \
	+Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Checks \
	+Silmaril.Machine.SQLite.Spec.Vfs.Trace.ProgramModels.Thms \
	+Silmaril.Machine.SQLite.Spec.Vfs.Trace.Examples \
	+Silmaril.Machine.SQLite.Spec.Vfs.Trace.Program.Checks \
	+Silmaril.Machine.SQLite.Spec.Vfs.Trace.Integration.Examples \
	+Silmaril.Elf.BindEq.Thms
CHECK_TARGETS += $(SQLITE_SEAM_CHECK_TARGETS)

.PHONY: check-sqlite-seams
check-sqlite-seams:
	$(MAKE) check CHECK_TARGETS='$(SQLITE_SEAM_CHECK_TARGETS)'

CHECK_TARGETS += silmaril-parse elf-staged +Silmaril.Formats.Email.Partition.Thms +Silmaril.Elf.Staged.Partition.Thms

# The release suites run when CHECK_TARGETS holds the executables. A change scoped to a library
# that wasm-opt imports puts only wasm-opt in scope, so the other release binaries are built first.
RELEASE_BINARIES := wasm-opt wasm-as wasm-dis wasm-merge wasm-shell wasm-ctor-eval wasm-metadce wasm-shell-lean

# The prove handoff supplies a second makefile after a strict build of CHECK_TARGETS.
# Only that handoff exports the proof source set to recursive groups, after
# scripts/ci-targets.py checks the complete PR diff and the selected consumers.
ifeq ($(MAKELEVEL),0)
override CHECK_SOURCE_SET := all
else ifneq ($(origin CHECK_SOURCE_SET),environment)
override CHECK_SOURCE_SET := all
endif
check: private override CHECK_BUILD_TARGETS = $(if $(LAKE_CACHE_RECORD),,$(CHECK_TARGETS))
check:
	$(if $(CHECK_GROUPS_SPLIT),,$(MAKE) check-source)
	@$(if $(LAKE_CACHE_RECORD),cov-lake-cache build --repository hiloopai/silmaril-lean \
		--record "$(LAKE_CACHE_RECORD)" -- $(CHECK_TARGETS))
	$(call strict-prebuild,$(CHECK_BUILD_TARGETS) $(CJSON_BUILD))
	$(if $(and $(CHECK_GROUPS_SPLIT),$(MULTIPART_JSONL_CHECK)),$(MAKE) multipart-jsonl-build)
	$(group-setup)$(group-profiler)$(MAKE) -j$(CHECK_JOBS) CHECK_GROUP_BUILD=: $(strip $(CHECK_GROUPS))
	$(if $(LOGIC_GRAPH_CHECK),$(MAKE) logic-graph-check)
	$(if $(CHECK_GROUPS_SPLIT),,$(if $(MULTIPART_JSONL_CHECK),$(MAKE) multipart-jsonl-check))

# Opt-in: differential check of Silmaril.Parse.EcmaScript against pinned acorn and
# Test262 (needs node, git and network on first use). Not part of `check`.
.PHONY: ecmascript-differential
ecmascript-differential:
	LAKE="$(LAKE)" tests/parse/ecmascript-differential/run.sh

# Opt-in: Silmaril.Parse.Html.Browser against the pinned WPT html5lib
# tree-construction fixtures (needs git and network on first use). Not part of `check`.
.PHONY: html-browser-conformance
html-browser-conformance:
	LAKE="$(LAKE)" tests/parse/html-browser-conformance/run.sh

# Keep each validator with its regressions, but let independent read-only
# suites use spare Make job slots. No nested pool or extra job budget.
override source-suites := check-source-frontier check-source-schema check-source-wasm check-source-mode
.PHONY: check-source check-source-layout check-source-aux $(source-suites)
check-source-aux: $(source-suites)

check-source-layout:
	$(call group-mark,start,check-source)
	scripts/check-layout.sh

check-source-frontier:
	$(PYTHON) -B tests/acl2/check_dependencies.py
	$(PYTHON) -B tools/acl2-x86isa/check_frontier_dependencies.py
	$(PYTHON) -B tests/acl2/check_frontier_dependencies.py

check-source-schema:
	$(PYTHON) -I tools/acl2-x86isa/check_closure_dependencies.py
	$(PYTHON) -I tests/acl2/check_closure_dependencies.py
	$(PYTHON) -I tests/acl2/check_logical_schema.py
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_segment_interval.py && \
		$(PYTHON) -I tests/acl2/check_segment_interval.py)
	$(PYTHON) -B tools/acl2-x86isa/check_step.py
	$(PYTHON) -B tests/acl2/check_x86_step.py

check-source-wasm:
	$(PYTHON) -I scripts/check-wasm-spec.py
	$(PYTHON) -I scripts/check-wasm-checkers.py
	node examples/wasm-checkers/test-lrat.mjs
	$(PYTHON) -I scripts/check-wasm-sim.py
	$(PYTHON) -B tools/acl2-x86isa/check_x86_run.py --compare
	$(PYTHON) -B tests/acl2/check_x86_run.py
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_cached_address_result.py && \
		$(PYTHON) -I tests/acl2/check_cached_address_result.py)
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.CacheLookup.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_cache_lookup.py && \
		$(PYTHON) -I tests/acl2/check_cache_lookup.py)
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_cache_key_binder.py && \
		$(PYTHON) -I tests/acl2/check_cache_key_binder.py)
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_translation_key_inputs.py && \
		$(PYTHON) -I tests/acl2/check_translation_key_inputs.py)
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_pml4_entry_address.py && \
		$(PYTHON) -I tests/acl2/check_pml4_entry_address.py)
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_pml4_walk.py && \
		$(PYTHON) -I tests/acl2/check_pml4_walk.py && \
		$(PYTHON) -I tools/acl2-x86isa/check_pml4_marking.py && \
		$(PYTHON) -I tests/acl2/check_pml4_marking.py)
	$(PYTHON) -B tools/acl2-x86isa/check_status_accessors.py --compare
	$(PYTHON) -B tests/acl2/check_status_accessors.py

check-source-mode:
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_address_mode_dispatch.py && \
		$(PYTHON) -I tests/acl2/check_address_mode_dispatch.py)
	$(PYTHON) -B tools/acl2-x86isa/check_object_order.py --compare
	$(PYTHON) -B tests/acl2/check_object_order.py
	$(PYTHON) -B tools/acl2-x86isa/check_environment.py --compare
	$(PYTHON) -B tests/acl2/check_environment.py
	$(PYTHON) -B tools/acl2-x86isa/check_tlb.py --compare
	$(PYTHON) -B tests/acl2/check_tlb.py
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.Status.TlbKey.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_tlb_key.py && \
		$(PYTHON) -I tests/acl2/check_tlb_key.py)
	$(if $(filter +Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Tests,$(CHECK_TARGETS)), \
		$(PYTHON) -I tools/acl2-x86isa/check_long_mode_candidate.py && \
		$(PYTHON) -I tests/acl2/check_long_mode_candidate.py)
	$(PYTHON) -B tools/acl2-x86isa/check_pure_helpers.py --compare
	$(PYTHON) -B tests/acl2/check_pure_helpers.py
	$(PYTHON) -I tests/logic/acl2/check_bit_selection.py
	$(PYTHON) -I tests/logic/acl2/test_bit_selection.py
	$(PYTHON) -I tests/logic/acl2/check_prefixes.py
	$(PYTHON) -I tests/logic/acl2/test_prefixes.py
	$(PYTHON) -I tests/logic/acl2/check_toy_defstobj.py
	$(PYTHON) -I tests/logic/acl2/test_toy_defstobj.py

# The checks that read the completed build run as groups, CHECK_JOBS at a time. Each group keeps
# its lines in order and owns its outputs. logic-graph-check edits a records file and rebuilds
# its loader, so it runs alone afterwards. Two slots is the overlap `make check` had before.
CHECK_JOBS ?= 2
CHECK_GROUP_BUILD = $(LAKE) build --wfail

# Full checks resolve the root Lake environment once after prebuild. Scoped
# checks can still share setup within each series. Always run a fresh Lean
# for each file, leaving host-side follow-ups outside Lake.
override fixture-env = $(LAKE) env
# Independent Python drivers use private scratch directories. Keep them on
# the host side of the Lake boundary; each resolves its own Lean children.
override python-checks = LAKE="$(LAKE)" $(PYTHON) -I $(firstword $(1)) \
	$(foreach driver,$(wordlist 2,$(words $(1)),$(1)),&& LAKE="$(LAKE)" $(PYTHON) -I $(driver))
# Each SQLite driver owns its scratch directory. Keep the two shell modes
# together, and leave the leaf Lake adapter local to the last two drivers.
override sqlite-shell = $(if $(filter sqlite_lean,$(CHECK_TARGETS)),\
	$(CHECK_GROUP_BUILD) +Silmaril.Cli.Spec.LeanSqliteShell.Thms && $(PYTHON) -I tests/formats/sqlite-shell/check.py)
override sqlite-writer = $(if $(filter $(SQLITE_WRITER_TARGETS),$(CHECK_TARGETS)),\
	$(CHECK_GROUP_BUILD) sqlite_lean $(SQLITE_WRITER_TARGETS) && $(PYTHON) -I tests/formats/sqlite-shell/check.py --writer)
override sqlite-vacuum = $(if $(filter sqlite_vacuum_lean,$(CHECK_TARGETS)),\
	$(CHECK_GROUP_BUILD) sqlite_vacuum_lean +Silmaril.Formats.Sqlite.Vacuum.Thms && tests/formats/sqlite-vacuum/run.sh)
override sqlite-virtual = $(if $(filter Silmaril +Silmaril.Formats.Sqlite.VirtualTable.% +Silmaril.Proofs.Formats.Sqlite.VirtualTable.%,$(CHECK_TARGETS)),\
	$(leaf-lake) tests/formats/sqlite-virtual-table/run.sh)
override sqlite-split = $(if $(filter Silmaril +Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks.% +Silmaril.Proofs.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks.%,$(CHECK_TARGETS)),\
	$(leaf-lake) tests/formats/sqlite-split-leaf/run.sh)
override batch-sqlite-formats :=
override sqlite-task = '$(subst ','"'"',$(1))'
override leaf-lake = LAKE="$(LAKE)"
ifeq ($(CHECK_GROUP_BUILD),:)
ifneq ($(SILMARIL_FIXTURE_ENV),)
override fixture-env = python3 -IS tools/fixture-env.py
override python-checks = LAKE="$(LAKE)" python3 -IS tools/fixture-batch.py $(PYTHON) -I -- $(strip $(1))
# Only batch the complete set after prebuild; the runner stays serial below eight slots.
override batch-sqlite-formats = $(and $(sqlite-shell),$(sqlite-writer),$(sqlite-vacuum),$(sqlite-virtual),$(sqlite-split))
# The ledger pins SQLite drivers byte for byte. Use their LAKE hook
# only when no caller-supplied search path needs Lake's composition.
ifeq ($(origin LEAN_PATH),undefined)
override leaf-lake = SILMARIL_LEAF_LAKE="$(LAKE)" LAKE="$(CURDIR)/tools/sqlite-leaf-lake.py"
endif
endif
fixture-kind = $(if $(filter $(2),$(CHECK_TARGETS)),$(if $(5),hook,lean))
fixture-command = $(if $(filter $(2),$(CHECK_TARGETS)),$(call fixture-lean,$(1),$(4));)
batchable = $(if $(filter hook,$(1)),,$(word 2,$(1)))
# These series only read the prebuild and checkout. Keep each fixture's
# own flags together as one command; the runner bounds waves and reports in
# declaration order. Other series and scoped Lake setups stay serial.
fixture-task = $(if $(filter $(2),$(CHECK_TARGETS)),'exec $(call fixture-lean,$(1),$(4))')
override parallel-series := formats profiles entry operational brookes wasm-component wasm-lift \
	redis time ssa-registry lambda-ssa wasm
check-series = $(if $(call batchable,$(call $(1)-fixtures,fixture-kind)),\
	$(fixture-env)$(if $(and $(SILMARIL_FIXTURE_ENV),$(filter $(parallel-series),$(1))),\
		python3 -IS tools/fixture-batch.py /bin/sh -ec -- $(strip $(call $(1)-fixtures,fixture-task)),\
		/bin/sh -ec '$(strip $(call $(1)-fixtures,fixture-command))'),\
	$(call $(1)-fixtures,check-fixture))
else
unexport SILMARIL_FIXTURE_ENV
# Direct invocations and the dry run that extracts prerequisites need each build.
check-series = $(call $(1)-fixtures,check-fixture)
endif

# Library scopes select +modules. Keep these roots in sync with the strict build
# in tools/compiler-explorer/check.sh, which also prepares a cold scoped replay.
EXPLORER_EVIDENCE_ROOTS := CompilesToExamples.CompactLayout.Checks \
	$(addprefix CompilesToExamples.Explorer.,Blocks Builds C2C.Elaborates C2C.Runs Code Compact.Core Decompiled Rows TypeError) \
	Silmaril.Compiler.Explorer.Det.Thms Silmaril.Compiler.Explorer.Text.Thms \
	Silmaril.Project.Shapes.CompilesTo.Explorer.Thms
FIELD_CAST_TARGET := +Silmaril.Compiler.C.Sem.C2Activation.Defs
EXPLORER_CHECK := $(filter cexplorer-export CompilesToExamples $(addprefix +,$(EXPLORER_EVIDENCE_ROOTS)),$(CHECK_TARGETS))
# The full suite runs Explorer units with its evidence check. Gate each
# auxiliary suite on layout there, not just their aggregate target.
ifeq ($(CHECK_SOURCE_SET),proof)
check-source: check-source-layout
	@echo 'Scoped proof PR: no auxiliary source or process inputs changed.'
else ifneq ($(EXPLORER_CHECK),)
check-source: check-source-aux
	$(call group-mark,end)
$(source-suites): check-source-layout
else
check-source: check-source-layout check-source-aux compiler-explorer-unit-check
endif
# The incremental probe reads pending.toml through Hets.Defs.
LOGIC_GRAPH_CHECK := $(filter SilmarilLogicGraphData +Silmaril.LogicGraph.Hets.Defs,$(CHECK_TARGETS))
MULTIPART_JSONL_CHECK := $(filter MultipartJsonlPages MultipartJsonlConcordance +MultipartJsonlExample.% +Silmaril.Formats.Multipart.%,$(CHECK_TARGETS))
CHECK_INTEGRATION_GROUPS := check-integrations-ssa check-integrations-operational \
	check-integrations-python check-integrations-python-functions check-integrations-tools
# Put long groups first and keep the logic graph edit after all readers.
ifneq ($(filter-out 0 1 2 3,$(CHECK_JOBS)),)
CHECK_GROUPS_SPLIT := 1
CHECK_INTEGRATION_GROUPS += check-integrations-lemon-wasm check-integrations-release-core check-integrations-explorer
CHECK_RUNTIME_GROUPS := check-runtime-core check-runtime-tla check-runtime-cerberus check-runtime-rvsdg
# The JSONL regressions build in scratch workspaces after the local no-cache
# build. Run them alongside the other groups, keeping the logic graph edit last.
CHECK_EXTRA_GROUPS := check-source $(if $(MULTIPART_JSONL_CHECK),multipart-jsonl-replay)
# The full Prove suite has enough independent work for eight slots. Split
# the three longest groups at recipe boundaries, not inside the scripts.
# The conditional target headers below leave each block in its original
# recipe when the extra group is not scheduled.
ifneq ($(filter-out 4 5 6 7,$(CHECK_JOBS)),)
# The groups already run eight or more checks at once. Don't give every
# Lean process a machine-sized worker pool on top of that. Only set the
# default in the prebuilt submake, leaving the strict build and caller's
# explicit thread budget alone.
ifeq ($(CHECK_GROUP_BUILD),:)
export LEAN_NUM_THREADS ?= 2
# Lake checks pinned dependencies with git diff. At eight or more slots,
# avoid a second pool of stat workers per diff. Keep every file check
# and leave caller-supplied Git config vectors untouched.
ifeq ($(filter GIT_CONFIG_COUNT GIT_CONFIG_KEY_% GIT_CONFIG_VALUE_% GIT_CONFIG_PARAMETERS,$(.VARIABLES)),)
export GIT_CONFIG_COUNT := 1
export GIT_CONFIG_KEY_0 := core.preloadIndex
export GIT_CONFIG_VALUE_0 := false
endif
endif
CHECK_RUNTIME_GROUPS += check-runtime-sqlite check-runtime-formats check-runtime-temporal
# Keep the three sqlite-pure-propose users together. The canonical replay
# and remaining fixtures do not read the generated DASL bundle; let another
# slot take them while the long kernel replay is still running.
CHECK_INTEGRATION_GROUPS += check-integrations-leaf check-integrations-leaf-tail
CHECK_GROUPS := check-integrations-leaf check-runtime-sqlite check-runtime-formats \
	check-runtime-temporal check-integrations-tools check-runtime-tla check-runtime-core \
	check-integrations-operational check-runtime-cerberus check-integrations-lemon-wasm \
	check-source check-integrations-release-core check-runtime-rvsdg check-integrations-explorer \
	$(filter multipart-jsonl-replay,$(CHECK_EXTRA_GROUPS)) check-integrations-leaf-tail \
	check-integrations-python-functions check-integrations-python check-integrations-ssa
else
CHECK_GROUPS := check-integrations-tools check-runtime-core check-runtime-tla \
	check-integrations-operational check-integrations-explorer $(filter multipart-jsonl-replay,$(CHECK_EXTRA_GROUPS)) \
	check-integrations-ssa check-integrations-lemon-wasm check-runtime-rvsdg \
	check-integrations-python-functions check-runtime-cerberus check-integrations-release-core \
	check-source check-integrations-python
endif
export CHECK_GROUPS_SPLIT
else ifeq ($(CHECK_JOBS),3)
CHECK_RUNTIME_GROUPS := check-runtime-core check-runtime-rvsdg
CHECK_GROUPS := check-runtime-core check-integrations-tools check-integrations-operational \
	check-runtime-rvsdg check-integrations-ssa check-integrations-python-functions check-integrations-python
else
CHECK_RUNTIME_GROUPS := check-runtime
CHECK_GROUPS := check-runtime check-integrations-tools check-integrations-operational \
	check-integrations-ssa check-integrations-python check-integrations-python-functions
endif
ifneq ($(sort $(CHECK_GROUPS)),$(sort $(CHECK_RUNTIME_GROUPS) $(CHECK_INTEGRATION_GROUPS) $(CHECK_EXTRA_GROUPS)))
$(error CHECK_GROUPS must list all check groups)
endif

# Only the full-suite handoff requests timings. Make also runs recursive
# recipes under -n, -q and -t; neither wrapper belongs in those dry runs.
override group-times :=
override group-setup :=
override group-profiler :=
ifeq ($(strip $(foreach f,n q t,$(findstring $(f),$(firstword -$(MAKEFLAGS))))),)
override group-setup = $(if $(filter Silmaril,$(CHECK_TARGETS)),python3 -IS tools/fixture-env.py --groups "$(LAKE)" )
override group-profiler = $(if $(and $(group-times),$(CHECK_GROUPS_SPLIT)),python3 -IS tools/time-check-group.py )
endif

# Stamp at execution time. Make expands even the last line before work starts.
# In a full check, layout is the first prerequisite of check-source.
override group-mark =
ifeq ($(MAKELEVEL) $(strip $(MAKECMDGOALS)),1 $(strip $(CHECK_GROUPS)))
ifeq ($(origin SILMARIL_GROUP_CLOCK),environment)
override group-mark = @set -C; test -n "$$SILMARIL_GROUP_CLOCK" && true > "$$SILMARIL_GROUP_CLOCK/$(or $(2),$@).$(1)" || :
endif
else
unexport SILMARIL_GROUP_CLOCK
endif

# Share one strict Lake traversal across the requested roots, native companions
# and group prerequisites. Prove and recorded builds already built the roots.
# An empty scope must not turn into a build of Lake's default targets.
# On wide checks, bound the strict traversal by the requested slots: extra
# Lake workers contend on warm builds. Never raise a smaller host default
# or override an explicit budget. Keep the export local to this shell.
override define strict-prebuild
	@case '$(CHECK_JOBS)' in ''|*[!0-9]*|0*) echo 'CHECK_JOBS must be a positive integer' >&2; exit 1;; esac
	@targets=$$(scripts/check-build-targets.sh $(filter-out $(CHECK_EXTRA_GROUPS),$(CHECK_GROUPS))) || exit; \
	set -- $(strip $(1) $$targets); \
	if [ "$$#" -gt 0 ]; then \
		if [ "$(CHECK_JOBS)" -ge 8 ] && [ -z "$${LEAN_NUM_THREADS+x}" ] && \
		   [ "$$(nproc 2>/dev/null || echo 1)" -gt "$(CHECK_JOBS)" ]; then \
			export LEAN_NUM_THREADS=$(CHECK_JOBS); \
		fi; \
		echo $(LAKE) build --wfail "$$@"; $(LAKE) build --wfail "$$@"; \
	fi
endef

check-prebuild:
	$(call strict-prebuild)

# Runtime observations read the completed build.
.PHONY: check-prebuild check-runtime check-runtime-core check-runtime-tla check-runtime-cerberus check-runtime-rvsdg check-integrations-release check-integrations-lemon-wasm check-integrations $(CHECK_INTEGRATION_GROUPS) tla-import-check tla-acp-source-check
.PHONY: datetime-interop-check
datetime-interop-check:
	$(CHECK_GROUP_BUILD) +Silmaril.Formats.DatetimeInterop.Thms +Silmaril.Formats.Cbor.Temporal.Thms +Silmaril.Formats.DateInterop.Thms +Silmaril.Formats.ISO8601.Date.Defs
	$(fixture-env) lean -DautoImplicit=false -DwarningAsError=true --run tests/formats/DatetimeInterop.lean

check-runtime: check-runtime-core
	$(MAKE) check-runtime-rvsdg

# The standalone Linux scripts and C probe are outside Lake's module graph.
.PHONY: x86-abi-check
x86-abi-check:
	$(CHECK_GROUP_BUILD) $(X86_ABI_TARGETS)
	$(fixture-env) lean -DautoImplicit=false -DwarningAsError=true tests/x86/abi-indexed/Axioms.lean
	$(fixture-env) lean -DautoImplicit=false -DwarningAsError=true tests/x86/abi-linux/Contract.lean
	$(fixture-env) lean -DautoImplicit=false -DwarningAsError=true --run tests/x86/abi-linux/Regression.lean
	@set -eu; if [ "$$(uname -sm)" = "Linux x86_64" ]; then \
		d=$$(mktemp -d); trap 'rm -rf "$$d"' EXIT; \
		probe() { $(CC) -std=c11 -O0 -Wall -Wextra -Werror "$$@" tests/x86/abi-sysv/crosscheck.c -o "$$d/probe"; "$$d/probe"; }; \
		probe; echo 'System V native probe passed'; \
		if grep -qw avx512f /proc/cpuinfo; then probe -mavx512f; echo 'System V AVX-512F probe passed'; \
		else echo 'Skipping AVX-512F probe on this CPU'; fi; \
	else echo 'Skipping native System V probe outside Linux x86-64'; fi

define redis-fixtures
$(call $(1),tools/redis-trace/Demo.lean,+Silmaril.Servers.Redis.Trace.Defs Silmaril +Silmaril.Servers.Redis.Trace.% +Silmaril.Proofs.Servers.Redis.Trace,,-DautoImplicit=false --run)
$(call $(1),tools/redis-trace/TypedDemo.lean,+Silmaril.Proofs.Servers.Redis.Trace.Typed Silmaril +Silmaril.Servers.Redis.Trace.Typed.%,,-DautoImplicit=false --run)
endef

define time-fixtures
$(call $(1),tests/numeric/datetime-falsehoods/Policy.lean,+Silmaril.Numeric.TimeZone.Database.Thms Silmaril +Silmaril.Numeric.TimeZone.% +Silmaril.Proofs.Numeric.TimeZone.%,+Silmaril.Numeric.TimeZone.Thms +Silmaril.Numeric.TimeZone.Named.Thms +Silmaril.Numeric.TimeZone.Database.Thms,-DautoImplicit=false)
$(call $(1),tests/numeric/daylight-saving/Regression.lean,+Silmaril.Formats.TZif.Defs Silmaril +Silmaril.Numeric.TimeZone.% +Silmaril.Proofs.Numeric.TimeZone.% +Silmaril.Formats.TZif.LocalTypes.%,+Silmaril.Numeric.TimeZone.Policy.Thms +Silmaril.Formats.TZif.LocalTypes.Defs +Silmaril.Data.IncludeBytes,-DautoImplicit=false)
endef

define ssa-registry-fixtures
$(call $(1),tests/ssa/IRRegistry.lean,+Silmaril.LogicGraph.Nodes.SSA.MLIR.Defs Silmaril +Silmaril.Project.Registry.IR.Defs,+Silmaril.LogicGraph.Nodes.SSA.MLIR.Defs +Silmaril.SSA.MLIR.Institution.Arith.Thms,-DautoImplicit=false)
$(call $(1),tests/ssa/SeaOfNodesPure.lean,+Silmaril.SSA.SeaOfNodes.Pure.Defs Silmaril +Silmaril.SSA.SeaOfNodes.Pure.% +Silmaril.Proofs.SSA.SeaOfNodes.Pure.%,+Silmaril.SSA.SeaOfNodes.Pure.Thms,-DautoImplicit=false)
endef

define lambda-ssa-fixtures
$(call $(1),tests/ssa/LambdaSSAEffectfulReplacement.lean,+Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Thms Silmaril +Silmaril.SSA.Isotope.LambdaSSA.% +Silmaril.Proofs.SSA.Isotope.LambdaSSA.%,+Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Thms +Silmaril.SSA.Isotope.LambdaSSA.Thms,-DautoImplicit=false)
$(call $(1),tests/ssa/LambdaSSANeutralPacking.lean,+Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Roundtrip.Thms Silmaril +Silmaril.SSA.Isotope.LambdaSSA.% +Silmaril.Proofs.SSA.Isotope.LambdaSSA.%,+Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Roundtrip.Thms,-DautoImplicit=false)
$(call $(1),tests/ssa/LambdaSSAPaperImports.lean,+Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Coproducts.Thms Silmaril +Silmaril.SSA.Isotope.LambdaSSA.% +Silmaril.Proofs.SSA.Isotope.LambdaSSA.%,+Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Feedback.Thms +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Coproducts.Thms +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Example.Thms +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Denotation.Functor.ITree.Reflection.Defs,-DautoImplicit=false)
$(call $(1),tests/ssa/LambdaSSAUnaryReturn.lean,+Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.BoundSimulation.InstructionFree.Thms Silmaril +Silmaril.SSA.Isotope.LambdaSSA.% +Silmaril.Proofs.SSA.Isotope.LambdaSSA.%,+Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.UnaryReturn.Thms +Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.BoundSimulation.InstructionFree.Thms,-DautoImplicit=false)
endef

define formats-fixtures
$(call $(1),tests/crypto/Blake3Range.lean,+Silmaril.Containers.Cas.Blake3.Thms Silmaril +Silmaril.Crypto.Blake3.Range.Check.Defs,+Silmaril.Crypto.Blake3.Range.Check.Defs +Silmaril.Containers.Cas.Blake3.Thms,-DautoImplicit=false)
$(call $(1),tests/crypto/Blake3ObservationExtension.lean,+Silmaril.Crypto.Blake3.Range.Extension.Counterexample.Thms Silmaril +Silmaril.Crypto.Blake3.Range.Extension.Thms,+Silmaril.Crypto.Blake3.Range.Extension.Counterexample.Thms,-DautoImplicit=false)
$(call $(1),tests/formats/Blake3Cas.lean,+Silmaril.Containers.Cas.Blake3Wire.Thms Silmaril +Silmaril.Formats.Blake3Cas.Thms +Silmaril.Formats.Iroh.Vectors,+Silmaril.Containers.Cas.Blake3Wire.Thms +Silmaril.Formats.Iroh.Vectors,-DautoImplicit=false)
$(call $(1),tests/formats/tzif/database/Regression.lean,+Silmaril.Formats.TZif.Database.Thms Silmaril,+Silmaril.Data.IncludeBytes,-DautoImplicit=false)
$(call $(1),tests/formats/DrislDebug.lean,+Silmaril.Formats.Cbor.Drisl.Debug.Text.Thms Silmaril,+Silmaril.Formats.Cbor.Drisl.Model.Thms,--run)
$(call $(1),tests/formats/Car.lean,+Silmaril.Formats.Dasl.Car.Thms Silmaril +Silmaril.Formats.Car.Thms +Silmaril.Formats.Cbor.Drisl.Model.Thms,+Silmaril.Formats.Cbor.Drisl.Model.Thms,-DautoImplicit=false)
$(call $(1),examples/containers/Stage2.lean,+Silmaril.Containers.Adapter.Examples.Thms Silmaril,,--run)
$(call $(1),tests/formats/DaslDatabase.lean,+Silmaril.ProofFormats.DaslSyntax.Database.Examples.Thms Silmaril)
$(call $(1),tests/formats/DaslIndexSequence.lean,+Silmaril.Formats.Dasl.IndexSequence.Thms Silmaril,,--run)
$(call $(1),tests/formats/TokenizationMonadic.lean,+Silmaril.Formats.Tokenization.MonadicPolyThms Silmaril +Silmaril.Formats.Tokenization.MonadicThms +Silmaril.Formats.Tokenization.StatefulThms +Silmaril.Formats.Tokenization.StatefulRelThms +Silmaril.Proofs.Formats.Tokenization.%,+Silmaril.Formats.Tokenization.MonadicThms +Silmaril.Formats.Tokenization.StatefulThms +Silmaril.Formats.Tokenization.MonadicPolyThms +Silmaril.Formats.Tokenization.StatefulRelThms,--run)
$(call $(1),tests/wasm/profiles/V1Intrinsic.lean,+Silmaril.Wasm.V1.Intrinsic.Scalar.Thms Silmaril)
$(call $(1),tests/wasm/profiles/LimeFloat.lean,+Silmaril.Wasm.Lime1.Execution.Callout Silmaril +Silmaril.Wasm.Lime1.Execution.Instantiation +Silmaril.Wasm.Lime1.ToCore,+Silmaril.Wasm.Lime1.Execution.Callout +Silmaril.Wasm.Lime1.Execution.Instantiation +Silmaril.Wasm.Lime1.ToCore)
$(call $(1),tests/wasm/inductive-generic/Regression.lean,+Silmaril.Wasm.Validation.Generic.Thms Silmaril,+Silmaril.Wasm.Binaryen.ModuleParts.Thms +Silmaril.Wasm.SSA.Bridge.Thms +Silmaril.Wasm.SSA.OutOfSSA.Thms +Silmaril.Wasm.SSA.Translate.Thms +Silmaril.Wasm.Validation.Intrinsic.ReifyThms +Silmaril.Wasm.Validation.ModuleParts.Thms)
$(call $(1),tests/wasm/inductive-generic/TypeBoundary.lean,+Silmaril.Wasm.Validation.Generic.SSA.Thms Silmaril +Silmaril.Wasm.Validation.Generic.Signature.Lowering,+Silmaril.Wasm.Validation.Generic.SSA.Thms +Silmaril.Wasm.Validation.Intrinsic.ReifyThms +Silmaril.Wasm.Validation.Generic.Signature.Lowering +Silmaril.Wasm.SSA.Translate.Thms +Silmaril.Wasm.SSA.Fragment.Thms +Silmaril.SSA.Isotope.Types.Thms)
$(call $(1),tests/wasm/profiles/Regression.lean,+Silmaril.Wasm.Profiles.Binary Silmaril +Silmaril.Wasm.Profiles.Thms)
$(call $(1),tests/wasm/profiles/ISA.lean,+Silmaril.Wasm.Profiles.ISA.Versions Silmaril +Silmaril.Wasm.Profiles.ISA.Binary,+Silmaril.Wasm.Profiles.ISA.Binary)
$(call $(1),tests/wasm/profiles/Functional.lean,+Silmaril.Wasm.Profiles.Functional.Thms Silmaril,+Silmaril.Wasm.Validation.Check.Validate)
$(call $(1),examples/containers/SyncComponent.lean,+Silmaril.Containers.SyncComponent.Thms Silmaril,,--run)
endef

define profiles-fixtures
$(call $(1),tests/wasm/profiles/Injections.lean,+Silmaril.Wasm.Profiles.Injections.Thms Silmaril,+Silmaril.Wasm.V1.Validation.Examples)
$(call $(1),tests/wasm/profiles/IndexedSyntax.lean,+Silmaril.Wasm.Profiles.Syntax.LimeScalar.Thms Silmaril +Silmaril.Wasm.Profiles.Syntax.Thms,+Silmaril.Wasm.Profiles.Syntax.LimeScalar.Thms +Silmaril.Wasm.Validation.Intrinsic.Reify +Silmaril.Wasm.Verify.Kernel.Defs +Silmaril.Wasm.Lime1.Execution.Callout +Silmaril.Wasm.Lime1.Execution.Instantiation)
$(call $(1),tests/wasm/profiles/Sublanguages.lean,+Silmaril.Wasm.Sublanguages.Link.Thms Silmaril,+Silmaril.Wasm.V1.Validation.Examples +Silmaril.Wasm.Verify.Kernel.Defs)
$(call $(1),tests/wasm/profiles/OpenStrict.lean,+Silmaril.Wasm.Sublanguages.Strict.Link.Thms Silmaril +Silmaril.Wasm.Sublanguages.Strict.Thms,+Silmaril.Wasm.Sublanguages.Strict.Link.Thms +Silmaril.Wasm.Verify.Kernel.Defs)
$(call $(1),tests/formats/GuardedEGraph.lean,+Silmaril.Formats.PER.EGraph.Thms Silmaril,,--run)
$(call $(1),tests/formats/DaslEGraphBridge.lean,+Silmaril.Formats.Dasl.EGraph.Thms Silmaril,,--run)
endef

check-runtime-core:
	$(call group-mark,start)
ifneq ($(CHECK_SOURCE_SET),proof)
	$(MAKE) process-gates
endif
	$(if $(filter $(X86_ABI_SCOPE),$(CHECK_TARGETS)),$(MAKE) x86-abi-check)
	$(call check-series,redis)
ifneq ($(CHECK_SOURCE_SET),proof)
	examples/layout/gen-lean.sh --check
endif
	$(call check-series,time)
	$(if $(filter Silmaril +Silmaril.Logic.ACL2.Dependencies.Defs,$(CHECK_TARGETS)),\
		$(CHECK_GROUP_BUILD) +Silmaril.Logic.ACL2.X86Run.Source && \
		LAKE="$(LAKE)" $(PYTHON) -B tools/acl2-x86isa/check_dependencies.py --lean)
	$(if $(filter Silmaril +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Defs +Silmaril.Logic.ACL2.X86Run.WithStep.Frontier.Tests,$(CHECK_TARGETS)),\
		LAKE="$(LAKE)" $(PYTHON) -B tools/acl2-x86isa/check_frontier_dependencies.py --lean)
	$(if $(filter Silmaril +Silmaril.Logic.ACL2.Packages.% +Silmaril.ProofFormats.ACL2.Packages.%,$(CHECK_TARGETS)),$(MAKE) acl2-package-source-check)
	$(if $(filter Silmaril +Silmaril.ProofFormats.ACL2.Packages.Recursive.% +Silmaril.Proofs.ProofFormats.ACL2.Packages.Recursive,$(CHECK_TARGETS)),$(MAKE) acl2-package-recursive-source-check)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.%,$(CHECK_TARGETS)),$(MAKE) tla-acp-source-check)
	$(if $(filter Silmaril +Silmaril.Logic.Abstraction +Silmaril.Logic.Abstraction.% +Silmaril.Proofs.Logic.Abstraction.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Logic.Abstraction && \
		for suite in Regression Soundness Comparisons; do \
			$(fixture-env) lean -DautoImplicit=false -DwarningAsError=true tests/logic/abstraction/$$suite.lean || exit $$?; \
		done)
	$(if $(filter arrow_ipc_metadata_tests,$(CHECK_TARGETS)),$(MAKE) arrow-ipc-metadata-check)
	$(if $(CHECK_GROUPS_SPLIT),,$(MAKE) check-runtime-tla)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Institution.% +Silmaril.Proofs.SSA.RVSDG.Institution.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGInstitution)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.% +Silmaril.Proofs.SSA.RVSDG.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.Thms +Silmaril.SSA.RVSDG.NestedTheta.Isomorphism.Check.Defs && $(fixture-env) lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDG.lean)
	$(call check-series,ssa-registry)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.Petri.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Petri.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGNestedPetri)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Petri.% +Silmaril.Proofs.SSA.RVSDG.Petri.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGPetri)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Isomorphism.% +Silmaril.Proofs.SSA.RVSDG.Isomorphism.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGIsomorphism)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGLambdaSSA)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Region.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Region.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGSingleExit)
	$(call check-series,lambda-ssa)
ifneq ($(filter check-runtime-sqlite,$(MAKECMDGOALS)),)
	$(call group-mark,end)

.PHONY: check-runtime-sqlite
check-runtime-sqlite:
	$(call group-mark,start)
endif
	$(if $(filter sqlite_file_format_compatibility,$(CHECK_TARGETS)),bash tests/formats/sqlite-tranche/run.sh)
	$(if $(filter sqlite-resolved-regression,$(CHECK_TARGETS)),$(PYTHON) -I tests/formats/sqlite-resolved/check.py)
	$(if $(filter sqlite-whole-image-regression,$(CHECK_TARGETS)),$(PYTHON) -I tests/formats/sqlite-whole-image/check.py)
	$(if $(filter sqlite-reports-regression,$(CHECK_TARGETS)),$(PYTHON) -I tests/formats/sqlite-reports/check.py)
	$(if $(filter sqlar-lean,$(CHECK_TARGETS)),bash tests/formats/sqlar/reference.sh)
	$(if $(filter sqlite-result-csv-regression,$(CHECK_TARGETS)),.lake/build/bin/sqlite-result-csv-regression)
	$(if $(filter sqlite-result-parquet-regression,$(CHECK_TARGETS)),.lake/build/bin/sqlite-result-parquet-regression)
	$(if $(filter sqlite-result-text-regression,$(CHECK_TARGETS)),.lake/build/bin/sqlite-result-text-regression)
	$(if $(filter sqlite-result-text-parquet-regression,$(CHECK_TARGETS)),.lake/build/bin/sqlite-result-text-parquet-regression)
	$(if $(filter sqlite-projection-parquet-regression,$(CHECK_TARGETS)),.lake/build/bin/sqlite-projection-parquet-regression)
	$(if $(filter messagepack-timestamp-regression,$(CHECK_TARGETS)),.lake/build/bin/messagepack-timestamp-regression)
ifneq ($(filter check-runtime-formats,$(MAKECMDGOALS)),)
	$(call group-mark,end)

.PHONY: check-runtime-formats
check-runtime-formats:
	$(call group-mark,start)
endif
	$(if $(filter wax-lean,$(CHECK_TARGETS)),tools/wasm-tools/tests/fetch-pins.sh wasm-tools && $(PYTHON) -I tests/wax-full/harness.py fetch && $(PYTHON) -I tests/wax-full/harness.py candidate --compiler .lake/build/bin/wax-lean --wat --unsupported 'unsupported|^usage: wax-lean' --xfail tests/wax/wax-full.xfail.txt)
	$(if $(filter wax-full-lean,$(CHECK_TARGETS)),tools/wasm-tools/tests/fetch-pins.sh wasm-tools && $(PYTHON) -I tests/wax-full/harness.py fetch && $(PYTHON) -I tests/wax-full/text/stitch.py "$${SIL_TOOLS:-$$HOME/.cache/silmaril-tools}/wax-0.3.0/wax" "$${SIL_TOOLS:-$$HOME/.cache/silmaril-tools}/wasm-tools-1.262.0/wasm-tools" .lake/build/bin/wax-full-lean)
	$(if $(filter Silmaril +Silmaril.Formats.DatetimeInterop.% +Silmaril.Proofs.Formats.DatetimeInterop.% +Silmaril.Formats.Cbor.Temporal.% +Silmaril.Formats.DateInterop.%,$(CHECK_TARGETS)),$(MAKE) datetime-interop-check)
	$(if $(filter parquet-physical-writer-regression,$(CHECK_TARGETS)),(ulimit -s 8192 && .lake/build/bin/parquet-physical-writer-regression))
	$(if $(filter parquet-footer-regression,$(CHECK_TARGETS)),printf '%s\n' '12a618d20a59ee0967fef45e7ec1ff6d451e724838edc1bbeac780ca15e8fcc4  tools/parquet-footer/fixtures/alltypes_plain.parquet' | sha256sum -c - && .lake/build/bin/parquet-footer-regression)
	$(if $(filter parquet-page-regression,$(CHECK_TARGETS)),printf '%s\n' '12a618d20a59ee0967fef45e7ec1ff6d451e724838edc1bbeac780ca15e8fcc4  tools/parquet-footer/fixtures/alltypes_plain.parquet' '44f29191b5fa8cfe0ab848495bd8ef89344ac0d8f87b3dff12e267631e2b5c03  tools/parquet-page/fixtures/datapage_v2.snappy.parquet' | sha256sum -c - && .lake/build/bin/parquet-page-regression)
	$(if $(filter parquet-flat-scan-regression,$(CHECK_TARGETS)),printf '%s\n' '3f7e748761fafc49e50ec4362925c8d6f70f2255bdd352f4a009df1b2f14deeb  tools/parquet-flat-scan/fixtures/flat-plain-v1.parquet' '725a8bd282efdb86d8c01e74a85615c0f05684737757ea003405adc7e120dfc2  tools/parquet-flat-scan/fixtures/flat-plain-v2.parquet' | sha256sum -c - && .lake/build/bin/parquet-flat-scan-regression)
	$(if $(filter parquet-timestamp-required-lz4-regression,$(CHECK_TARGETS)),.lake/build/bin/parquet-timestamp-required-lz4-regression)
	$(if $(filter parquet-timestamp-lz4-dictionary-regression,$(CHECK_TARGETS)),.lake/build/bin/parquet-timestamp-lz4-dictionary-regression)
	$(if $(filter parquet-timestamp-lz4-dictionary-v2-regression,$(CHECK_TARGETS)),.lake/build/bin/parquet-timestamp-lz4-dictionary-v2-regression)
	$(if $(filter parquet-timestamp-required-lz4-dictionary-v1-regression,$(CHECK_TARGETS)),.lake/build/bin/parquet-timestamp-required-lz4-dictionary-v1-regression)
	$(if $(filter parquet-timestamp-required-lz4-dictionary-v2-regression,$(CHECK_TARGETS)),.lake/build/bin/parquet-timestamp-required-lz4-dictionary-v2-regression)
	$(if $(filter parquet-timestamp-mixed-codec-v2-lz4-regression,$(CHECK_TARGETS)),.lake/build/bin/parquet-timestamp-mixed-codec-v2-lz4-regression)
	$(if $(filter parquet-timestamp-mixed-lz4-plain-regression,$(CHECK_TARGETS)),.lake/build/bin/parquet-timestamp-mixed-lz4-plain-regression)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.Isomorphism.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Isomorphism.% +Silmaril.SSA.RVSDG.NestedTheta.Partial.Isomorphism.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Partial.Isomorphism.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGNestedThetaIsomorphism)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.Petri.Isomorphism.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Petri.Isomorphism.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGNestedPetriIsomorphism)
ifneq ($(batch-sqlite-formats),)
	python3 -IS tools/fixture-batch.py /bin/sh -ec -- \
		$(call sqlite-task,$(sqlite-shell) && $(sqlite-writer)) \
		$(call sqlite-task,$(sqlite-vacuum)) $(call sqlite-task,$(sqlite-virtual)) $(call sqlite-task,$(sqlite-split))
else
	$(sqlite-shell)
	$(sqlite-writer)
	$(sqlite-vacuum)
	$(sqlite-virtual)
	$(sqlite-split)
endif
	$(call check-series,formats)
	$(if $(CHECK_GROUPS_SPLIT),,$(MAKE) check-runtime-cerberus)
	$(call check-series,profiles)
	$(call group-mark,end)

# The TLA+ source checks and the Cerberus runs of check-runtime-core, in their own order. With
# CHECK_JOBS of 4 or more they are groups of their own; otherwise check-runtime-core runs them in
# place, as before.
check-runtime-tla:
	$(call group-mark,start)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.Surface.Parser.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-parser/check.py)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.DataElab.Collections.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-collection-binders/check.py)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.DataElab.IntegerSource.% \
		+Silmaril.Logic.Temporal.TLA.DataElab.Tagged.% +Silmaril.Logic.Temporal.TLA.Data.Tagged.Scalars.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-integer-source/check.py)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.DataElab.RealSource.% \
		+Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.% +Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.Reals \
		+Silmaril.Logic.Temporal.TLA.DataElab.Tagged.% +Silmaril.Logic.Temporal.TLA.Data.Tagged.Scalars.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-real-source/check.py)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-named-functions/check.py)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.DataElab.Sequences.% +Silmaril.Logic.Temporal.TLA.Data.Tagged.Sequences.% \
		+Silmaril.Logic.Temporal.TLA.DataElab.Temporal.% \
		+Silmaril.Logic.Temporal.TLA.ProofFrontEnd.TemporalInvariant.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-sequence-source/check.py)
ifneq ($(filter check-runtime-temporal,$(MAKECMDGOALS)),)
	$(call group-mark,end)

.PHONY: check-runtime-temporal
check-runtime-temporal:
	$(call group-mark,start)
endif
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.DataElab.Temporal.% \
		+Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.% \
		+Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-temporal-source/check.py)
	$(if $(filter Silmaril +Silmaril.Logic.Temporal.TLA.Import.% +Silmaril.Logic.Temporal.TLA.Surface.Parser.% +Silmaril.Logic.Temporal.TLA.Elaborator.% +Silmaril.Logic.Temporal.TLA.SortConstraints.% +Silmaril.Proofs.Logic.Temporal.TLA.SortConstraints +Silmaril.Logic.Temporal.TLA.SortInference.% +Silmaril.Proofs.Logic.Temporal.TLA.SortInference +Silmaril.Logic.Temporal.TLA.Kernel.% +Silmaril.Logic.Temporal.TLA.Encoding.% +Silmaril.Proofs.Logic.Temporal.TLA.Encoding +Silmaril.Logic.Temporal.TLA.PassReference.% +Silmaril.Proofs.Logic.Temporal.TLA.PassReference +Silmaril.Proofs.Logic.Temporal.TLA.PassReference.% +Silmaril.Formats.Sqlite.Commit.%,$(CHECK_TARGETS)),$(MAKE) tla-import-check)
	$(call group-mark,end)

# Lake narrows a library to its affected +Module consumers, including importers.
# Filter the recipe's own ordered fixtures; most CerberusTests modules have no main.
# Keep literal file paths in the batches so CI can audit every test input.
cerberus-selected = $(strip $(foreach s,$(1),$(if $(filter CerberusTests +tests.cerberus.$(basename $(notdir $(s))),$(CHECK_TARGETS)),$(s))))
# Only wide prebuilt checks overlap independent readers. Keep the batch
# boundaries, observations and host-side comparisons in recipe order.
cerberus-prebuilt = $(filter :,$(CHECK_GROUP_BUILD))
cerberus-serial = /bin/sh -ec 'for suite do lean -DwarningAsError=true --run "$$suite"; done' sh
cerberus-runner = python3 -IS tools/fixture-batch.py lean -DwarningAsError=true --run --
cerberus-batch = $(if $(1),$(fixture-env) $(if $(and $(cerberus-prebuilt),$(word 2,$(1))),$(cerberus-runner),$(cerberus-serial)) $(1))
cerberus-run = $(call cerberus-batch,$(call cerberus-selected,$(1)))
cerberus-observe = $(if $(call cerberus-selected,$(1)),$(fixture-env) lean -DwarningAsError=true $(1))
cerberus-native = $(if $(filter CerberusTests +tests.cerberus.$(1) $(2),$(CHECK_TARGETS)),$(2))
CJSON_SIZE := $(call cerberus-native,CjsonArraySizeContext,ci_cjson_array_size_context)
CJSON_ITEM := $(call cerberus-native,CjsonArrayItemContext,ci_cjson_array_item_context)
CJSON_MACHINE := $(call cerberus-native,CjsonArrayItemMachine,ci_cjson_array_item_machine)
CJSON_BINARIES := $(strip $(CJSON_SIZE) $(CJSON_ITEM) $(CJSON_MACHINE))
# Scope includes the executables. A manual +Module selection may need to build one.
CJSON_BUILD := $(if $(filter CerberusTests,$(CHECK_TARGETS)),$(CJSON_BINARIES),$(filter-out $(CHECK_TARGETS),$(CJSON_BINARIES)))
CJSON_ITEM_CHECK := $(or $(CJSON_ITEM),$(CJSON_MACHINE),$(call cerberus-selected,CjsonArrayItemObservation))

check-runtime-cerberus:
	$(call group-mark,start)
	$(call cerberus-run, \
		tests/cerberus/NullPointerEquality.lean tests/cerberus/BitwiseRuntime.lean \
		tests/cerberus/MemberRuntime.lean tests/cerberus/ShiftRuntime.lean \
		tests/cerberus/CjsonPredicateContext.lean tests/cerberus/GnuDefaultVisibility.lean \
		tests/cerberus/MimallocOsContext.lean tests/cerberus/MimallocOsFlagsContext.lean \
		tests/cerberus/SqliteBuildQueriesContext.lean tests/cerberus/SqliteGlobalVersionExecution.lean \
		tests/cerberus/SqliteGlobalVersionMachine.lean tests/cerberus/DarkhttpdLogEncodingContext.lean)
	$(if $(CJSON_SIZE),.lake/build/bin/$(CJSON_SIZE))
	$(call cerberus-run,tests/cerberus/CjsonSuffixContext.lean)
	$(if $(call cerberus-selected,CjsonSuffixContext),$(PYTHON) -I tools/corpus/check_cjson_suffix_native.py)
	$(call cerberus-run, \
		tests/cerberus/CjsonDetachContext.lean tests/cerberus/CjsonDetachMachine.lean)
	$(call cerberus-observe,tests/cerberus/CjsonArrayItemObservation.lean)
ifneq ($(and $(cerberus-prebuilt),$(CJSON_ITEM),$(CJSON_MACHINE)),)
	python3 -IS tools/fixture-batch.py -- .lake/build/bin/$(CJSON_ITEM) .lake/build/bin/$(CJSON_MACHINE)
else
	$(if $(CJSON_ITEM),.lake/build/bin/$(CJSON_ITEM))
	$(if $(CJSON_MACHINE),.lake/build/bin/$(CJSON_MACHINE))
endif
	$(if $(CJSON_ITEM_CHECK),$(PYTHON) -I tools/corpus/check_cjson_array_item_native.py)
	$(call cerberus-observe,tests/cerberus/CjsonInsertObservation.lean)
	$(call cerberus-run, \
		tests/cerberus/CjsonInsertContext.lean tests/cerberus/CjsonInsertMachine.lean)
	$(if $(call cerberus-selected,CjsonInsertObservation CjsonInsertContext CjsonInsertMachine),$(PYTHON) -I tools/corpus/check_cjson_insert_native.py)
	$(if $(CJSON_ITEM_CHECK),$(PYTHON) -I tools/corpus/check_cjson_array_item_inputs.py)
	$(call cerberus-run,tests/cerberus/CjsonArrayEquivalence.lean)
	$(if $(call cerberus-selected,CjsonArrayEquivalence),$(PYTHON) -I tools/corpus/check_cjson_array_equivalence_native.py)
	$(call cerberus-run,tests/cerberus/CjsonDetachEquivalence.lean)
	$(if $(call cerberus-selected,CjsonDetachEquivalence),$(PYTHON) -I tools/corpus/check_cjson_detach_equivalence_native.py)
	$(if $(call cerberus-selected,CjsonDetachContext CjsonDetachMachine CjsonDetachEquivalence),$(PYTHON) -I tools/corpus/check_cjson_detach_native.py)
	$(call cerberus-run,tests/cerberus/LoopControl.lean)
	$(call group-mark,end)

# Theta and interprocedural RVSDG regressions read the prebuilt modules.
check-runtime-rvsdg:
	$(call group-mark,start)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.MLIR.Regionless.% +Silmaril.Proofs.SSA.RVSDG.MLIR.Regionless.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGRegionless)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Theta.% +Silmaril.Proofs.SSA.RVSDG.Theta.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGTheta)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Theta.Categorical.% +Silmaril.Proofs.SSA.RVSDG.Theta.Categorical.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGThetaCategorical)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGNestedTheta +tests.ssa.RVSDGNestedThetaOrderedState)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.Institution.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Institution.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGNestedThetaInstitution)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.Institution.Partial.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Institution.Partial.% +Silmaril.SSA.RVSDG.NestedTheta.OrderedState.Partial.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.OrderedState.Partial.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGNestedThetaPartialInstitution)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.Institution.Stateless.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Institution.Stateless.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGNestedThetaStatelessInstitution)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.NestedTheta.ExplicitRuntime.Partial.Endpoints.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.ExplicitRuntime.Partial.Endpoints.% +Silmaril.SSA.RVSDG.NestedTheta.Institution.Wires.% +Silmaril.Proofs.SSA.RVSDG.NestedTheta.Institution.Wires.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGNestedThetaPartialWires)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGInterprocedural)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Isomorphism.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Isomorphism.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGInterproceduralIsomorphism)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Terms.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Terms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGInterproceduralTerms)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGRuntimeIsomorphism)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGRecursiveIsomorphism)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Linking +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Invocation,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGModuleLinking)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Defs +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Recursive,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGPhiCalls)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.Tail.% +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.Tail.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGRecursiveTail)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.Tail.Prefix.% +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.Tail.Prefix.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Runtime.Isomorphism.Tail.Prefix.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Runtime.Recursive.Tail.Prefix.% +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.TailCall.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.TailCall.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGRecursivePrimitivePrefix)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGRecursiveContinuations)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.Descent.% +Silmaril.Proofs.SSA.RVSDG.Interprocedural.Runtime.Recursive.Continuation.Descent.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGRecursiveDescent)
	$(if $(filter Silmaril +Silmaril.Automata.CA.% +Silmaril.Proofs.Automata.CA.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Automata.CA.Life.Universality.Thms && $(fixture-env) lean -DautoImplicit=false -DwarningAsError=true tests/automata/life-universality/Audit.lean)
	$(call group-mark,end)

.PHONY: acl2-package-source-check
acl2-package-source-check:
	$(CHECK_GROUP_BUILD) +Silmaril.ProofFormats.ACL2.Packages.Defs +Silmaril.ProofFormats.ACL2.Defs +Silmaril.Logic.ACL2.Books.Examples
	$(fixture-env) lean -DautoImplicit=false -DwarningAsError=true --run tests/acl2/CheckPackages.lean
	$(fixture-env) lean -DautoImplicit=false -DwarningAsError=true --run tests/acl2/CheckSource.lean

.PHONY: acl2-package-recursive-source-check
acl2-package-recursive-source-check:
	$(CHECK_GROUP_BUILD) +Silmaril.ProofFormats.ACL2.Packages.Recursive.Thms +Silmaril.Logic.ACL2.Standard.Objects.CdrSize
	$(fixture-env) lean -DautoImplicit=false -DwarningAsError=true --run tests/acl2/CheckPackageRecursion.lean

tla-acp-source-check:
	LAKE="$(LAKE)" $(PYTHON) -I tests/semantics/tla-acp-source-acceptance/check.py

# Import checks the oracle first. The remaining suites only read the pinned
# inputs and prebuilt modules; the batch runner stays serial on narrow checks.
override quint-suites := Temporal ServiceCycle ServiceCycleApply ServiceCycleSpecApply \
	CallSpec CallSpecFair CallFair SqliteFileCommit
override quint-lean := lean -DautoImplicit=false -DwarningAsError=true
ifeq ($(CHECK_GROUP_BUILD),:)
override quint-replay := exec python3 -IS tools/fixture-batch.py $(quint-lean) -- \
	$(foreach suite,$(quint-suites),tests/semantics/tla-quint/$(suite).lean)
else
override quint-replay := for suite in $(quint-suites); do $(quint-lean) "tests/semantics/tla-quint/$$suite.lean"; done
endif

tla-import-check:
	$(CHECK_GROUP_BUILD) +Silmaril.Logic.Temporal.TLA.Import.Defs +Silmaril.Logic.Temporal.TLA.Kernel.Thms +Silmaril.Logic.Temporal.TLA.Encoding.Thms +Silmaril.Logic.Temporal.TLA.Elaborator.Thms +Silmaril.Logic.Temporal.TLA.Elaborator.Examples +Silmaril.Logic.Temporal.TLA.SortConstraints.Examples +Silmaril.Logic.Temporal.TLA.SortInference.Examples +Silmaril.ProofFormats.TLA.SurfaceSExp.Defs +Silmaril.Formats.Sqlite.Commit.Thms \
		+Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms +Silmaril.Logic.Temporal.TLA.PassReference.Spec.Quote +Silmaril.Logic.Temporal.TLA.PassReference.Quint.Defs \
		+Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Thms +Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Quote \
		+Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Thms +Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Quote \
		+Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Thms +Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Quote \
		+Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Thms +Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Quote \
		+Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Thms +Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Quote \
		+Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Thms +Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Quote
	cd tests/semantics/tla-quint && sha256sum -c SHA256SUMS && sha256sum -c CallFair.sha256
	$(fixture-env) /bin/sh -ec '\
		$(quint-lean) --run tests/semantics/tla-quint/Import.lean; \
		$(quint-replay)'

.PHONY: arrow-ipc-metadata-check
arrow-ipc-metadata-check:
	$(PYTHON) -I tests/formats/arrow-ipc/fixture.py
	.lake/build/bin/arrow_ipc_metadata_tests
	$(CHECK_GROUP_BUILD) +Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Axioms +Silmaril.Formats.Arrow.Framing.Thms +Silmaril.Formats.Arrow.Layout.Thms +Silmaril.Formats.Arrow.Body.Thms +Silmaril.Formats.Arrow.Writer.Thms +Silmaril.Formats.Arrow.MetadataWriter.Thms +Silmaril.Formats.Arrow.StreamWriter.Thms
	$(fixture-env) lean -DautoImplicit=false -DwarningAsError=true tests/formats/arrow-ipc/Axioms.lean

check-integrations:
	$(MAKE) -j1 $(CHECK_INTEGRATION_GROUPS)
	$(if $(LOGIC_GRAPH_CHECK),$(MAKE) logic-graph-check)

# RVSDG and LambdaSSA, Wasm component and Cerberus oracle regressions.
define brookes-fixtures
$(call $(1),tests/ssa/BrookesLetParIterPureStructuralLaws.lean,+Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.Axioms Silmaril +Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.% +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.%,+Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Pure.Axioms +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Regression,-DautoImplicit=false)
$(call $(1),tests/ssa/LetParIterRefinement.lean,+Silmaril.SSA.Isotope.LetParIter.Refinement.Thms Silmaril +Silmaril.SSA.Isotope.LetParIter.Refinement.% +Silmaril.Proofs.SSA.Isotope.LetParIter.Refinement.%,+Silmaril.SSA.Isotope.LetParIter.Refinement.Thms,-DautoImplicit=false)
$(call $(1),tests/ssa/BrookesLetParIterStructuralLaws.lean,+Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Axioms Silmaril +Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.% +Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.%,+Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Axioms,-DautoImplicit=false)
endef

define wasm-component-fixtures
$(call $(1),tests/wasm/profiles/LimeFunctionPorts.lean,+Silmaril.Wasm.Component.Reference.Validation.FunctionPorts.Thms Silmaril,+Silmaril.Wasm.Component.Reference.Validation.FunctionPorts.Thms)
$(call $(1),tests/wasm/profiles/ComponentSyntax.lean,+Silmaril.Wasm.Profiles.Syntax.Components.Thms Silmaril,+Silmaril.Wasm.Component.Reference.Litmus.Thms +Silmaril.Wasm.Sublanguages.Thms +Silmaril.Wasm.Validation.Check.ValidateFinal)
$(call $(1),tests/wasm/inductive-component/Regression.lean,+Silmaril.Wasm.Component.IntrinsicWiring.Lift.Thms Silmaril +Silmaril.Wasm.Component.IntrinsicWiring.Thms +Silmaril.Wasm.Component.IntrinsicWiring.Lift.Observation.Thms +Silmaril.Wasm.Component.Reference.DirectLift.Init.Thms +Silmaril.Wasm.Institution.DirectLiftTerminal.Thms,+Silmaril.Wasm.Component.IntrinsicWiring.Lift.Thms +Silmaril.Wasm.Validation.Intrinsic.ReifyThms +Silmaril.Wasm.ModuleParts.Thms +Silmaril.Wasm.Component.Reference.Thms +Silmaril.Wasm.Component.Reference.Embedding.Thms +Silmaril.Wasm.Component.Reference.Example.Defs +Silmaril.Wasm.Component.Reference.DirectLift.Init.Thms +Silmaril.Wasm.Execution.Core.Entry.Thms +Silmaril.Wasm.Execution.Core.Exec.InstantiateIff +Silmaril.Wasm.Execution.Core.Exec.ValCheck +Silmaril.Wasm.Game.Machine.Thms +Silmaril.Wasm.Game.Strategy.Thms +Silmaril.Wasm.Institution.DirectLiftTerminal.Thms +Silmaril.Wasm.SingleThreaded.Exec.CheckedRun +Silmaril.Wasm.Verify.Kernel.Thms)
endef

define wasm-lift-fixtures
$(call $(1),tests/wasm/inductive-component/Exposure.lean,+Silmaril.Wasm.Component.IntrinsicWiring.Lift.Observation.Thms Silmaril,+Silmaril.Wasm.Component.Reference.Litmus.Thms +Silmaril.Wasm.Validation.Intrinsic.ReifyThms)
$(call $(1),tests/wasm/inductive-component/DirectLift.lean,+Silmaril.Wasm.Component.Reference.DirectLift.Thms Silmaril)
endef

check-integrations-ssa:
	$(call group-mark,start)
	$(call check-series,brookes)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.ActionScript.% +Silmaril.Proofs.SSA.RVSDG.ActionScript.% +Silmaril.Languages.Rust.ActionScript.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGActionScript)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.OrderedRuntime.% +Silmaril.Proofs.SSA.RVSDG.OrderedRuntime.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGOrderedRuntime)
	$(if $(CERBERUS_REPLAYS),$(MAKE) check-cerberus-oracle)
	$(call check-series,wasm-component)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.OrderedRuntime.Structured.% +Silmaril.Proofs.SSA.RVSDG.OrderedRuntime.Structured.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGStructuredRuntime)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.OrderedRuntime.Structured.Theta.% +Silmaril.Proofs.SSA.RVSDG.OrderedRuntime.Structured.Theta.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGStructuredRuntimeTheta)
	$(call check-series,wasm-lift)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.TwoBlock.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.TwoBlock.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGLambdaSSATwoExit)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.ThreeBlock.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.ThreeBlock.% +Silmaril.SSA.RVSDG.LambdaSSA.LinearChain.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.LinearChain.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGLambdaSSAThreeBlock)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Diamond.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Diamond.% +Silmaril.SSA.RVSDG.LambdaSSA.LinearChain.Categorical.Dispatcher.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGLambdaSSADiamond)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Acyclic.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGLambdaSSAAcyclic)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Acyclic.Theta.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGLambdaSSAAcyclicTheta)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.ExplicitRuntime.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Acyclic.Theta.ExplicitRuntime.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGLambdaSSAAcyclicToken)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.Categorical.Wires.Thms +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.Flat.Numbered.Recognize.Atomic.Thms +Silmaril.SSA.RVSDG.NestedTheta.Isomorphism.Defs +Silmaril.Raw.SSA.Isotope.Semantics.Model && $(fixture-env) lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSAAcyclicSequentialTheta.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.Flat.Serial.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.Flat.Serial.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.Flat.Serial.Recognize.Thms +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.ExplicitRuntime.Reverse.Thms +Silmaril.Raw.SSA.Isotope.Semantics.Model && $(fixture-env) lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSASerialCuts.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Conditional.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Conditional.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGLambdaSSAConditionalTheta)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.LoopDiamond.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Acyclic.Theta.LoopDiamond.% +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.Sequential.Flat.Fork.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.SSA.RVSDG.LambdaSSA.Acyclic.Theta.LoopDiamond.Reverse.Thms +Silmaril.SSA.RVSDG.Isomorphism.Defs +Silmaril.Raw.SSA.Isotope.Semantics.Model && $(fixture-env) lean -DautoImplicit=false -DwarningAsError=true tests/ssa/RVSDGLambdaSSALoopDiamond.lean)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.OrderedTheta.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.OrderedTheta.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGLambdaSSAOrderedTheta)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.TwoBlock.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.TwoBlock.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGLambdaSSATwoBlock)
	$(call group-mark,end)

# Wasm operational, semantics and Python core regressions.
define entry-fixtures
$(call $(1),tests/wasm/module-entry/Regression.lean,+Silmaril.Wasm.Execution.Core.Entry.Program.Thms Silmaril +Silmaril.Wasm.Execution.Core.Entry.Thms,+Silmaril.Wasm.Execution.Core.Exec.InstantiateIff +Silmaril.Wasm.Validation.Intrinsic.Thms +Silmaril.Wasm.Execution.Core.Entry.Program.Thms)
$(call $(1),tests/wasm/operational-program/Version.lean,+Silmaril.Wasm.Execution.Core.Entry.Program.Versions.Thms Silmaril,+Silmaril.Wasm.Execution.Core.Exec.InstantiateIff)
$(call $(1),tests/wasm/intrinsic-machine/Regression.lean,+Silmaril.Wasm.Execution.Core.Intrinsic.Normalize.Thms Silmaril)
$(call $(1),tests/wasm/intrinsic-machine/LiveLift.lean,+Silmaril.Wasm.Execution.Core.Intrinsic.LiveLift.Thms Silmaril)
$(call $(1),tests/wasm/intrinsic-machine/Observation.lean,+Silmaril.Wasm.Execution.Core.Intrinsic.Observation.Thms Silmaril)
endef

define policy-fixtures
$(call $(1),tests/semantics/operational-policy/Regression.lean,+Silmaril.Semantics.Operational.Policy.Thms Silmaril +Silmaril.Wasm.Execution.Core.Intrinsic.OpSem.Thms)
$(call $(1),tests/semantics/operational-program/Regression.lean,+Silmaril.Semantics.Operational.Program.Thms Silmaril)
$(call $(1),tests/languages/python/Regression.lean,+Silmaril.Languages.Python.Core.Thms Silmaril,,-DautoImplicit=false)
$(call $(1),tests/languages/python/integer-local-compiler/Regression.lean,+Silmaril.Languages.Python.Compile.Locals.Thms Silmaril,,-DautoImplicit=false,LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/integer-local-compiler/check_branches.py)
$(call $(1),tests/languages/python/sos/Regression.lean,+Silmaril.Languages.Python.Core.Rules.Thms Silmaril,+Silmaril.Logic.Operational.SOS.Marked.Policy.Thms +Silmaril.Logic.Operational.Thms,-DautoImplicit=false)
$(call $(1),tests/languages/python/closure-compiler/Call.lean,+Silmaril.Languages.Python.Compile.Closure.Call.Thms Silmaril,,-DautoImplicit=false)
$(call $(1),tests/semantics/operational-institutions/Regression.lean,+Silmaril.Logic.Operational.Machines.Thms Silmaril +Silmaril.X86.OperationalInstitution.Thms +Silmaril.Wasm.Institution.Operational.Thms,+Silmaril.Logic.Operational.Machines.Thms +Silmaril.X86.OperationalInstitution.Thms +Silmaril.Wasm.Institution.Operational.Thms)
$(call $(1),tests/wasm/direct-call-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.CallResolution.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.CallResolution.% +Silmaril.Proofs.Wasm.Institution.Operational.CallResolution.%,+Silmaril.Wasm.Institution.Operational.CallResolution.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/indirect-call-resolution/Regression.lean,+Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.% +Silmaril.Proofs.Wasm.Institution.Operational.CallResolution.Indirect.%,+Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/indirect-call-context/Regression.lean,+Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Context.Resume.Thms Silmaril +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Context.% +Silmaril.Proofs.Wasm.Institution.Operational.CallResolution.Indirect.Context.%,+Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Context.Resume.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/indirect-call-source/Regression.lean,+Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Source.Thms Silmaril +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Source.% +Silmaril.Proofs.Wasm.Institution.Operational.CallResolution.Indirect.Source.%,+Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Source.Thms +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.Context.Resume.Thms,-DautoImplicit=false)
endef

define operational-fixtures
$(call $(1),tests/wasm/memory32-grow-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.MemoryGrow.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.MemoryGrow.% +Silmaril.Proofs.Wasm.Institution.Operational.MemoryGrow.%,+Silmaril.Wasm.Institution.Operational.MemoryGrow.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/typed-call-frame-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.CallFrame.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.CallFrame.% +Silmaril.Proofs.Wasm.Institution.Operational.CallFrame.%,+Silmaril.Wasm.Institution.Operational.CallFrame.Native.Thms +Silmaril.Wasm.Institution.Operational.CallResolution.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/call-continuation-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.CallContinuation.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.%,+Silmaril.Wasm.Institution.Operational.CallContinuation.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/straight-line-call-continuation/Regression.lean,+Silmaril.Wasm.Institution.Operational.CallContinuation.StraightLine.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.StraightLine.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.StraightLine.%,+Silmaril.Wasm.Institution.Operational.CallContinuation.StraightLine.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/checked-direct-call-sequence/Regression.lean,+Silmaril.Wasm.Institution.Operational.CallContinuation.StraightLine.Sequence.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Declaration.% +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.% +Silmaril.Wasm.Institution.Operational.CallContinuation.StraightLine.Sequence.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.StraightLine.Sequence.% +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.DirectSequence.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.DirectSequence.%,+Silmaril.Wasm.Institution.Operational.CallContinuation.StraightLine.Sequence.Native.Thms +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/rank-recursive-calls/Regression.lean,+Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.Graph.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.%,+Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.Graph.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/nested-call-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.CallContinuation.Nested.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.Nested.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.Nested.%,+Silmaril.Wasm.Institution.Operational.CallContinuation.Nested.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/typed-outer-call-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.%,+Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/computed-inner-call-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.%,+Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/compositional-call-arguments/Regression.lean,+Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Sequence.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Sequence.% +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Prefix.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Sequence.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Prefix.%,+Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Sequence.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/composed-outer-call-continuation/Regression.lean,+Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Sequence.Composed.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Sequence.Composed.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Sequence.Composed.%,+Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Computed.Sequence.Composed.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/guarded-division-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.Division.Thms Silmaril +Silmaril.Wasm.Institution.Operational.Division.% +Silmaril.Proofs.Wasm.Institution.Operational.Division.%,+Silmaril.Wasm.Institution.Operational.Division.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/memory32-query-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.MemoryQuery.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.MemoryQuery.% +Silmaril.Proofs.Wasm.Institution.Operational.MemoryQuery.%,+Silmaril.Wasm.Institution.Operational.MemoryQuery.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/memory32-write-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.MemoryWrite.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.MemoryWrite.% +Silmaril.Proofs.Wasm.Institution.Operational.MemoryWrite.%,+Silmaril.Wasm.Institution.Operational.MemoryWrite.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/v1-division-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.LegacyDivision.V1.Thms Silmaril +Silmaril.Wasm.Institution.Operational.LegacyDivision.% +Silmaril.Proofs.Wasm.Institution.Operational.LegacyDivision.%,+Silmaril.Wasm.Institution.Operational.LegacyDivision.V1.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/lime1-division-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.LegacyDivision.Transport.Thms Silmaril +Silmaril.Wasm.Institution.Operational.LegacyDivision.% +Silmaril.Proofs.Wasm.Institution.Operational.LegacyDivision.%,+Silmaril.Wasm.Institution.Operational.LegacyDivision.Transport.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/typed-locals-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.Locals.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.Locals.% +Silmaril.Proofs.Wasm.Institution.Operational.Locals.%,+Silmaril.Wasm.Institution.Operational.Locals.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/scalar-block-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.Blocks.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.Blocks.% +Silmaril.Proofs.Wasm.Institution.Operational.Blocks.%,+Silmaril.Wasm.Institution.Operational.Blocks.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/indexed-block-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.Blocks.Indexed.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.Blocks.% +Silmaril.Proofs.Wasm.Institution.Operational.Blocks.%,+Silmaril.Wasm.Institution.Operational.Blocks.Indexed.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/structured-label-context/Regression.lean,+Silmaril.Wasm.Institution.Operational.Blocks.Context.Thms Silmaril +Silmaril.Wasm.Institution.Operational.Blocks.% +Silmaril.Proofs.Wasm.Institution.Operational.Blocks.% +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.% +Silmaril.Proofs.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.%,+Silmaril.Wasm.Institution.Operational.Blocks.Context.Thms +Silmaril.Wasm.Institution.Operational.Blocks.Native.Thms +Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.Graph.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/nested-branch-sos/Regression.lean,+Silmaril.Wasm.Institution.Operational.BranchExit.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.BranchExit.% +Silmaril.Proofs.Wasm.Institution.Operational.BranchExit.%,+Silmaril.Wasm.Institution.Operational.BranchExit.Native.Thms,-DautoImplicit=false)
$(call $(1),tests/wasm/scalar-loop-native/Regression.lean,+Silmaril.Wasm.Institution.Operational.Loops.Native.Thms Silmaril +Silmaril.Wasm.Institution.Operational.Loops.% +Silmaril.Proofs.Wasm.Institution.Operational.Loops.%,+Silmaril.Wasm.Institution.Operational.Loops.Native.Thms +Silmaril.Wasm.V1.Validation.Instructions,-DautoImplicit=false)
$(call $(1),tests/semantics/sos/Regression.lean,+Silmaril.Logic.Operational.SOS.Thms Silmaril +Silmaril.Semantics.SOS.% +Silmaril.Proofs.Semantics.SOS.% +Silmaril.Logic.Operational.SOS.% +Silmaril.Proofs.Logic.Operational.SOS.%,+Silmaril.Logic.Operational.SOS.Thms +Silmaril.Logic.Operational.Thms,-DautoImplicit=false)
$(call $(1),tests/semantics/sos-marked/Regression.lean,+Silmaril.Logic.Operational.SOS.Marked.Policy.Thms Silmaril +Silmaril.Logic.Operational.SOS.Marked.% +Silmaril.Proofs.Logic.Operational.SOS.Marked.%,+Silmaril.Logic.Operational.SOS.Marked.Policy.Thms +Silmaril.Logic.Operational.Thms,-DautoImplicit=false --run)
$(call $(1),tests/semantics/rv64-operational/Regression.lean,+Silmaril.RiscV.OperationalInstitution.LPS.Thms Silmaril +Silmaril.RiscV.OperationalInstitution.LPS.%,+Silmaril.RiscV.OperationalInstitution.LPS.Thms +Silmaril.X86.OperationalInstitution.Thms +Silmaril.Wasm.Institution.Operational.Thms)
$(call $(1),tests/semantics/operational-determinism/Regression.lean,+Silmaril.Semantics.Operational.Determinism.Fuel.Thms Silmaril)
endef

check-integrations-operational:
	$(call group-mark,start)
	$(call check-series,entry)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.Theta.Institution.% +Silmaril.Proofs.SSA.RVSDG.Theta.Institution.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGThetaInstitution)
	$(call check-series,policy)
	$(if $(filter Silmaril +Silmaril.Wasm.Institution.Operational.CallResolution.Indirect.GraphEntry.% +Silmaril.Proofs.Wasm.Institution.Operational.CallResolution.Indirect.GraphEntry.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) WasmIndirectGraphEntryTests)
	$(call check-series,operational)
	$(call group-mark,end)

# The Python source and closure compilers and module entry.
define python-fixtures
$(call $(1),tests/languages/python/source-scope/Regression.lean,+Silmaril.Languages.Python.Source.Scope.Thms Silmaril,,-DautoImplicit=false,LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-scope/check_intake.py)
$(call $(1),tests/languages/python/source-closure/Regression.lean,+Silmaril.Languages.Python.Source.Closure.Thms Silmaril,,-DautoImplicit=false)
$(call $(1),tests/languages/python/source-frame-layout/Regression.lean,+Silmaril.Languages.Python.Source.Closure.Frame.Thms Silmaril,,-DautoImplicit=false)
$(call $(1),tests/languages/python/closure-compiler/Regression.lean,+Silmaril.Languages.Python.Compile.Closure.Thms Silmaril,,-DautoImplicit=false)
$(call $(1),tests/languages/python/closure-compiler/BodyTheorems.lean,+Silmaril.Languages.Python.Compile.Closure.Body.Thms Silmaril,,-DautoImplicit=false,LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-scope/check_intake.py --closure-bodies)
$(call $(1),tests/languages/python/closure-compiler/Link.lean,+Silmaril.Languages.Python.Compile.Closure.Link.Thms Silmaril,,-DautoImplicit=false)
endef

define python-runs-fixtures
$(call $(1),tests/languages/python/closure-compiler/RunnerTheorems.lean,+Silmaril.Languages.Python.Compile.Closure.Run.Thms Silmaril,,-DautoImplicit=false,$(call python-checks,\
		tests/languages/python/closure-compiler/check_runs.py \
		tests/languages/python/closure-compiler/check_freevars.py \
		tests/languages/python/closure-compiler/check_cellvars.py))
$(call $(1),tests/languages/python/closed-source/Regression.lean,+Silmaril.Languages.Python.Compile.Closed.Thms Silmaril,,-DautoImplicit=false,LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-scope/check_intake.py --closed-compiler)
endef

check-integrations-python:
	$(call group-mark,start)
	$(call check-series,python)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.Closure.CodeNames.Defs +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Languages.Python.Compile.Closure.CodeNames.Defs +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Defs && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/closure-compiler/check_conames.py)
	$(call check-series,python-runs)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.ModuleEntry.Thms,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-module-entry/check_intake.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.ModuleEntry.Run.Thms,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-module-entry/check_run.py)
	$(call group-mark,end)

# Python module-entry functions.
check-integrations-python-functions:
	$(call group-mark,start)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Thms,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-module-entry/check_functions.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms,$(CHECK_TARGETS)),LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-module-entry/check_function_run.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.Closure.VarNames.Defs +Silmaril.Languages.Python.Compile.Closure.VarNames.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Languages.Python.Compile.Closure.VarNames.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms && LAKE="$(LAKE)" $(PYTHON) -I tests/languages/python/source-module-entry/check_varnames.py)
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms && $(call python-checks,\
		tests/languages/python/source-module-entry/check_keyword_default.py \
		scripts/check-python-division-call-transport.py \
		scripts/check-python-finite-numeric-equality.py \
		scripts/check-python-mixed-finite-addition.py))
	$(if $(filter Silmaril +Silmaril.Languages.Python.Compile.Closure.Run.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +Silmaril.Languages.Python.Compile.Closure.Run.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms +Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Thms && $(call python-checks,\
		tests/languages/python/source-module-entry/check_return_local_call.py \
		tests/languages/python/source-module-entry/check_factory_results.py \
		tests/languages/python/source-module-entry/check_nested_lambdas.py))
	$(call group-mark,end)

# Native SQLite, Wasm, release, ELF and compiler explorer suites.
check-integrations-tools:
	$(call group-mark,start)
	$(if $(filter Silmaril $(SQLITE_SOURCE_SPEC_TARGETS),$(CHECK_TARGETS)),\
		$(CHECK_GROUP_BUILD) $(SQLITE_SOURCE_SPEC_TARGETS) && $(leaf-lake) bash examples/sqlite-source-spec/check.sh --lean)
	$(if $(filter Silmaril $(SQLITE_NAMED_BAG_TARGET),$(CHECK_TARGETS)),\
		$(leaf-lake) bash examples/sqlite-named-bag/check.sh)
	$(if $(filter Silmaril $(SQLITE_TIMEOUT_SOURCE_TARGET),$(CHECK_TARGETS)),\
		$(CHECK_GROUP_BUILD) $(SQLITE_TIMEOUT_SOURCE_TARGET) +Silmaril.Elf.LeafBundle.Canonical.Checks && $(leaf-lake) bash examples/sqlite-source-spec/check-timeout.sh --lean)
	$(if $(filter Silmaril $(SQLITE_DIAGNOSTIC_PREDICATE_TARGETS),$(CHECK_TARGETS)),\
		$(leaf-lake) $(PYTHON) -I -B tools/sqlite-diagnostic-predicates/replay.py --lean-only)
ifneq ($(filter check-integrations-leaf,$(MAKECMDGOALS)),)
	$(call group-mark,end)

.PHONY: check-integrations-leaf
check-integrations-leaf:
	$(call group-mark,start)
endif
	$(if $(filter Silmaril +Silmaril.X86.PureLeaf.Thms +Silmaril.X86.PureLeaf.CFG.Thms sqlite-pure-propose,$(CHECK_TARGETS)),$(leaf-lake) $(PYTHON) -I tools/sqlite-pure-leaf/check.py)
	$(if $(filter Silmaril +Silmaril.Elf.LeafBundle.Thms,$(CHECK_TARGETS)),$(leaf-lake) $(PYTHON) -IB tools/sqlite-leaf-bundle/check.py)
	$(if $(filter Silmaril +Silmaril.Elf.LeafBundle.Dasl.%,$(CHECK_TARGETS)),$(leaf-lake) $(PYTHON) -IB tools/sqlite-leaf-bundle/dasl.py --linked-only --out .lake/sqlite-leaf-bundle/dasl-check)
ifneq ($(filter check-integrations-leaf-tail,$(MAKECMDGOALS)),)
	$(call group-mark,end)

.PHONY: check-integrations-leaf-tail
check-integrations-leaf-tail:
	$(call group-mark,start)
endif
	$(if $(filter Silmaril +Silmaril.Elf.LeafBundle.Canonical.%,$(CHECK_TARGETS)),$(leaf-lake) $(PYTHON) -IB tools/sqlite-canonical-pure/replay.py)
	$(if $(filter Silmaril +Silmaril.Elf.Corpus.SqliteTranslationRecord.%,$(CHECK_TARGETS)),$(PYTHON) -I scripts/check-sqlite-translation-record.py)
	$(if $(CHECK_GROUPS_SPLIT),,$(MAKE) check-integrations-lemon-wasm)
	$(if $(CHECK_GROUPS_SPLIT),,$(MAKE) check-integrations-release)
	$(if $(filter Silmaril +Silmaril.SSA.RVSDG.LambdaSSA.Theta.% +Silmaril.Proofs.SSA.RVSDG.LambdaSSA.Theta.%,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) +tests.ssa.RVSDGLambdaSSATheta)
	$(if $(filter Silmaril +Silmaril.Formats.JsonDemo.KParser.Defs +Silmaril.Formats.JsonDemo.KLexer.Defs,$(CHECK_TARGETS)),$(fixture-env) lean -DautoImplicit=false -DwarningAsError=true benchmarks/json-kernel-bench/JsonFixture.lean)
	$(call group-mark,end)

# The SQLite Lemon and Wasm machine checks of check-integrations-tools, a group of their own with
# CHECK_JOBS of 4 or more (check-integrations-tools runs them in place otherwise).
define wasm-fixtures
$(call $(1),tests/wasm/operational-determinism/Regression.lean,+Silmaril.Wasm.Execution.Core.Entry.Determinism.Thms Silmaril)
$(call $(1),tests/wasm/global-profile/Regression.lean,+Silmaril.Wasm.Execution.Core.GlobalProfile.Thms Silmaril)
$(call $(1),tests/wasm/closed-functional/Regression.lean,+Silmaril.Wasm.Execution.Core.Entry.ClosedFunctional.Thms Silmaril,+Silmaril.Wasm.Det.NaN.Litmus.Thms +Silmaril.Wasm.Execution.Core.Exec.InstantiateIff)
$(call $(1),tests/wasm/intrinsic-machine/OpSem.lean,+Silmaril.Wasm.Execution.Core.Intrinsic.OpSem.Thms Silmaril,+Silmaril.Wasm.Execution.Core.Intrinsic.Call.Thms)
$(call $(1),tests/wasm/intrinsic-machine/Call.lean,+Silmaril.Wasm.Execution.Core.Intrinsic.OpSem.Thms Silmaril)
$(call $(1),tests/wasm/memory-profile/Regression.lean,+Silmaril.Wasm.Execution.Core.MemoryProfile.Thms,,--run)
endef

check-integrations-lemon-wasm:
	$(call group-mark,start)
	$(if $(filter sqlite-lemon-tables $(SQLITE_LEMON_CONTROL),$(CHECK_TARGETS)),\
	  $(CHECK_GROUP_BUILD) sqlite-lemon-tables && bash tools/sqlite-lemon/check.sh --push,\
	  $(if $(filter $(SQLITE_LEMON_SOURCE_TARGET) $(SQLITE_LEMON_AUTOMATON_TARGET) $(SQLITE_LEMON_FIRST_TARGET) $(SQLITE_LEMON_LOOKAHEAD_TARGET) $(SQLITE_LEMON_ACTIONS_TARGET),$(CHECK_TARGETS)),\
	    bash tools/sqlite-lemon/check.sh \
	      $(if $(filter $(SQLITE_LEMON_SOURCE_TARGET),$(CHECK_TARGETS)),--source-only) \
	      $(if $(filter $(SQLITE_LEMON_AUTOMATON_TARGET),$(CHECK_TARGETS)),--automaton-only) \
	      $(if $(filter $(SQLITE_LEMON_FIRST_TARGET),$(CHECK_TARGETS)),--first-only) \
	      $(if $(filter $(SQLITE_LEMON_LOOKAHEAD_TARGET),$(CHECK_TARGETS)),--lookahead-only) \
	      $(if $(filter $(SQLITE_LEMON_ACTIONS_TARGET),$(CHECK_TARGETS)),--actions-only)))
	$(if $(filter $(SQLITE_LEMON_LOGICAL_TARGET),$(CHECK_TARGETS)),$(leaf-lake) PYTHON="$(PYTHON)" bash tools/sqlite-lemon/normalized-input.sh --check-order)
	$(call check-series,wasm)
	$(if $(filter Silmaril +Silmaril.Wasm.Binaryen.Intrinsic.% +Silmaril.Proofs.Wasm.Binaryen.Intrinsic.%,$(CHECK_TARGETS)),LAKE="$(LAKE)" bash tests/wasm/binaryen-intrinsic/check.sh)
	$(call group-mark,end)

# Lower-parallelism runs still run the release and explorer checks in order.
.PHONY: check-integrations-release-core check-integrations-explorer
check-integrations-release: check-integrations-release-core
	$(MAKE) check-integrations-explorer

define storeld-fixtures
$(call $(1),tools/storeld-preflight/tests/Clock.lean,storeld-preflight,+Silmaril.Elf.Link.Storeld.Example.Files.Defs)
$(call $(1),tools/storeld-preflight/tests/RuntimeImports.lean,storeld-preflight,,--run)
endef

check-integrations-release-core:
	$(call group-mark,start)
	$(if $(filter wasm-opt,$(CHECK_TARGETS)),$(CHECK_GROUP_BUILD) $(RELEASE_BINARIES) && $(MAKE) release-check)
	$(if $(filter elf-pages,$(CHECK_TARGETS)),$(MAKE) elf-check)
	$(if $(filter silmaril-parse,$(CHECK_TARGETS)),$(PYTHON) -B -m unittest discover -s tests/tools/binja-silmaril -v)
	$(if $(filter sqlelf-pages,$(CHECK_TARGETS)),$(MAKE) sqlelf-check)
	$(if $(filter storeld-preflight,$(CHECK_TARGETS)),bash tools/storeld-preflight/tests/offline.sh .lake/build/bin/storeld-preflight)
	$(call check-series,storeld)
	$(call group-mark,end)

# check.sh already runs this probe when the evidence suite is selected.
check-integrations-explorer:
	$(call group-mark,start)
	$(if $(EXPLORER_CHECK),$(MAKE) compiler-explorer-check)
	$(if $(EXPLORER_CHECK),,$(if $(filter $(FIELD_CAST_TARGET),$(CHECK_TARGETS)),LAKE="$(LAKE)" tools/compiler-explorer/field-cast-runtime/check.sh))
	$(call group-mark,end)

.PHONY: sqlite-lemon-check
sqlite-lemon-check:
	$(LAKE) build --wfail $(SQLITE_LEMON_TARGETS)
	bash tools/sqlite-lemon/check.sh --push

# The Lean-NDJSON fixture is what lean4export writes now (docs/projects/formal-rows.md).
lean-ndjson-check:
	scripts/lean-ndjson/export-fixtures.sh --check

# The compiler explorer end to end: the exporter on every manifest, the statuses against
# examples/compiler-explorer/expected-status.txt, the database and view tests
# (docs/projects/compiler-explorer.md).
compiler-explorer-check:
	$(MAKE) -j2 compiler-explorer-unit-check compiler-explorer-evidence-check

.PHONY: compact-c-check
compact-c-check:
	LAKE="$(LAKE)" bash tools/compiler-explorer/compact-check.sh

compiler-explorer-evidence-check:
	LAKE="$(LAKE)" PYTHON="$(PYTHON)" tools/compiler-explorer/check.sh

compiler-explorer-unit-check:
	$(PYTHON) -I tools/compiler-explorer/tests/test_cexplorer.py
	node --test tools/compiler-explorer/tests/view.test.mjs

COMPILER_EXPLORER_DB ?= .lake/compiler-explorer/explorer.sqlite
compiler-explorer-serve:
	@mkdir -p "$(dir $(COMPILER_EXPLORER_DB))"
	$(PYTHON) -I tools/compiler-explorer/cexplorer.py ingest "$(COMPILER_EXPLORER_DB)" examples/compiler-explorer/manifests/*.json
	$(PYTHON) -I tools/compiler-explorer/cexplorer.py serve "$(COMPILER_EXPLORER_DB)"

# The logic graph's records files: editing a records file
# rebuilds its loader incrementally (docs/projects/logic-graph.md).
logic-graph-check:
	LAKE="$(LAKE)" $(LOGIC_GRAPH_PROBE)

.PHONY: multipart-jsonl-check multipart-jsonl-build multipart-jsonl-replay
multipart-jsonl-check: multipart-jsonl-build
	$(MAKE) multipart-jsonl-replay

multipart-jsonl-build:
	$(LAKE) build --wfail --no-cache $(MULTIPART_JSONL_TARGETS)

multipart-jsonl-replay:
	$(call group-mark,start)
	LAKE="$(LAKE)" $(PYTHON) -I scripts/multipart-jsonl/check.py
	LAKE="$(LAKE)" $(PYTHON) -I scripts/multipart-jsonl/check-emitter.py
	$(call group-mark,end)

# The ELF reader's pinned files, generated modules and explorer data (docs/projects/systems/elf-reader.md).
ELF_PINNED := $(foreach n,HelloGcc HelloClang Sha256sum ZlibChecksums ZlibLibz GlibcLibm GlibcLibc,\
	Silmaril.Elf.Staged.Pinned.$(n).Thms Silmaril.Elf.Staged.Pinned.$(n).Functions)
ELF_REGION_PROOFS := Silmaril.Elf.Staged.Pinned.HelloGcc.Regions.Examples.Thms \
	Silmaril.Machine.Region.X86.CFG.Semantic.Thms Silmaril.Machine.Region.X86.CFG.View.Thms
elf-check:
	examples/elf/pin.sh --check
	$(CHECK_GROUP_BUILD) elf-staged elf-pages Silmaril.Elf.Staged.Reader.Examples \
		$(ELF_PINNED) $(ELF_REGION_PROOFS) Silmaril.Elf.Staged.Pinned.ZlibChecksums.Contracts
	scripts/elf-reader/gen.sh --check --prebuilt
	scripts/elf-reader/test-pages.sh

# The explorer's SQLELF elf_sections tables (tools/sqlelf-pages, docs/projects/sqlelf.md).
sqlelf-check:
	$(CHECK_GROUP_BUILD) sqlelf-pages
	tools/sqlelf-pages/self-test.sh

release-check:
	$(PYTHON) tools/binaryen-lean/check-release.py --jobs $$(nproc) --report build/wasm-checks.json
	$(MAKE) stage
	build/bin/sil --help >/dev/null
	build/bin/sil wasm opt --print-presets >/dev/null

process-check:
	$(LAKE) build --wfail \
		Silmaril.Process.Thms \
		Silmaril.Process.Model.Thms \
		Silmaril.Process.Shapes.Thms \
		Silmaril.Process.Syscalls.Linux.Thms \
		Silmaril.Process.Syscalls.X86.Thms \
		Silmaril.Process.X86.Thms \
		Silmaril.Process.RiscV.Thms \
		Silmaril.Process.Probes.Thms \
		Silmaril.Process.Musl.Thms \
		Silmaril.Process.Sha256.Thms \
		Silmaril.Process.LPS.Problems.GnuSha256sum.Close
	$(MAKE) process-gates
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/NullPointerEquality.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/BitwiseRuntime.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/MemberRuntime.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/ShiftRuntime.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonPredicateContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/GnuDefaultVisibility.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/MimallocOsContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/MimallocOsFlagsContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/SqliteBuildQueriesContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/SqliteGlobalVersionExecution.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/SqliteGlobalVersionMachine.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/DarkhttpdLogEncodingContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonArraySizeContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonSuffixContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_suffix_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonDetachContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonDetachMachine.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/cerberus/CjsonArrayItemObservation.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonArrayItemContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonArrayItemMachine.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_array_item_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true tests/cerberus/CjsonInsertObservation.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonInsertContext.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonInsertMachine.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_insert_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_array_item_inputs.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonArrayEquivalence.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_array_equivalence_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/CjsonDetachEquivalence.lean)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_detach_equivalence_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(PYTHON) -I tools/corpus/check_cjson_detach_native.py)
	$(if $(filter CerberusTests,$(CHECK_TARGETS)),$(LAKE) env lean -DwarningAsError=true --run tests/cerberus/LoopControl.lean)

# Source-only process gates; they read no build output.
process-gates:
	$(PYTHON) -I tools/corpus/check_cjson_predicate_inputs.py
	$(PYTHON) -I tools/corpus/check_mimalloc_os_inputs.py
	$(PYTHON) -I tools/corpus/check_mimalloc_os_flag_inputs.py
	$(PYTHON) -I tools/corpus/check_sqlite_build_query_inputs.py
	$(PYTHON) -I tools/corpus/check_darkhttpd_logencoding_inputs.py
	$(PYTHON) -I tools/corpus/check_cjson_array_size_inputs.py
	$(PYTHON) -I tools/corpus/check_cjson_suffix_inputs.py
	$(PYTHON) -I tools/corpus/check_cjson_detach_inputs.py
	$(PYTHON) tools/process-release/facts.py --check
	$(PYTHON) tools/process-release/check_headers.py
	$(PYTHON) apps/sha256sum-min/build.py --verify-only
	$(PYTHON) tools/verification-projects/x86_probe_problems.py check
	@if [ "$$(uname -s)" = Linux ]; then \
		$(PYTHON) -B tools/verification-projects/lps_probes.py check --offline; \
	else \
		echo 'lps probe ELF rebuild skipped on non-Linux host; CI runs the Linux offline and native gates'; \
	fi

# The project framework, its format adapters and shapes, and the self-test module (its own
# library, see lakefile.toml). `make project-check` also runs the Rust CLI over them.
project-lean:
	$(LAKE) build --wfail \
		Silmaril.Project.Defs \
		Silmaril.Project.Formats.Thms \
		Silmaril.Project.Shapes.Format.Thms \
		Silmaril.Project.Shapes.Language.Thms \
		Silmaril.Project.Shapes.Consequence.Thms \
		Silmaril.Project.Languages.Wasm.Defs \
		Silmaril.Project.Shapes.Elf.Thms \
		Silmaril.Project.Shapes.X86.Thms \
		Silmaril.Project.Shapes.Cli.Thms \
		Silmaril.Project.Room.Thms \
		Silmaril.Project.Shapes.SysV.Thms \
		Silmaril.Project.Shapes.C.Thms \
		Silmaril.Project.Shapes.SysV.Rtl.Defs \
		Silmaril.Project.Shapes.CompilesTo.Thms \
		Silmaril.LogicGraph.Consequence.Containers.Defs \
		Silmaril.LogicGraph.Audit.Defs \
		Silmaril.LogicGraph.Catalogue.Defs \
		ProjectSelfTest \
		SysVTvExample \
		CompilesToExamples

project-tool:
	$(CARGO) build --release --locked --manifest-path tools/silmaril-project/Cargo.toml
	@mkdir -p build/bin
	cp "$(PROJECT_TARGET)/release/silmaril-project" build/bin/silmaril-project
	cp scripts/sil build/bin/sil
	chmod +x build/bin/sil

# The explorer page and its database in _site, from the built libraries of the project's modules
# (silmaril.toml); .github/workflows/pages.yml publishes _site to Hosted CAS
# (https://silmaril.autoresearch.inc/). With PAGES_SOURCE_REV, a commit of PAGES_SOURCE_URL that
# holds these sources (the Explorer workflow passes the pushed commit), the page
# links problems and answers to their Lean sources there. It is not guessed from the checkout: a
# local or build-service HEAD may be a commit GitHub does not have, and its links would be broken.
PAGES_SOURCE_URL ?= https://github.com/hiloopai/silmaril-lean
PAGES_SOURCE_REV ?=
# The Hosted CAS job defers the scan until its complete checkout on the runner.
PAGES_TREE_FLAGS ?=
# A reused worker can have unmarked Explorer directories and stale sidecars.
# Keep the checkout and build caches in place, but archive only a fresh _site.
PAGES_ARCHIVE_ROOT :=
override PAGES_DIR := $(if $(PAGES_ARCHIVE_ROOT),$(PAGES_ARCHIVE_ROOT)/)_site

.PHONY: pages-archive
# Cargo shares the submake's jobserver with the page generators. Give cold
# release builds more slots on wide workers; keep the small-host schedule.
pages-archive:
	@set -eu; \
	stage=$$(mktemp -d .pages.XXXXXXXX); \
	trap 'rm -rf "$$stage"' EXIT; \
	jobs=3; \
	if [ "$$(nproc 2>/dev/null || echo 1)" -ge 8 ]; then jobs=8; fi; \
	$(MAKE) -j"$$jobs" pages PAGES_ARCHIVE_ROOT="$$stage"

# Build the manifest roots and all generators in one strict Lake traversal.
# The dump and the independent renderers can then read the same finished build.
.PHONY: pages-base pages-compiler pages-generators pages-wasm pages-containers pages-elf
pages-generators:
	python3 -I scripts/pages-build.py wasm-pages \
	  Silmaril.Containers.Noop.Thms Silmaril.Containers.Fixtures.Thms Silmaril.Containers.Mini.Thms \
	  Silmaril.Containers.Http.Thms Silmaril.Containers.HttpServe.Thms \
	  elf-pages $(ELF_PINNED) $(ELF_REGION_PROOFS) Silmaril.Elf.Staged.Pinned.ZlibChecksums.Contracts sqlelf-pages
	mkdir -p "$(PAGES_DIR)"

pages-base: project-tool pages-generators
	build/bin/silmaril-project dump --lake lake --no-build
	build/bin/silmaril-project check
	build/bin/silmaril-project sqlite --httpvfs $(PAGES_TREE_FLAGS) > /dev/null

pages-compiler: pages-base
	# Add the public corpus to the same DB the published Corpus tab opens.
	rm -f "$(PAGES_DIR)/project.sqlite"
	PYTHONPATH="$(CURDIR)/scripts/corpus" $(PYTHON) scripts/corpus/database.py --base .lake/silmaril/project.sqlite --output "$(PAGES_DIR)/project.sqlite" \
	  $(if $(PAGES_SOURCE_REV),--source-rev $(PAGES_SOURCE_REV))
	# The component-test page reads the binaries, their WAT, the report and the oracle's results.
	mkdir -p "$(PAGES_DIR)/component-tests"
	cp examples/component-tests/*.wasm examples/component-tests/*.wat examples/component-tests/*.json "$(PAGES_DIR)/component-tests/"
	$(PYTHON) -I tools/compiler-explorer/fixtures.py viewer --out "$(PAGES_DIR)"
	$(PYTHON) -I tools/compiler-explorer/pages.py --project "$(PAGES_DIR)/project.sqlite" --out "$(PAGES_DIR)/compiler"

pages-wasm: pages-generators
	# The Wasm component, module and function pages read static files next to the page.
	.lake/build/bin/wasm-pages silmaril/artifacts.toml "$(PAGES_DIR)"
	# The acceptor section reads the committed Wasmtime harness report (make acceptor-report).
	cp tools/wasm-acceptor-harness/report.json "$(PAGES_DIR)/acceptor-runs.json"
	# The WAST tab reads the committed spec-suite report and oracle results.
	$(PYTHON) -I tools/wasm-wast/gen.py site "$(PAGES_DIR)"

pages-containers: pages-generators
	# The Containers tab reads the descriptions of the worked examples (docs/projects/systems/containers-examples.md).
	lake env lean --run examples/containers/Examples.lean --json "$(PAGES_DIR)/containers-examples.json"

pages-elf: pages-generators
	# The ELF pages read the checked theorem modules of the pinned files (tools/elf-pages).
	lake env .lake/build/bin/elf-pages "$(PAGES_DIR)"
	# The SQLELF elf_sections tables read their checked theorem modules (tools/sqlelf-pages).
	lake env .lake/build/bin/sqlelf-pages "$(PAGES_DIR)"

pages: pages-compiler pages-wasm pages-containers pages-elf
	# Index the finished SQLite snapshot and all of the published sidecars.
	build/bin/silmaril-project explore --db "$(PAGES_DIR)/project.sqlite" --out "$(PAGES_DIR)/index.html" --vfs-chunk 65536 \
	  $(if $(PAGES_SOURCE_REV),--source-url $(PAGES_SOURCE_URL) --source-rev $(PAGES_SOURCE_REV))
ifneq ($(PAGES_ARCHIVE_ROOT),)
	# Compress only the worker-to-runner transport to fit the per-file transfer limit.
	cp build/bin/silmaril-project "$(PAGES_DIR)/.silmaril-project-bin"
	# Prefer fast gzip, but retain the original compression if the result
	# would exceed the worker's 256 MiB output limit.
	set -eu; archive="$(PAGES_ARCHIVE_ROOT)/pages-site.tar.gz"; \
	compress='gzip -1'; \
	if command -v pigz >/dev/null 2>&1; then compress='pigz -1 -p 4'; fi; \
	tar -cf "$$archive" --use-compress-program="$$compress" -C "$(PAGES_ARCHIVE_ROOT)" _site; \
	size=$$(wc -c < "$$archive"); \
	if [ "$$size" -gt $$((256 * 1024 * 1024)) ]; then \
		tar -czf "$$archive" -C "$(PAGES_ARCHIVE_ROOT)" _site; \
	fi
	test ! -d pages-site.tar.gz
	mv -f "$(PAGES_ARCHIVE_ROOT)/pages-site.tar.gz" pages-site.tar.gz
endif

# The committed runtime report of the acceptor components (tools/wasm-acceptor-harness/report.json):
# every suite under Wasmtime, by this fixed command (the report records it and has no timestamps,
# so a rerun on the same files writes the same bytes). CI reruns it and fails on any difference.
acceptor-report:
	cd tools/wasm-acceptor-harness && CARGO_TARGET_DIR=target $(CARGO) build --release --locked
	cd tools/wasm-acceptor-harness && LC_ALL=C target/release/wasm-acceptor-harness suites/*.json --out report.json

# The registry and records checks, without Lean (what CI runs when their inputs change).
project-registry: project-tool
	SIL=build/bin/silmaril-project examples/project/registry-check.sh

project-check: project-tool
	LAKE="$(LAKE)" SIL=build/bin/silmaril-project examples/project/selftest.sh

demo: tools
	$(PYTHON) tools/binaryen-lean/test-release-demo.py --bin-dir build/bin

demo-process:
	$(LAKE) build --wfail Silmaril.Process.Thms

demo-sha256:
	$(LAKE) build --wfail Silmaril.Process.CLI.Sha256Cli.Binary Silmaril.Process.LPS.Problems.Sha256Cli.EndToEnd
	$(LAKE) build --wfail Silmaril.Process.LPS.Problems.GnuSha256sum.Close

help:
	@echo 'make tools    Build seven native Wasm tools and stage build/bin/sil'
	@echo 'make library  Check every included Lean library module'
	@echo 'make cache    Restore dependencies; with LAKE_CI_BUCKET, the seed of main and the check targets'
	@echo 'make check    Build library, tools and proof roots; run native regressions (CHECK_JOBS=2)'
	@echo 'make project-tool   Build sil project (Cargo) and stage it in build/bin'
	@echo 'make project-registry  Run the sil project checks that need no Lean: init, lock, lint'
	@echo 'make compiler-explorer-serve  Browse compiler fixtures locally (127.0.0.1:8765)'
	@echo 'make compact-c-check  Check the compact C codecs, examples and selected proof modules'
	@echo 'make project-check  Run the sil project self-test: init, lock, lint, dump, check, explore'
	@echo 'make acceptor-report  Run the Wasm acceptor suites under Wasmtime and write tools/wasm-acceptor-harness/report.json'
	@echo 'make pages    Write the explorer site to _site, as published to Hosted CAS (needs the project libraries built)'
	@echo 'make demo     Build tools; run the assemble/optimize/link/execute example'
	@echo 'make demo-process  Build the public process headers and theorem slice'
	@echo 'make demo-sha256   Build the sha256-cli and GNU sha256sum-min end-to-end proofs'
	@echo 'make process-check Run process facts, layout, catalogue and probe gates'
	@echo 'make x86-abi-check Run Linux and System V ABI regressions and the native x86-64 probe'
	@echo 'make stage    Stage already-built tools without compiling'

# The Cerberus oracle replays over benchmarks/cerberus-elaboration/oracle (docs/projects/cerberus.md).
CERBERUS_ORACLE := benchmarks/cerberus-elaboration/oracle
CERBERUS_ORACLES := $(filter ci_cerberus_%,$(CERBERUS_TARGETS))
# Keep the genuine oracle's complete replay, including on a fresh scoped build.
CERBERUS_REPLAYS := $(if $(filter ci_cerberus_genuine_oracle,$(CHECK_TARGETS)),$(CERBERUS_ORACLES),$(filter $(CERBERUS_ORACLES),$(CHECK_TARGETS)))
cerberus-replay = $(if $(filter $(1),$(CERBERUS_REPLAYS)),.lake/build/bin/$(1) $(CERBERUS_ORACLE)$(2))
.PHONY: cerberus-oracle check-cerberus-oracle
cerberus-oracle: private CERBERUS_REPLAYS := $(CERBERUS_ORACLES)
check-cerberus-oracle: private CERBERUS_ORACLE_BUILD := $(filter-out $(CHECK_TARGETS),$(CERBERUS_REPLAYS))
cerberus-oracle check-cerberus-oracle:
	$(if $(CERBERUS_ORACLE_BUILD),$(CHECK_GROUP_BUILD) $(CERBERUS_ORACLE_BUILD))
	$(call cerberus-replay,ci_cerberus_genuine_oracle)
	$(call cerberus-replay,ci_cerberus_elaboration_oracle)
	$(call cerberus-replay,ci_cerberus_integer_cast)
	$(call cerberus-replay,ci_cerberus_parameter_call,/call-id/core.sexp.gz)
