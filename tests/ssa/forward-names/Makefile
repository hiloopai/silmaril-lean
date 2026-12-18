# Run from the repository root in the prepared Lake environment.
.PHONY: check source
check:
	python3 tests/ssa/forward-names/check.py

source:
	@test -n "$(SSA_SOURCE)"
	python3 tests/ssa/forward-names/check_source.py "$(SSA_SOURCE)"
