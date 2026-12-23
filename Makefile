.PHONY: usage

usage:
	@echo "usage: make <command>"
	@echo "Available commands:"
# ML-DSA
	@echo " - ML-DSA"
	@echo "   - build_mldsa: Build the MLDSA library and the mldsa executable."
	@echo "   - clean_mldsa: Clean compiled lean files for the MLDSA library."
	@echo "   - check_mldsa: Same as build_mldsa but also checks that each lean file"
	@echo "                  in the MLDSA library is considered during compilation."
	@echo "   - run_demo: Run key generation, signing and verification with every"
	@echo "               parameter set."
# Test vectors
	@echo " - Test vectors"
	@echo "   - gen_acvp_vectors: (Re)generate test/vectors/acvp-*.txt from the NIST"
	@echo "                       ACVP-Server ML-DSA vectors (needs network access"
	@echo "                       and curl)."
	@echo "                       PER_GROUP=N keeps the first N test cases of each ACVP"
	@echo "                       test group (default 2), and always one for every"
	@echo "                       pre-hash function and every reason for rejection."
# Test suite
	@echo " - Tests"
	@echo "   - build_tests: Build and run the test suite (lake test)."
	@echo "   - clean_tests: Clean compiled lean files for the Test suite."
	@echo "   - check_tests: Build the test suite (without running it) and check that"
	@echo "                  each lean file in the Test suite is considered during"
	@echo "                  compilation."
# Interoperability
	@echo " - Interoperability"
	@echo "   - interop_openssl: Cross-check ML-DSA and HashML-DSA against OpenSSL"
	@echo "                      (version 3.5+)."
	@echo "                      ROUNDS=N runs N rounds per parameter set (default 4)."

.PHONY: build_mldsa
build_mldsa:
	lake build MLDSA mldsa

.PHONY: clean_mldsa
clean_mldsa:
	lake clean

.PHONY: check_mldsa
check_mldsa: clean_mldsa
	./scripts/check_lean_project_compilation.sh MLDSA

.PHONY: run_demo
run_demo:
	lake exe mldsa demo

# Number of test cases kept from the start of each ACVP test group.
PER_GROUP ?= 2

.PHONY: gen_acvp_vectors
gen_acvp_vectors:
	lake exe fetch_acvp --per-group $(PER_GROUP)

.PHONY: build_tests
build_tests:
	lake test

.PHONY: clean_tests
clean_tests:
	lake clean

.PHONY: check_tests
check_tests: clean_tests
	./scripts/check_lean_project_compilation.sh Tests

# Number of interoperability rounds per parameter set.
ROUNDS ?= 4

.PHONY: interop_openssl
interop_openssl:
	./scripts/openssl_interop.sh $(ROUNDS)

# Aggregate commands
# To maintain when you add new components
.PHONY: build_all
build_all: build_mldsa build_tests

.PHONY: clean_all
clean_all: clean_mldsa clean_tests

.PHONY: check_all
check_all: check_mldsa check_tests
