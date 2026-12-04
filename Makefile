CC      ?= gcc
CFLAGS  ?= -std=c99 -O3 -Wall -Wextra -Werror
SANFLAGS = -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-omit-frame-pointer

.PHONY: all lib test bench lean axioms check-emit clean

all: lean axioms check-emit lib test

lib: build/libveric_kernels.so

build/libveric_kernels.so: c_src/veric_kernels.c c_src/veric_emitted.h
	@mkdir -p build
	$(CC) $(CFLAGS) -fPIC -shared c_src/veric_kernels.c -o $@

test: build/libveric_kernels.so
	@mkdir -p build
	$(CC) $(SANFLAGS) c_src/veric_kernels.c c_src/test_sanitizers.c -o build/test_sanitizers
	./build/test_sanitizers
	$(CC) $(CFLAGS) c_src/bench_suite.c -o build/bench_suite
	./build/bench_suite --verify-all
	python3 python/veric_kernels.py

bench:
	@mkdir -p build
	$(CC) $(CFLAGS) c_src/bench_suite.c -o build/bench_suite
	@for k in popcount magicdiv crc32 fibmod varint winding; do \
		echo "=== $$k ==="; \
		./build/bench_suite --ref $$k; \
		./build/bench_suite --opt $$k; \
	done

lean:
	cd lean && lake build VeriCKernels veric_emit

axioms:
	cd lean && lake env lean AxiomAudit.lean

check-emit:
	@mkdir -p build
	cd lean && lake exe veric_emit --emit-c ../build/reemitted.h
	diff -u c_src/veric_emitted.h build/reemitted.h
	@echo "[PASS] c_src/veric_emitted.h matches Lean 4.36.0 AST emission byte-for-byte!"

clean:
	rm -rf build lean/.lake
