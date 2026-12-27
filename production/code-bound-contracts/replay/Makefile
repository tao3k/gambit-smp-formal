# Build ASan+UBSan C AttackTrace replay binaries and migrated C concurrency
# harnesses (../conc/) inside gambit-smp-formal so Gambit's upstream tests/
# stays 100% pure with zero standalone C test harnesses or replay boilerplate.

CC ?= /usr/bin/clang
GAMBIT_SOURCE_ROOT ?= $(shell python3 ../../../scripts/source_target_resolver.py --print-root)
ifeq ($(strip $(GAMBIT_SOURCE_ROOT)),)
$(error Unable to resolve GAMBIT_SOURCE_ROOT; pass GAMBIT_SOURCE_ROOT=<dir> or LEANPOO_SOURCE_BINDING_FILE=<tmp.json>)
endif
GAMBIT_LIB ?= $(GAMBIT_SOURCE_ROOT)/lib
GAMBIT_INC ?= $(GAMBIT_SOURCE_ROOT)/include
OUT_DIR ?= ../../../.cache/replay-bins
UNAME_S := $(shell uname -s)
ifeq ($(UNAME_S),Linux)
SANITIZE_FLAGS ?= -fsanitize=address,undefined
else
SANITIZE_FLAGS ?= -fsanitize=undefined
endif
CFLAGS ?= -std=c11 -O1 -g -fno-omit-frame-pointer $(SANITIZE_FLAGS) -Wall -Wextra -Werror -I$(GAMBIT_SOURCE_ROOT) -I$(GAMBIT_LIB) -I$(GAMBIT_INC) -I.
LDFLAGS ?= $(SANITIZE_FLAGS) -lm -lpthread

BINS := \
	$(OUT_DIR)/test_conc_substrate_asan \
	$(OUT_DIR)/test_sync_rc_gcht_asan \
	$(OUT_DIR)/test_device_borrow_io_asan \
	$(OUT_DIR)/test_vm_registry_resize_asan \
	$(OUT_DIR)/test_parker_worksteal_asan \
	$(OUT_DIR)/test_zero_gc_abi_arena_shm_asan \
	$(OUT_DIR)/test_core_gc_immix_satb_asan \
	$(OUT_DIR)/test_zero_gc_runtime_asan \
	$(OUT_DIR)/test_zero_gc_compiler_and_seams_asan \
	$(OUT_DIR)/test_real_zero_gc_runtime_asan \
	$(OUT_DIR)/test_real_satb_stack_and_bcast_asan \
	$(OUT_DIR)/test_real_gc_hints_and_shm_ring_asan \
	$(OUT_DIR)/test_real_wb_sentinel_and_direct_ipc_asan \
	$(OUT_DIR)/test_real_concurrent_still_sweep_asan \
	$(OUT_DIR)/test_real_minor_order_and_evac_compact_asan \
	$(OUT_DIR)/test_real_wb_bit0_and_weak_compact_asan \
	$(OUT_DIR)/test_real_im_sync1_bloom_tsan_asan \
	$(OUT_DIR)/test_real_immix_holes_and_poller_asan \
	$(OUT_DIR)/test_real_satb_stack_direct_asan \
	$(OUT_DIR)/test_real_concurrent_sweep_direct_asan \
	$(OUT_DIR)/test_real_gc_policy_and_beltway_asan

.PHONY: all clean

all: $(OUT_DIR) $(BINS)

$(OUT_DIR):
	mkdir -p $(OUT_DIR)

$(OUT_DIR)/test_%_asan: replay_%.c attack_replay_common.h | $(OUT_DIR)
	$(CC) $(CFLAGS) $< $(LDFLAGS) -o $@

clean:
	rm -f $(BINS)
