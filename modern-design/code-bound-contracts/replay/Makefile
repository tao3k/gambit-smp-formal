# Build ASan+UBSan C AttackTrace replay binaries for gambit-modern-replay.
# Lives in gambit-smp-formal so Gambit's upstream tests/conc/ stays 100% pure
# native Gambit C tests with zero JSON parsing or shadow-model boilerplate.

CC ?= /usr/bin/clang
GAMBIT_LIB ?= ../../../../../.data/worktrees/gambit-modern-design/lib
OUT_DIR ?= ../../../../../.cache/tasks/modern-design-c10-conc
UNAME_S := $(shell uname -s)
ifeq ($(UNAME_S),Linux)
SANITIZE_FLAGS ?= -fsanitize=address,undefined
else
SANITIZE_FLAGS ?= -fsanitize=undefined
endif
CFLAGS ?= -std=c11 -O1 -g -fno-omit-frame-pointer $(SANITIZE_FLAGS) -Wall -Wextra -Werror -I$(GAMBIT_LIB) -I.
LDFLAGS ?= $(SANITIZE_FLAGS) -lpthread

BINS := \
	$(OUT_DIR)/test_conc_substrate_asan \
	$(OUT_DIR)/test_sync_rc_gcht_asan \
	$(OUT_DIR)/test_device_borrow_io_asan \
	$(OUT_DIR)/test_vm_registry_resize_asan \
	$(OUT_DIR)/test_parker_worksteal_asan

.PHONY: all clean

all: $(OUT_DIR) $(BINS)

$(OUT_DIR):
	mkdir -p $(OUT_DIR)

$(OUT_DIR)/test_%_asan: replay_%.c attack_replay_common.h
	$(CC) $(CFLAGS) $< $(LDFLAGS) -o $@

clean:
	rm -f $(BINS)
