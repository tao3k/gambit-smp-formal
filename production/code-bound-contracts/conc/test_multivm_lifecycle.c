/* File: "test_multivm_lifecycle.c" */

/* Real libgambit.a-linked Multi-VM lifecycle and signal/interrupt registry
 * stress test: exercises genuine ___setup, ___setup_vmstate, ___cleanup_vmstate,
 * ___raise_interrupt, and ___cleanup concurrently across multiple VMs under
 * TSan, ASan, and UBSan.
 */

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if !defined(_WIN32)
#include <unistd.h>
#endif

#include "gambit.h"

#define SCHEME_LIBRARY_LINKER ___LNK___gambit

___BEGIN_C_LINKAGE
extern ___mod_or_lnk SCHEME_LIBRARY_LINKER (___global_state);
___END_C_LINKAGE

static volatile int g_stop_raisers = 0;

static void *interrupt_raiser_thread(void *arg)
{
  int i;
  (void)arg;
  for (i = 0; i < 200 || !__atomic_load_n(&g_stop_raisers, __ATOMIC_ACQUIRE); i++)
    {
      ___raise_interrupt(___INTR_OTHER);
      if ((i & 31) == 0)
        {
#if !defined(_WIN32)
          usleep(50);
#endif
        }
    }
  return NULL;
}

#ifndef ___SINGLE_VM
static void *multivm_worker_thread(void *arg)
{
  int iter;
  int rounds = *(int *)arg;
  for (iter = 0; iter < rounds; iter++)
    {
      ___virtual_machine_state vm =
        (___virtual_machine_state)calloc(1, sizeof(___virtual_machine_state_struct));
      ___SCMOBJ err;
      if (vm == NULL)
        {
          fprintf(stderr, "calloc vmstate failed\n");
          exit(2);
        }
      err = ___setup_vmstate(vm);
      if (err != ___FIX(___NO_ERR))
        {
          fprintf(stderr, "___setup_vmstate failed at iter=%d err=%ld\n",
                  iter, (long)___INT(err));
          free(vm);
          exit(3);
        }
      ___raise_interrupt(___INTR_OTHER);
      ___cleanup_vmstate(vm);
      free(vm);
    }
  return NULL;
}
#endif

int main(void)
{
  ___setup_params_struct setup_params;
  ___SCMOBJ err;
  pthread_t raisers[2];
  int i;

#if !defined(_WIN32)
  (void)alarm(45u);
#endif

  ___setup_params_reset(&setup_params);
  setup_params.version = ___VERSION;
  setup_params.linker  = SCHEME_LIBRARY_LINKER;

  err = ___setup(&setup_params);
  if (err != ___FIX(___NO_ERR))
    {
      fprintf(stderr, "___setup failed: %ld\n", (long)___INT(err));
      return 1;
    }

  for (i = 0; i < 2; i++)
    {
      if (pthread_create(&raisers[i], NULL, interrupt_raiser_thread, NULL) != 0)
        {
          fprintf(stderr, "pthread_create raiser failed\n");
          return 1;
        }
    }

#ifndef ___SINGLE_VM
  {
    pthread_t workers[2];
    int rounds = 16;
    for (i = 0; i < 2; i++)
      {
        if (pthread_create(&workers[i], NULL, multivm_worker_thread, &rounds) != 0)
          {
            fprintf(stderr, "pthread_create multivm worker failed\n");
            return 1;
          }
      }
    for (i = 0; i < 2; i++)
      pthread_join(workers[i], NULL);
  }
#endif

  __atomic_store_n(&g_stop_raisers, 1, __ATOMIC_RELEASE);
  for (i = 0; i < 2; i++)
    pthread_join(raisers[i], NULL);

  ___cleanup();
  printf("MULTIVM_LIFECYCLE_OK\n");
  return 0;
}
