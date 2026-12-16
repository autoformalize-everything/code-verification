// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

#include <stdint.h>

typedef uint64_t (*binop_fn)(uint64_t, uint64_t);

__attribute__((noinline))
uint64_t add_op(uint64_t a, uint64_t b) { return a + b; }

__attribute__((noinline))
static uint64_t sub_op(uint64_t a, uint64_t b) { return a - b; }

__attribute__((noinline))
static uint64_t xor_direct(uint64_t a, uint64_t b) { return a ^ b; }

__attribute__((noinline))
uint64_t apply_tail(binop_fn f, uint64_t a, uint64_t b) {
    return f(a, b);
}

__attribute__((noinline))
uint64_t apply_twice(binop_fn f, uint64_t a, uint64_t b) {
    uint64_t r1 = f(a, b);
    uint64_t r2 = f(r1, b);
    return r2 + xor_direct(a, b);
}

__attribute__((noinline))
uint64_t dispatch(uint64_t sel, uint64_t a, uint64_t b) {
    binop_fn f = (sel & 1) ? add_op : sub_op;
    uint64_t r1 = apply_tail(f, a, b);
    uint64_t r2 = apply_twice(f, a, b);
    return r1 + r2;
}

__attribute__((noreturn))
void _start(void) {
    uint64_t res = dispatch(1, 10, 3);
    register uint64_t x0 __asm__("x0") = res;
    register uint64_t x8 __asm__("x8") = 94; /* SYS_exit_group */
    __asm__ volatile ("svc #0" :: "r"(x0), "r"(x8) : "memory");
    __builtin_unreachable();
}
