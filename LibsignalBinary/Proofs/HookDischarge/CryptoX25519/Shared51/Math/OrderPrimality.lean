/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec -- proof-setup: allow-public-import
public import LibsignalBinary.UntrustedSpecs.Crypto.X25519Defs
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.OrderPrimality

/-!
# Subgroup prime orders and group-exponent divisibility

Thin forwarding layer delegating to `HookDischarge.EdwardsPoint.Math.OrderPrimality`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.OrderPrimality

open VerifiedLibraries.Common (p25519 edOrderL)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field (IsPrime)

export LibsignalBinary.UntrustedSpecs.Crypto.X25519 (twistOrderL)

theorem twistOrderL_pos : 0 < twistOrderL :=
  EdwardsPoint.Math.OrderPrimality.twistOrderL_pos

theorem twistOrderL_gt_one : 1 < twistOrderL :=
  EdwardsPoint.Math.OrderPrimality.twistOrderL_gt_one

theorem edOrderL_odd : edOrderL % 2 = 1 :=
  EdwardsPoint.Math.OrderPrimality.edOrderL_odd

theorem twistOrderL_odd : twistOrderL % 2 = 1 :=
  EdwardsPoint.Math.OrderPrimality.twistOrderL_odd

theorem two_pow_252_lt_edOrderL : 2 ^ 252 < edOrderL :=
  EdwardsPoint.Math.OrderPrimality.two_pow_252_lt_edOrderL

theorem two_pow_252_lt_twistOrderL : 2 ^ 252 < twistOrderL :=
  EdwardsPoint.Math.OrderPrimality.two_pow_252_lt_twistOrderL

theorem eight_mul_edOrderL_lt_two_pow_256 : 8 * edOrderL < 2 ^ 256 :=
  EdwardsPoint.Math.OrderPrimality.eight_mul_edOrderL_lt_two_pow_256

theorem four_mul_twistOrderL_lt_two_pow_256 : 4 * twistOrderL < 2 ^ 256 :=
  EdwardsPoint.Math.OrderPrimality.four_mul_twistOrderL_lt_two_pow_256

theorem curve_twist_card_sum : 8 * edOrderL + 4 * twistOrderL = 2 * (p25519 + 1) :=
  EdwardsPoint.Math.OrderPrimality.curve_twist_card_sum

theorem edOrderL_prime : IsPrime edOrderL :=
  EdwardsPoint.Math.OrderPrimality.edOrderL_prime

theorem twistOrderL_prime : IsPrime twistOrderL :=
  EdwardsPoint.Math.OrderPrimality.twistOrderL_prime

theorem nat_pred_gcd {P : Nat → Prop}
    (hsub : ∀ a b, a ≤ b → P a → P b → P (b - a)) :
    ∀ a b, P a → P b → P (Nat.gcd a b) :=
  EdwardsPoint.Math.OrderPrimality.nat_pred_gcd hsub

theorem dvd_four_mul_or_dvd_eight_of_dvd_eight_mul_prime {p d : Nat}
    (hp : IsPrime p) (hdvd : d ∣ 8 * p) (hlt : d < 8 * p) :
    d ∣ 4 * p ∨ d ∣ 8 :=
  EdwardsPoint.Math.OrderPrimality.dvd_four_mul_or_dvd_eight_of_dvd_eight_mul_prime hp hdvd hlt

theorem dvd_two_mul_or_dvd_four_of_dvd_four_mul_prime {p d : Nat}
    (hp : IsPrime p) (hdvd : d ∣ 4 * p) (hlt : d < 4 * p) :
    d ∣ 2 * p ∨ d ∣ 4 :=
  EdwardsPoint.Math.OrderPrimality.dvd_two_mul_or_dvd_four_of_dvd_four_mul_prime hp hdvd hlt

theorem odd_prime_not_dvd_two_pow_mul {p m : Nat}
    (hp : IsPrime p) (hodd : p % 2 = 1) (hm0 : 0 < m) (hmp : m < p) :
    ∀ j : Nat, ¬ (p ∣ 2 ^ j * m) :=
  EdwardsPoint.Math.OrderPrimality.odd_prime_not_dvd_two_pow_mul hp hodd hm0 hmp

theorem gcd_sixteen_mul_odd_prime {p m : Nat}
    (hp : IsPrime p) (hodd : p % 2 = 1) (hm0 : 0 < m) (hmp : m < p) :
    Nat.gcd (16 * m) p = 1 :=
  EdwardsPoint.Math.OrderPrimality.gcd_sixteen_mul_odd_prime hp hodd hm0 hmp

theorem gcd_sixteen_mul_eight_mul_odd_prime {p m : Nat}
    (hp : IsPrime p) (hodd : p % 2 = 1) (hm0 : 0 < m) (hmp : m < p) :
    Nat.gcd (16 * m) (8 * p) = 8 :=
  EdwardsPoint.Math.OrderPrimality.gcd_sixteen_mul_eight_mul_odd_prime hp hodd hm0 hmp

theorem gcd_sixteen_mul_four_mul_odd_prime {p m : Nat}
    (hp : IsPrime p) (hodd : p % 2 = 1) (hm0 : 0 < m) (hmp : m < p) :
    Nat.gcd (16 * m) (4 * p) = 4 :=
  EdwardsPoint.Math.OrderPrimality.gcd_sixteen_mul_four_mul_odd_prime hp hodd hm0 hmp

end LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.OrderPrimality
