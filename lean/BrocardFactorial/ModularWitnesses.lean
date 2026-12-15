/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-/
module

public import BrocardFactorial.Core
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Target 4 — Modular Prime-Witness Soundness and Quadratic-Residue Cardinality

Proves `target4_modular_witness_soundness_and_qr_card` unconditionally from Mathlib:
- Section 7.1: soundness of `IsSquareModWitness p B` (`B ≠ m²`);
- Section 7.1 Eq. (7.2): exact QR bitset cardinality `|Q_p| = (p + 1) / 2` and equivalence
  with integer quadratic residues modulo every odd prime `p`;
- Section 7.1 Eq. (7.1): soundness of `IsOddPowerModWitness p ℓ B` (`B ≠ m^ℓ` via Fermat's
  little theorem in `ZMod p`);
- Section 5: power reduction of `m^k` (`m ≥ 2, k ≥ 2`) to a square `u²` or odd prime power `u^ℓ`.
-/

namespace BrocardFactorial

open scoped BigOperators

private lemma square_witness_sound (p : ℕ) (B : ℤ) (hw : IsSquareModWitness p B) :
    ∀ m : ℤ, B ≠ m ^ 2 := by
  intro m hm
  exact hw.2.2 m (by rw [hm])

private lemma qr_card_and_equiv (p : ℕ) (hp : Nat.Prime p) (hodd : Odd p) :
    ((Finset.range ((p - 1) / 2 + 1)).image (fun x => (x ^ 2) % p)).card = (p + 1) / 2 ∧
    (∀ B : ℤ, (∃ x : ℤ, (x ^ 2 : ℤ) % (p : ℤ) = B % (p : ℤ)) ↔
      IsQuadResidueMod p (Int.toNat (B % (p : ℤ)))) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  constructor
  · have hinj : Set.InjOn (fun x : ℕ => (x ^ 2) % p) (Finset.range ((p - 1) / 2 + 1)) := by
      intro x hx y hy hxy
      have hx' : x ≤ (p - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hy' : y ≤ (p - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
      have hmod : ((x : ZMod p) ^ 2) = ((y : ZMod p) ^ 2) := by
        rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
        exact hxy
      have hfac : ((x : ZMod p) - (y : ZMod p)) * ((x : ZMod p) + (y : ZMod p)) = 0 := by
        linear_combination hmod
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · have hxy_eq : (x : ZMod p) = (y : ZMod p) := sub_eq_zero.mp hsub
        have hmod_eq : x % p = y % p := (ZMod.natCast_eq_natCast_iff x y p).mp hxy_eq
        have hxp : x < p := by have := hp.two_le; omega
        have hyp : y < p := by have := hp.two_le; omega
        rwa [Nat.mod_eq_of_lt hxp, Nat.mod_eq_of_lt hyp] at hmod_eq
      · have hsum0 : ((x + y : ℕ) : ZMod p) = 0 := by push_cast; exact hadd
        have hdvd : p ∣ x + y := (ZMod.natCast_eq_zero_iff (x + y) p).mp hsum0
        have hlt : x + y < p := by
          obtain ⟨k, rfl⟩ := hodd
          omega
        have h0 : x + y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    obtain ⟨k, rfl⟩ := hodd
    omega
  · intro B
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hB_nn : 0 ≤ B % (p : ℤ) := Int.emod_nonneg B (ne_of_gt hp_pos)
    have hB_lt : B % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos B hp_pos
    set b : ℕ := Int.toNat (B % (p : ℤ))
    have hb_cast : (b : ℤ) = B % (p : ℤ) := Int.toNat_of_nonneg hB_nn
    have hb_lt : b < p := by omega
    constructor
    · rintro ⟨x, hx⟩
      set r : ℕ := Int.toNat (x % (p : ℤ))
      have hr_cast : (r : ℤ) = x % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt hp_pos))
      have hr_lt : r < p := by
        have := Int.emod_lt_of_pos x hp_pos
        have := Int.emod_nonneg x (ne_of_gt hp_pos)
        omega
      have hr_sq : (r ^ 2) % p = b % p := by
        have h1 : ((r ^ 2 % p : ℕ) : ℤ) = (x ^ 2 : ℤ) % (p : ℤ) := by
          rw [sq, sq, Int.mul_emod, ← hr_cast]
          norm_cast
        have h2 : ((r ^ 2 % p : ℕ) : ℤ) = (b : ℤ) := by rw [h1, hx, ← hb_cast]
        have h3 : r ^ 2 % p = b := by exact_mod_cast h2
        rw [h3, Nat.mod_eq_of_lt hb_lt]
      by_cases hhalf : r ≤ (p - 1) / 2
      · exact ⟨r, hhalf, hr_sq⟩
      · refine ⟨p - r, ?_, ?_⟩
        · obtain ⟨k, rfl⟩ := hodd; omega
        · have heq : ((p - r : ℕ) : ZMod p) ^ 2 = (r : ZMod p) ^ 2 := by
            have hpr : ((p - r : ℕ) : ZMod p) = -(r : ZMod p) := by
              rw [Nat.cast_sub (le_of_lt hr_lt), ZMod.natCast_self, zero_sub]
            rw [hpr, neg_sq]
          have hmod : (p - r) ^ 2 % p = r ^ 2 % p := by
            rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff] at heq
            exact heq
          rw [hmod, hr_sq]
    · rintro ⟨x, _, hx⟩
      refine ⟨(x : ℤ), ?_⟩
      rw [Nat.mod_eq_of_lt hb_lt] at hx
      rw [← hb_cast, ← hx]
      norm_cast

private lemma odd_power_witness_sound (p ℓ : ℕ) (B : ℤ) (hw : IsOddPowerModWitness p ℓ B) :
    ∀ m : ℤ, B ≠ m ^ ℓ := by
  rcases hw with ⟨hp, _, hℓ1, hdvd, hBnz, hpow_ne⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro m hm
  have hB_zmod_ne : (B : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ B := (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h0
    exact hBnz (Int.emod_eq_zero_of_dvd hd)
  have hm_zmod_ne : (m : ZMod p) ≠ 0 := by
    intro h0
    apply hB_zmod_ne
    rw [hm, Int.cast_pow, h0, zero_pow (by omega)]
  have hfermat : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hm_zmod_ne
  have hB_pow : (B : ZMod p) ^ ((p - 1) / ℓ) = 1 := by
    rw [hm, Int.cast_pow, ← pow_mul, Nat.mul_div_cancel' hdvd, hfermat]
  have hcongr : (B ^ ((p - 1) / ℓ)) % (p : ℤ) = (1 : ℤ) % (p : ℤ) := by
    have hcast : ((B ^ ((p - 1) / ℓ) : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by
      simpa [Int.cast_pow] using hB_pow
    exact (ZMod.intCast_eq_intCast_iff _ _ p).mp hcast
  have h1mod : (1 : ℤ) % (p : ℤ) = 1 := Int.emod_eq_of_lt zero_le_one (by have := hp.two_le; omega)
  rw [h1mod] at hcongr
  exact hpow_ne hcongr

private lemma power_reduction_to_sq_or_odd_prime (B : ℤ) (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hB : B = (m : ℤ) ^ k) :
    (∃ u : ℕ, 2 ≤ u ∧ B = (u : ℤ) ^ 2) ∨
    (∃ ℓ u : ℕ, Nat.Prime ℓ ∧ Odd ℓ ∧ 2 ≤ u ∧ B = (u : ℤ) ^ ℓ) := by
  by_cases hev : Even k
  · left
    obtain ⟨q, hq⟩ := hev
    have hq1 : 1 ≤ q := by omega
    refine ⟨m ^ q, ?_, ?_⟩
    · exact le_trans hm (Nat.le_self_pow (by omega) m)
    · rw [hB, hq, ← two_mul, mul_comm 2 q, pow_mul, Nat.cast_pow]
  · right
    have hk_odd : Odd k := Nat.not_even_iff_odd.mp hev
    set ℓ := k.minFac
    have hℓ_prime : Nat.Prime ℓ := Nat.minFac_prime (by omega)
    have hℓ_dvd : ℓ ∣ k := Nat.minFac_dvd k
    have hℓ_odd : Odd ℓ := by
      by_contra hnot
      have h2 : 2 ∣ ℓ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
      exact hev (even_iff_two_dvd.mpr (dvd_trans h2 hℓ_dvd))
    set q := k / ℓ
    have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hℓ_dvd) hℓ_prime.pos
    refine ⟨ℓ, m ^ q, hℓ_prime, hℓ_odd, ?_, ?_⟩
    · exact le_trans hm (Nat.le_self_pow (by omega) m)
    · rw [hB, Nat.cast_pow, ← pow_mul, Nat.div_mul_cancel hℓ_dvd]

/-- **Target 4 (Section 7.1 Eqs. (7.1)–(7.2) — Unconditional).** -/
public theorem target4_modular_witness_soundness_and_qr_card :
    (∀ (p : ℕ) (B : ℤ), IsSquareModWitness p B → ∀ m : ℤ, B ≠ m ^ 2) ∧
    (∀ (p : ℕ), Nat.Prime p → Odd p →
      ((Finset.range ((p - 1) / 2 + 1)).image (fun x => (x ^ 2) % p)).card = (p + 1) / 2 ∧
      (∀ B : ℤ, (∃ x : ℤ, (x ^ 2 : ℤ) % (p : ℤ) = B % (p : ℤ)) ↔
        IsQuadResidueMod p (Int.toNat (B % (p : ℤ))))) ∧
    (∀ (p ℓ : ℕ) (B : ℤ), IsOddPowerModWitness p ℓ B → ∀ m : ℤ, B ≠ m ^ ℓ) ∧
    (∀ (B : ℤ) (m k : ℕ), 2 ≤ m → 2 ≤ k → B = (m : ℤ) ^ k →
      (∃ u : ℕ, 2 ≤ u ∧ B = (u : ℤ) ^ 2) ∨
      (∃ ℓ u : ℕ, Nat.Prime ℓ ∧ Odd ℓ ∧ 2 ≤ u ∧ B = (u : ℤ) ^ ℓ)) :=
  ⟨square_witness_sound,
   qr_card_and_equiv,
   odd_power_witness_sound,
   power_reduction_to_sq_or_odd_prime⟩

end BrocardFactorial
