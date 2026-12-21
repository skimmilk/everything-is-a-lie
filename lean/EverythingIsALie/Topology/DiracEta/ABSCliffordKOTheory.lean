/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Topology.DiracEta.ABSCliffordMatrices
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Atiyah–Bott–Shapiro `KO`/`KU` Periodicity and Bott Stable Homotopy Groups

Builds on the concrete `Cl_{0, k}` matrix realizations and Radon–Hurwitz minimal dimensions in
`ABSCliffordMatrices` to formalize:
1. Wedderburn classification of `Cl_{0, k}` (`s_k * n_k² * dim_ℝ(D_k) = 2^k`) and volume-element
   splitting (`ω_k² = (-1)^{k(k+1)/2}`), deriving `Mhat k` and `absRestrict k : Mhat (k + 1) →+ Mhat k`
   uniquely from dimension preservation and chirality-swap symmetry.
2. Exact ABS quotient groups `absKO k := Mhat k ⧸ (absRestrict k).range` (`ℤ, ℤ₂, ℤ₂, 0, ℤ, 0, 0, 0`
   with period-8 isomorphism `absKO (k + 8) ≃+ absKO k`) and complex `absKU k` (`ℤ, 0` of period 2).
3. Bott stable homotopy groups `π_k(O)`, `π_k(Sp)` (proving `π₃(Sp) ≃+ ℤ`, `π₄(Sp) ≃+ ZMod 2`,
   `π₅(Sp) ≃+ ZMod 2`), and `π_k(U)` (proving `π₄(U) = 0`).
4. Complexification `absComplexify : absKO k →+ absKU k`, proving multiplication by `1` on `absKO 0`
   (`8D` Spin index `Â ∈ ℤ`), multiplication by `2` on `absKO 4` (Kramers doubling / Rokhlin factor
   of `2` in `4D` Spin index `Â ∈ 2ℤ`), and vanishing on `absKO 2`.
-/

namespace EverythingIsALie.Topology.ABSCliffordKOTheory

open EverythingIsALie.Topology.ABSCliffordMatrices

/-! ### 1. Wedderburn Classification, Volume-Element Splitting & Graded Grothendieck Groups -/

/-- Sign of the square of the Clifford volume element `ω_k = e₁ ⋯ e_k`: `ω_k² = (-1)^{k(k+1)/2}`. -/
def volSqSign (k : ℕ) : ℤ := (-1 : ℤ) ^ (k * (k + 1) / 2)

private lemma volSqSign_mod4 (k : ℕ) : volSqSign k = volSqSign (k % 4) := by
  unfold volSqSign
  have htri : (k * (k + 1) / 2) % 2 = ((k % 4) * (k % 4 + 1) / 2) % 2 := by
    have hk : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
    set q := k / 4; set r := k % 4
    have hmul : k * (k + 1) = 2 * (2 * (4 * q * q + 2 * q * r + q)) + r * (r + 1) := by rw [hk]; ring
    rw [hmul, Nat.mul_add_div (by decide : 0 < 2)]; omega
  have hpow (n : ℕ) : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n % 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [pow_add, pow_mul]; norm_num
  rw [hpow (k * (k + 1) / 2), htri, ← hpow]

inductive CliffordDivRing where | R | C | H deriving DecidableEq, Repr

def CliffordDivRing.realDim : CliffordDivRing → ℕ
  | .R => 1 | .C => 2 | .H => 4

def cliffordDivRing (k : ℕ) : CliffordDivRing :=
  match k % 8 with | 0 | 6 | 7 => .R | 1 | 5 => .C | _ => .H
def cliffordSplitCount (k : ℕ) : ℕ := if k % 4 = 3 then 2 else 1
def cliffordMatSize (k : ℕ) : ℕ := radonHurwitzDim k / (cliffordDivRing k).realDim

theorem cliffordSplitCount_eq_two_iff (k : ℕ) :
    cliffordSplitCount k = 2 ↔ k % 2 = 1 ∧ volSqSign k = 1 := by
  unfold cliffordSplitCount; rw [volSqSign_mod4, show k % 2 = (k % 4) % 2 by omega]
  have hmod : k % 4 < 4 := Nat.mod_lt k (by decide); set r := k % 4; interval_cases r <;> decide

theorem cliffordDivRing_C_iff (k : ℕ) :
    cliffordDivRing k = .C ↔ k % 2 = 1 ∧ volSqSign k = -1 := by
  unfold cliffordDivRing
  rw [volSqSign_mod4, show k % 4 = (k % 8) % 4 by omega, show k % 2 = (k % 8) % 2 by omega]
  have hmod : k % 8 < 8 := Nat.mod_lt k (by decide); set r := k % 8; interval_cases r <;> decide

/-- Exact Wedderburn dimension identity: `s_k * n_k² * dim_ℝ(D_k) = 2^k` and `n_k * dim_ℝ(D_k) = a_k`. -/
theorem clifford_wedderburn_dim : ∀ k,
    cliffordSplitCount k * (cliffordMatSize k) ^ 2 * (cliffordDivRing k).realDim = 2 ^ k ∧
    cliffordMatSize k * (cliffordDivRing k).realDim = radonHurwitzDim k
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => by decide
  | k + 8 => by
      obtain ⟨ih1, ih2⟩ := clifford_wedderburn_dim k
      have hD : cliffordDivRing (k + 8) = cliffordDivRing k := by simp [cliffordDivRing]
      have hS : cliffordSplitCount (k + 8) = cliffordSplitCount k := by
        unfold cliffordSplitCount; rw [show (k + 8) % 4 = k % 4 by omega]
      have hdiv : (cliffordDivRing k).realDim ∣ radonHurwitzDim k := ⟨cliffordMatSize k, by rw [← ih2, Nat.mul_comm]⟩
      have hN : cliffordMatSize (k + 8) = 16 * cliffordMatSize k := by
        unfold cliffordMatSize; rw [hD, radonHurwitzDim_add_eight, Nat.mul_div_assoc _ hdiv]
      rw [hD, hS, hN]; refine ⟨?_, ?_⟩
      · calc cliffordSplitCount k * (16 * cliffordMatSize k) ^ 2 * (cliffordDivRing k).realDim
            = 256 * (cliffordSplitCount k * (cliffordMatSize k) ^ 2 * (cliffordDivRing k).realDim) := by ring
          _ = 256 * 2 ^ k := by rw [ih1]
          _ = 2 ^ (k + 8) := by rw [pow_add, Nat.mul_comm]; norm_num
      · calc 16 * cliffordMatSize k * (cliffordDivRing k).realDim
            = 16 * (cliffordMatSize k * (cliffordDivRing k).realDim) := by ring
          _ = 16 * radonHurwitzDim k := by rw [ih2]

/-- Total real dimension of an irreducible `ℤ₂`-graded `Cl_{0, k}`-module (`2 * a_{k-1}` for `k ≥ 1`). -/
def gradedIrrepDim : ℕ → ℕ
  | 0 => 1 | k + 1 => 2 * radonHurwitzDim k

theorem gradedIrrepDim_add_eight (k : ℕ) : gradedIrrepDim (k + 8) = 16 * gradedIrrepDim k := by
  cases k with
  | zero => decide
  | succ k => simp only [gradedIrrepDim, radonHurwitzDim_add_eight]; ring

theorem gradedIrrepDim_pos (k : ℕ) : 0 < gradedIrrepDim k := by
  cases k with
  | zero => decide
  | succ k => exact Nat.mul_pos (by decide) (radonHurwitzDim_pos k)

/-- Graded splitting: `2` irreps iff `ω_k` is even and `ω_k² = +1` (equivalently `k % 4 = 0`). -/
def isSplitGraded (k : ℕ) : Bool := decide (k % 4 = 0)

theorem isSplitGraded_iff_vol (k : ℕ) :
    isSplitGraded k = true ↔ k % 2 = 0 ∧ volSqSign k = 1 := by
  unfold isSplitGraded; rw [volSqSign_mod4, show k % 2 = (k % 4) % 2 by omega]
  have hmod : k % 4 < 4 := Nat.mod_lt k (by decide); set r := k % 4; interval_cases r <;> decide

theorem isSplitGraded_add_eight (k : ℕ) : isSplitGraded (k + 8) = isSplitGraded k := by
  unfold isSplitGraded; rw [show (k + 8) % 4 = k % 4 by omega]

abbrev MhatOfBool : Bool → Type
  | true => ℤ × ℤ | false => ℤ

instance (b : Bool) : AddCommGroup (MhatOfBool b) := by cases b <;> infer_instance

/-- Grothendieck group `M̂_k` of `ℤ₂`-graded `Cl_{0, k}`-modules. -/
def Mhat (k : ℕ) : Type := MhatOfBool (isSplitGraded k)
instance (k : ℕ) : AddCommGroup (Mhat k) := inferInstanceAs (AddCommGroup (MhatOfBool (isSplitGraded k)))

def mhatCast {b₁ b₂ : Bool} (h : b₁ = b₂) : MhatOfBool b₁ ≃+ MhatOfBool b₂ := h ▸ AddEquiv.refl _

def gradedDimHomOfBool (d : ℕ) : ∀ b : Bool, MhatOfBool b →+ ℤ
  | true => { toFun := fun p => (d : ℤ) * (p.1 + p.2), map_zero' := by simp,
              map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add]; ring }
  | false => { toFun := fun a => (d : ℤ) * a, map_zero' := by simp, map_add' := fun _ _ => by ring }

def gradedDimHom (k : ℕ) : Mhat k →+ ℤ := gradedDimHomOfBool (gradedIrrepDim k) (isSplitGraded k)

/-- Restriction homomorphism `i^* : M̂_{k+1} →+ M̂_k` from dimension ratio and chirality-swap symmetry. -/
def absRestrictOfBool (m : ℕ) : ∀ (b₁ b₀ : Bool), MhatOfBool b₁ →+ MhatOfBool b₀
  | false, true  => { toFun := fun a => (a, a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  | true,  false => { toFun := fun p => p.1 + p.2, map_zero' := by simp,
                      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add]; ring }
  | false, false => { toFun := fun a => (m : ℤ) * a, map_zero' := by simp, map_add' := fun _ _ => by ring }
  | true,  true  => 0

def absRestrict (k : ℕ) : Mhat (k + 1) →+ Mhat k :=
  absRestrictOfBool (gradedIrrepDim (k + 1) / gradedIrrepDim k) (isSplitGraded (k + 1)) (isSplitGraded k)

private lemma gradedIrrepDim_ratio_add_eight (k : ℕ) :
    gradedIrrepDim (k + 9) / gradedIrrepDim (k + 8) = gradedIrrepDim (k + 1) / gradedIrrepDim k := by
  rw [gradedIrrepDim_add_eight (k + 1), gradedIrrepDim_add_eight k, Nat.mul_div_mul_left _ _ (by decide)]

private lemma gradedIrrepDim_step : ∀ k,
    (k % 4 = 0 → gradedIrrepDim (k + 1) = 2 * gradedIrrepDim k) ∧
    (k % 4 = 3 → gradedIrrepDim (k + 1) = gradedIrrepDim k) ∧
    gradedIrrepDim k ∣ gradedIrrepDim (k + 1)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => by decide
  | k + 8 => by
      obtain ⟨h0, h3, hd⟩ := gradedIrrepDim_step k
      rw [gradedIrrepDim_add_eight (k + 1), gradedIrrepDim_add_eight k]
      exact ⟨fun h => by have := h0 (by omega); omega, fun h => by have := h3 (by omega); omega,
        mul_dvd_mul_left 16 hd⟩

theorem gradedDimHom_absRestrict (k : ℕ) (x : Mhat (k + 1)) :
    gradedDimHom k (absRestrict k x) = gradedDimHom (k + 1) x := by
  obtain ⟨h0, h3, hd⟩ := gradedIrrepDim_step k
  have hdivZ : (gradedIrrepDim k : ℤ) * ((gradedIrrepDim (k + 1) / gradedIrrepDim k : ℕ) : ℤ) =
      (gradedIrrepDim (k + 1) : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hd
  revert x
  change ∀ x : MhatOfBool (isSplitGraded (k + 1)),
    gradedDimHomOfBool (gradedIrrepDim k) (isSplitGraded k)
      (absRestrictOfBool (gradedIrrepDim (k + 1) / gradedIrrepDim k)
        (isSplitGraded (k + 1)) (isSplitGraded k) x) =
    gradedDimHomOfBool (gradedIrrepDim (k + 1)) (isSplitGraded (k + 1)) x
  rcases h1 : isSplitGraded k with _ | _ <;> rcases h2 : isSplitGraded (k + 1) with _ | _ <;> intro x
  · simp only [gradedDimHomOfBool, absRestrictOfBool, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← mul_assoc, hdivZ]
  · have hk3 : k % 4 = 3 := by simp [isSplitGraded] at h1 h2; omega
    simp only [gradedDimHomOfBool, absRestrictOfBool, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h3 hk3]
  · have hk0 : k % 4 = 0 := by simpa [isSplitGraded] using h1
    simp only [gradedDimHomOfBool, absRestrictOfBool, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h0 hk0]
    push_cast; ring
  · simp [isSplitGraded] at h1 h2; omega

private lemma mhatOfBool_eq_of_dim {d : ℕ} (hd : 0 < d) :
    ∀ (b : Bool) (u v : MhatOfBool b),
      gradedDimHomOfBool d b u = gradedDimHomOfBool d b v →
      (∀ h : b = true, (mhatCast h u).1 = (mhatCast h u).2 ∧ (mhatCast h v).1 = (mhatCast h v).2) →
      u = v
  | false, u, v, hdim, _ =>
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)) hdim
  | true, u, v, hdim, hsym => by
      have hsum : u.1 + u.2 = v.1 + v.2 :=
        mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)) hdim
      obtain ⟨hu, hv⟩ := hsym rfl
      change u.1 = u.2 at hu; change v.1 = v.2 at hv
      ext <;> linarith

private lemma absRestrict_symm (k : ℕ) (h : isSplitGraded k = true) (x : Mhat (k + 1)) :
    (mhatCast h (absRestrict k x)).1 = (mhatCast h (absRestrict k x)).2 := by
  have hk0 : k % 4 = 0 := by simpa [isSplitGraded] using h
  have h1 : isSplitGraded (k + 1) = false := by simp [isSplitGraded]; omega
  revert x
  change ∀ x : MhatOfBool (isSplitGraded (k + 1)),
    (mhatCast h (absRestrictOfBool (gradedIrrepDim (k + 1) / gradedIrrepDim k)
      (isSplitGraded (k + 1)) (isSplitGraded k) x)).1 =
    (mhatCast h (absRestrictOfBool (gradedIrrepDim (k + 1) / gradedIrrepDim k)
      (isSplitGraded (k + 1)) (isSplitGraded k) x)).2
  generalize isSplitGraded k = b0 at h ⊢
  generalize isSplitGraded (k + 1) = b1 at h1 ⊢
  subst h; subst h1; intro _; rfl

/-- Uniqueness of `absRestrict k` from dimension preservation and chirality-swap symmetry. -/
theorem absRestrict_unique (k : ℕ) (f : Mhat (k + 1) →+ Mhat k)
    (hdim : ∀ x, gradedDimHom k (f x) = gradedDimHom (k + 1) x)
    (hsym : ∀ (h : isSplitGraded k = true) (x : Mhat (k + 1)),
      (mhatCast h (f x)).1 = (mhatCast h (f x)).2) :
    f = absRestrict k := by
  ext x
  exact mhatOfBool_eq_of_dim (gradedIrrepDim_pos k) (isSplitGraded k) (f x) (absRestrict k x)
    ((hdim x).trans (gradedDimHom_absRestrict k x).symm)
    fun hk => ⟨hsym hk x, absRestrict_symm k hk x⟩

/-! ### 2. ABS Quotient Groups `absKO k` & Exact Mod-8 Periodicity -/

noncomputable section

/-- Atiyah–Bott–Shapiro quotient group `KO^{-k}(pt) := M̂_k / i^*(M̂_{k+1})`. -/
def absKO (k : ℕ) : Type := Mhat k ⧸ (absRestrict k).range
instance (k : ℕ) : AddCommGroup (absKO k) := inferInstanceAs (AddCommGroup (Mhat k ⧸ (absRestrict k).range))

/-- **Period-8 Bott Isomorphism for `KO`:** `absKO (k + 8) ≃+ absKO k`. -/
def absKO_period8 (k : ℕ) : absKO (k + 8) ≃+ absKO k := by
  have h0 := isSplitGraded_add_eight k
  have h1 := isSplitGraded_add_eight (k + 1)
  have hm := gradedIrrepDim_ratio_add_eight k
  refine QuotientAddGroup.congr (absRestrict (k + 8)).range (absRestrict k).range (mhatCast h0) ?_
  ext y; simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range]
  change (∃ x, (∃ z, absRestrictOfBool (gradedIrrepDim (k + 9) / gradedIrrepDim (k + 8))
      (isSplitGraded (k + 9)) (isSplitGraded (k + 8)) z = x) ∧ mhatCast h0 x = y) ↔
    ∃ z, absRestrictOfBool (gradedIrrepDim (k + 1) / gradedIrrepDim k)
      (isSplitGraded (k + 1)) (isSplitGraded k) z = y
  rw [hm]; generalize isSplitGraded (k + 8) = b0 at h0 ⊢; generalize isSplitGraded (k + 9) = b1 at h1 ⊢
  subst h0; subst h1; simp [mhatCast]

private def diffHom : ℤ × ℤ →+ ℤ where
  toFun p := p.1 - p.2
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; ring

private def quotientDiagEquivInt : (ℤ × ℤ) ⧸ (absRestrictOfBool 2 false true).range ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq (by
    ext ⟨a, b⟩
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, absRestrictOfBool, diffHom,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq, sub_eq_zero]
    exact ⟨fun ⟨c, h1, h2⟩ => h1.symm.trans h2, fun h => ⟨b, h.symm, rfl⟩⟩)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective diffHom fun n => ⟨(n, 0), by simp [diffHom]⟩)

private def quotientTwoEquivZMod2 : ℤ ⧸ (absRestrictOfBool 2 false false).range ≃+ ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq (by
    ext a
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, absRestrictOfBool,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, by linarith⟩, fun ⟨c, hc⟩ => ⟨c, by linarith⟩⟩)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (Int.castAddHom (ZMod 2)) ZMod.intCast_surjective)

private lemma subsingleton_of_surj {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {f : H →+ G} (hf : Function.Surjective f) : Subsingleton (G ⧸ f.range) := by
  have htop : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr hf
  refine ⟨fun a b => QuotientAddGroup.induction_on a fun x => QuotientAddGroup.induction_on b fun y => ?_⟩
  rw [QuotientAddGroup.eq, htop]; trivial

def absKO_0 : absKO 0 ≃+ ℤ := quotientDiagEquivInt
def absKO_1 : absKO 1 ≃+ ZMod 2 := quotientTwoEquivZMod2
def absKO_2 : absKO 2 ≃+ ZMod 2 := quotientTwoEquivZMod2
theorem absKO_3 : Subsingleton (absKO 3) :=
  subsingleton_of_surj (f := absRestrict 3) fun (n : ℤ) => ⟨(n, 0), by change n + (0 : ℤ) = n; ring⟩
def absKO_4 : absKO 4 ≃+ ℤ := quotientDiagEquivInt
theorem absKO_5 : Subsingleton (absKO 5) :=
  subsingleton_of_surj (f := absRestrict 5) fun (n : ℤ) => ⟨n, by change (1 : ℤ) * n = n; ring⟩
theorem absKO_6 : Subsingleton (absKO 6) :=
  subsingleton_of_surj (f := absRestrict 6) fun (n : ℤ) => ⟨n, by change (1 : ℤ) * n = n; ring⟩
theorem absKO_7 : Subsingleton (absKO 7) :=
  subsingleton_of_surj (f := absRestrict 7) fun (n : ℤ) => ⟨(n, 0), by change n + (0 : ℤ) = n; ring⟩

/-! ### 3. Complex Clifford Algebras `Cl_k^ℂ` & Period-2 `KU` Periodicity -/

def gradedComplexIrrepDim (k : ℕ) : ℕ := 2 ^ ((k + 1) / 2)
def isSplitGradedC (k : ℕ) : Bool := decide (k % 2 = 0)
theorem isSplitGradedC_add_two (k : ℕ) : isSplitGradedC (k + 2) = isSplitGradedC k := by simp [isSplitGradedC]

def MhatC (k : ℕ) : Type := MhatOfBool (isSplitGradedC k)
instance (k : ℕ) : AddCommGroup (MhatC k) := inferInstanceAs (AddCommGroup (MhatOfBool (isSplitGradedC k)))
def gradedComplexDimHom (k : ℕ) : MhatC k →+ ℤ := gradedDimHomOfBool (gradedComplexIrrepDim k) (isSplitGradedC k)
def absRestrictC (k : ℕ) : MhatC (k + 1) →+ MhatC k := absRestrictOfBool 1 (isSplitGradedC (k + 1)) (isSplitGradedC k)

theorem gradedComplexDimHom_absRestrictC (k : ℕ) (x : MhatC (k + 1)) :
    gradedComplexDimHom k (absRestrictC k x) = gradedComplexDimHom (k + 1) x := by
  revert x
  change ∀ x : MhatOfBool (isSplitGradedC (k + 1)),
    gradedDimHomOfBool (gradedComplexIrrepDim k) (isSplitGradedC k)
      (absRestrictOfBool 1 (isSplitGradedC (k + 1)) (isSplitGradedC k) x) =
    gradedDimHomOfBool (gradedComplexIrrepDim (k + 1)) (isSplitGradedC (k + 1)) x
  rcases h1 : isSplitGradedC k with _ | _ <;> rcases h2 : isSplitGradedC (k + 1) with _ | _ <;> intro x
  · simp [isSplitGradedC] at h1 h2; omega
  · have hodd : (k + 1) / 2 = (k + 2) / 2 := by simp [isSplitGradedC] at h1; omega
    simp only [gradedDimHomOfBool, absRestrictOfBool, gradedComplexIrrepDim, hodd, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  · have hev : (k + 2) / 2 = (k + 1) / 2 + 1 := by simp [isSplitGradedC] at h1; omega
    simp only [gradedDimHomOfBool, absRestrictOfBool, gradedComplexIrrepDim, hev, pow_succ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    push_cast; ring
  · simp [isSplitGradedC] at h1 h2; omega

/-- Complex ABS quotient group `KU^{-k}(pt) := M̂_k^ℂ / i^*(M̂_{k+1}^ℂ)`. -/
def absKU (k : ℕ) : Type := MhatC k ⧸ (absRestrictC k).range
instance (k : ℕ) : AddCommGroup (absKU k) := inferInstanceAs (AddCommGroup (MhatC k ⧸ (absRestrictC k).range))

def absKU_period2 (k : ℕ) : absKU (k + 2) ≃+ absKU k := by
  have h0 := isSplitGradedC_add_two k; have h1 := isSplitGradedC_add_two (k + 1)
  refine QuotientAddGroup.congr (absRestrictC (k + 2)).range (absRestrictC k).range (mhatCast h0) ?_
  ext y; simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range]
  change (∃ x, (∃ z, absRestrictOfBool 1 (isSplitGradedC (k + 3)) (isSplitGradedC (k + 2)) z = x) ∧ mhatCast h0 x = y) ↔
    ∃ z, absRestrictOfBool 1 (isSplitGradedC (k + 1)) (isSplitGradedC k) z = y
  generalize isSplitGradedC (k + 2) = b0 at h0 ⊢; generalize isSplitGradedC (k + 3) = b1 at h1 ⊢
  subst h0; subst h1; simp [mhatCast]

def absKU_0 : absKU 0 ≃+ ℤ := quotientDiagEquivInt
theorem absKU_1 : Subsingleton (absKU 1) :=
  subsingleton_of_surj (f := absRestrictC 1) fun (n : ℤ) => ⟨(n, 0), by change n + (0 : ℤ) = n; ring⟩
def absKU_even : ∀ m, absKU (2 * m) ≃+ ℤ
  | 0 => absKU_0 | m + 1 => (absKU_period2 (2 * m)).trans (absKU_even m)
theorem absKU_odd : ∀ m, Subsingleton (absKU (2 * m + 1))
  | 0 => absKU_1 | m + 1 => haveI := absKU_odd m; (absKU_period2 (2 * m + 1)).toEquiv.subsingleton

/-! ### 4. Bott Stable Homotopy Groups `π_k(O)`, `π_k(Sp)`, `π_k(U)` -/

abbrev bottPiO (k : ℕ) : Type := absKO (k + 1)
abbrev bottPiSp (k : ℕ) : Type := absKO (k + 5)
abbrev bottPiU (k : ℕ) : Type := absKU (k + 1)

def bottPiO_period8 (k : ℕ) : bottPiO (k + 8) ≃+ bottPiO k := absKO_period8 (k + 1)
def bottPiSp_period8 (k : ℕ) : bottPiSp (k + 8) ≃+ bottPiSp k := absKO_period8 (k + 5)
def bottPiU_period2 (k : ℕ) : bottPiU (k + 2) ≃+ bottPiU k := absKU_period2 (k + 1)

def bottPiO_0 : bottPiO 0 ≃+ ZMod 2 := absKO_1
def bottPiO_1 : bottPiO 1 ≃+ ZMod 2 := absKO_2
theorem bottPiO_2 : Subsingleton (bottPiO 2) := absKO_3
def bottPiO_3 : bottPiO 3 ≃+ ℤ := absKO_4
theorem bottPiO_4 : Subsingleton (bottPiO 4) := absKO_5
theorem bottPiO_5 : Subsingleton (bottPiO 5) := absKO_6
theorem bottPiO_6 : Subsingleton (bottPiO 6) := absKO_7
def bottPiO_7 : bottPiO 7 ≃+ ℤ := (absKO_period8 0).trans absKO_0

theorem bottPiSp_0 : Subsingleton (bottPiSp 0) := absKO_5
theorem bottPiSp_1 : Subsingleton (bottPiSp 1) := absKO_6
theorem bottPiSp_2 : Subsingleton (bottPiSp 2) := absKO_7
/-- `π₃(Sp) ≃+ ℤ` (instanton number). -/
def bottPiSp_3 : bottPiSp 3 ≃+ ℤ := (absKO_period8 0).trans absKO_0
/-- `π₄(Sp) ≃+ ZMod 2` (Witten's 4D global `SU(2)/Sp(n)` anomaly). -/
def bottPiSp_4 : bottPiSp 4 ≃+ ZMod 2 := (absKO_period8 1).trans absKO_1
/-- `π₅(Sp) ≃+ ZMod 2` (5D/6D global `Sp(n)` anomaly). -/
def bottPiSp_5 : bottPiSp 5 ≃+ ZMod 2 := (absKO_period8 2).trans absKO_2
theorem bottPiSp_6 : Subsingleton (bottPiSp 6) := by
  have := absKO_3; exact (absKO_period8 3).toEquiv.subsingleton
def bottPiSp_7 : bottPiSp 7 ≃+ ℤ := (absKO_period8 4).trans absKO_4

theorem bottPiU_even (m : ℕ) : Subsingleton (bottPiU (2 * m)) := absKU_odd m
def bottPiU_odd (m : ℕ) : bottPiU (2 * m + 1) ≃+ ℤ := absKU_even (m + 1)
/-- `π₄(U) = 0` (no Witten `π₄` global anomaly for `U(n)` / `SU(n)`, `n ≥ 3`). -/
theorem bottPiU_4 : Subsingleton (bottPiU 4) := bottPiU_even 2

/-! ### 5. Complexification `absComplexify : absKO k →+ absKU k` (Rokhlin / Kramers Factor of 2) -/

def complexifyOfBool (r : ℕ) : ∀ (bR bC : Bool), MhatOfBool bR →+ MhatOfBool bC
  | true,  true  => { toFun := fun p => ((r : ℤ) * p.1, (r : ℤ) * p.2),
                      map_zero' := by simp, map_add' := fun _ _ => by ext <;> simp <;> ring }
  | false, true  => { toFun := fun a => (((r / 2 : ℕ) : ℤ) * a, ((r / 2 : ℕ) : ℤ) * a),
                      map_zero' := by simp, map_add' := fun _ _ => by ext <;> simp <;> ring }
  | false, false => { toFun := fun a => (r : ℤ) * a, map_zero' := by simp, map_add' := fun _ _ => by ring }
  | true,  false => 0

def complexifyMhat (k : ℕ) : Mhat k →+ MhatC k :=
  complexifyOfBool (gradedIrrepDim k / gradedComplexIrrepDim k) (isSplitGraded k) (isSplitGradedC k)

private lemma complexify_ratio_add_eight (k : ℕ) :
    gradedIrrepDim (k + 8) / gradedComplexIrrepDim (k + 8) = gradedIrrepDim k / gradedComplexIrrepDim k := by
  have hC : gradedComplexIrrepDim (k + 8) = 16 * gradedComplexIrrepDim k := by
    unfold gradedComplexIrrepDim; rw [show (k + 8 + 1) / 2 = (k + 1) / 2 + 4 by omega, pow_add]; ring
  rw [gradedIrrepDim_add_eight k, hC, Nat.mul_div_mul_left _ _ (by decide)]

private lemma complexify_ratio_val : ∀ k,
    gradedIrrepDim k / gradedComplexIrrepDim k = match k % 8 with | 0 | 1 | 7 => 1 | _ => 2
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => by decide
  | k + 8 => by rw [complexify_ratio_add_eight k, complexify_ratio_val k]; simp

private lemma gradedIrrepDim_eq_ratio_mul : ∀ k,
    gradedIrrepDim k = (gradedIrrepDim k / gradedComplexIrrepDim k) * gradedComplexIrrepDim k
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => by decide
  | k + 8 => by
      have hC : gradedComplexIrrepDim (k + 8) = 16 * gradedComplexIrrepDim k := by
        unfold gradedComplexIrrepDim; rw [show (k + 8 + 1) / 2 = (k + 1) / 2 + 4 by omega, pow_add]; ring
      rw [complexify_ratio_add_eight k, hC, gradedIrrepDim_add_eight k]
      have ih := gradedIrrepDim_eq_ratio_mul k; linarith

private lemma gradedIrrepDim_ratio_val : ∀ k,
    gradedIrrepDim (k + 1) / gradedIrrepDim k = match k % 8 with | 0 | 1 | 2 | 4 => 2 | _ => 1
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => by decide
  | k + 8 => by rw [gradedIrrepDim_ratio_add_eight k, gradedIrrepDim_ratio_val k]; simp

/-- Complexification preserves total dimension (`dim_ℂ(M ⊗_ℝ ℂ) = dim_ℝ(M)`) for every `k : ℕ`. -/
theorem gradedComplexDimHom_complexify (k : ℕ) (x : Mhat k) :
    gradedComplexDimHom k (complexifyMhat k x) = gradedDimHom k x := by
  have hr := complexify_ratio_val k
  have hdimZ : (gradedIrrepDim k : ℤ) =
      ((gradedIrrepDim k / gradedComplexIrrepDim k : ℕ) : ℤ) * (gradedComplexIrrepDim k : ℤ) := by
    exact_mod_cast gradedIrrepDim_eq_ratio_mul k
  revert x
  change ∀ x : MhatOfBool (isSplitGraded k),
    gradedDimHomOfBool (gradedComplexIrrepDim k) (isSplitGradedC k)
      (complexifyOfBool (gradedIrrepDim k / gradedComplexIrrepDim k)
        (isSplitGraded k) (isSplitGradedC k) x) =
    gradedDimHomOfBool (gradedIrrepDim k) (isSplitGraded k) x
  rcases hR : isSplitGraded k with _ | _ <;> rcases hC : isSplitGradedC k with _ | _ <;> intro x
  · simp only [gradedDimHomOfBool, complexifyOfBool, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [hdimZ]; ring
  · have hk4 : k % 4 ≠ 0 := by simpa [isSplitGraded] using hR
    have hk2 : k % 2 = 0 := by simpa [isSplitGradedC] using hC
    have hr2 : gradedIrrepDim k / gradedComplexIrrepDim k = 2 := by
      have h8 : k % 8 = 2 ∨ k % 8 = 6 := by omega
      rcases h8 with h8 | h8 <;> (rw [hr, h8]; rfl)
    simp only [gradedDimHomOfBool, complexifyOfBool, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hdimZ, hr2]; norm_num; ring
  · simp [isSplitGraded, isSplitGradedC] at hR hC; omega
  · simp only [gradedDimHomOfBool, complexifyOfBool, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [hdimZ]; ring

/-- Naturality of complexification with respect to Clifford restriction for every `k : ℕ`. -/
theorem complexifyMhat_comp_absRestrict (k : ℕ) (x : Mhat (k + 1)) :
    complexifyMhat k (absRestrict k x) = absRestrictC k (complexifyMhat (k + 1) x) := by
  have hr0 := complexify_ratio_val k; have hr1 := complexify_ratio_val (k + 1)
  have hm := gradedIrrepDim_ratio_val k; have hmod : k % 8 < 8 := Nat.mod_lt k (by decide)
  have h1 : (k + 1) % 8 = (k % 8 + 1) % 8 := by omega
  have hs0 : isSplitGraded k = decide (k % 8 % 4 = 0) := by
    unfold isSplitGraded; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
  have hs1 : isSplitGraded (k + 1) = decide ((k % 8 + 1) % 4 = 0) := by
    unfold isSplitGraded; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
  have hc0 : isSplitGradedC k = decide (k % 8 % 2 = 0) := by
    unfold isSplitGradedC; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
  have hc1 : isSplitGradedC (k + 1) = decide ((k % 8 + 1) % 2 = 0) := by
    unfold isSplitGradedC; congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
  revert x
  change ∀ x : MhatOfBool (isSplitGraded (k + 1)),
    complexifyOfBool (gradedIrrepDim k / gradedComplexIrrepDim k)
      (isSplitGraded k) (isSplitGradedC k)
      (absRestrictOfBool (gradedIrrepDim (k + 1) / gradedIrrepDim k)
        (isSplitGraded (k + 1)) (isSplitGraded k) x) =
    absRestrictOfBool 1 (isSplitGradedC (k + 1)) (isSplitGradedC k)
      (complexifyOfBool (gradedIrrepDim (k + 1) / gradedComplexIrrepDim (k + 1))
        (isSplitGraded (k + 1)) (isSplitGradedC (k + 1)) x)
  rw [hr0, hr1, hm, h1, hs0, hs1, hc0, hc1]
  set r := k % 8
  interval_cases r
  · intro (x : ℤ); change ((1 : ℤ) * x, (1 : ℤ) * x) = ((1 : ℤ) * x, (1 : ℤ) * x); rfl
  · intro (x : ℤ); change (1 : ℤ) * ((2 : ℤ) * x) = (1 : ℤ) * x + (1 : ℤ) * x; ring
  · intro (x : ℤ); change ((1 : ℤ) * ((2 : ℤ) * x), (1 : ℤ) * ((2 : ℤ) * x)) = ((2 : ℤ) * x, (2 : ℤ) * x); ext <;> ring
  · intro (x : ℤ × ℤ); change (2 : ℤ) * (x.1 + x.2) = (2 : ℤ) * x.1 + (2 : ℤ) * x.2; ring
  · intro (x : ℤ); change ((2 : ℤ) * x, (2 : ℤ) * x) = ((2 : ℤ) * x, (2 : ℤ) * x); rfl
  · intro (x : ℤ); change (2 : ℤ) * ((1 : ℤ) * x) = (1 : ℤ) * x + (1 : ℤ) * x; ring
  · intro (x : ℤ); change ((1 : ℤ) * ((1 : ℤ) * x), (1 : ℤ) * ((1 : ℤ) * x)) = ((1 : ℤ) * x, (1 : ℤ) * x); ext <;> ring
  · intro (x : ℤ × ℤ); change (1 : ℤ) * (x.1 + x.2) = (1 : ℤ) * x.1 + (1 : ℤ) * x.2; ring

/-- Complexification homomorphism `c : KO^{-k}(pt) →+ KU^{-k}(pt)` induced on ABS quotients. -/
def absComplexify (k : ℕ) : absKO k →+ absKU k :=
  QuotientAddGroup.map (absRestrict k).range (absRestrictC k).range (complexifyMhat k) (by
    rintro _ ⟨x, rfl⟩; exact ⟨complexifyMhat (k + 1) x, (complexifyMhat_comp_absRestrict k x).symm⟩)

/-- On `KO^0(pt) ≃ ℤ`, complexification is multiplication by `1` (`Â ∈ ℤ` in 8D). -/
theorem absComplexify_0_eq_mul_one (x : absKO 0) : absKU_0 (absComplexify 0 x) = absKO_0 x := by
  refine QuotientAddGroup.induction_on x fun p => ?_; change (1 : ℤ) * p.1 - (1 : ℤ) * p.2 = p.1 - p.2; ring

/-- On `KO^{-4}(pt) ≃ ℤ`, complexification is multiplication by `2`
(Kramers doubling / Rokhlin factor of `2` in 4D Spin Dirac index `Â ∈ 2ℤ`). -/
theorem absComplexify_4_eq_mul_two (x : absKO 4) : absKU_even 2 (absComplexify 4 x) = 2 * absKO_4 x := by
  refine QuotientAddGroup.induction_on x fun p => ?_; change (2 : ℤ) * p.1 - (2 : ℤ) * p.2 = 2 * (p.1 - p.2); ring

/-- On `KO^{-2}(pt) ≃ ZMod 2`, complexification into `KU^{-2}(pt) ≃ ℤ` vanishes identically. -/
theorem absComplexify_2_eq_zero (x : absKO 2) : absComplexify 2 x = 0 := by
  refine QuotientAddGroup.induction_on x fun (a : ℤ) => ?_
  change QuotientAddGroup.mk (s := (absRestrictC 2).range) (complexifyMhat 2 a) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨a, by change (a, a) = ((1 : ℤ) * a, (1 : ℤ) * a); ext <;> ring⟩

/-! ### 6. Master Theorem & Non-Triviality Sanity Checks -/

theorem abs_clifford_ko_bott_master :
    (Fintype.card Cl16Idx = 16 ∧ cl08Vol * cl08Vol = 1 ∧
      ∀ j : Fin 8, cl08Vol * cl08Gen j + cl08Gen j * cl08Vol = 0) ∧
    (∀ k, Fintype.card (cliffordRepSpace k) = radonHurwitzDim k ∧
      radonHurwitzDim (k + 8) = 16 * radonHurwitzDim k ∧
      cliffordSplitCount k * (cliffordMatSize k) ^ 2 * (cliffordDivRing k).realDim = 2 ^ k) ∧
    (Nonempty (absKO 0 ≃+ ℤ) ∧ Nonempty (absKO 1 ≃+ ZMod 2) ∧ Nonempty (absKO 2 ≃+ ZMod 2) ∧
      Subsingleton (absKO 3) ∧ Nonempty (absKO 4 ≃+ ℤ) ∧ Subsingleton (absKO 5) ∧
      Subsingleton (absKO 6) ∧ Subsingleton (absKO 7) ∧
      ∀ k, Nonempty (absKO (k + 8) ≃+ absKO k)) ∧
    (∀ m, Nonempty (absKU (2 * m) ≃+ ℤ) ∧ Subsingleton (absKU (2 * m + 1))) ∧
    (Nonempty (bottPiSp 3 ≃+ ℤ) ∧ Nonempty (bottPiSp 4 ≃+ ZMod 2) ∧
      Nonempty (bottPiSp 5 ≃+ ZMod 2) ∧ Subsingleton (bottPiU 4)) ∧
    ((∀ x, absKU_0 (absComplexify 0 x) = absKO_0 x) ∧
      (∀ x, absKU_even 2 (absComplexify 4 x) = 2 * absKO_4 x) ∧
      (∀ x, absComplexify 2 x = 0)) ∧
    (absKO_1.symm (1 : ZMod 2) ≠ 0 ∧ bottPiSp_4.symm (1 : ZMod 2) ≠ 0 ∧
      absKU_even 2 (absComplexify 4 (absKO_4.symm 1)) = 2) := by
  refine ⟨⟨by decide, cl08GradedRep.chirality_sq, cl08GradedRep.chirality_anticomm⟩,
    fun k => ⟨card_cliffordRepSpace k, radonHurwitzDim_add_eight k, (clifford_wedderburn_dim k).1⟩,
    ⟨⟨absKO_0⟩, ⟨absKO_1⟩, ⟨absKO_2⟩, absKO_3, ⟨absKO_4⟩, absKO_5, absKO_6, absKO_7, fun k => ⟨absKO_period8 k⟩⟩,
    fun m => ⟨⟨absKU_even m⟩, absKU_odd m⟩,
    ⟨⟨bottPiSp_3⟩, ⟨bottPiSp_4⟩, ⟨bottPiSp_5⟩, bottPiU_4⟩,
    ⟨absComplexify_0_eq_mul_one, absComplexify_4_eq_mul_two, absComplexify_2_eq_zero⟩,
    ⟨fun h => by have := congrArg absKO_1 h; simp at this,
     fun h => by have := congrArg bottPiSp_4 h; simp at this,
     by rw [absComplexify_4_eq_mul_two, AddEquiv.apply_symm_apply]; norm_num⟩⟩

end

end EverythingIsALie.Topology.ABSCliffordKOTheory
