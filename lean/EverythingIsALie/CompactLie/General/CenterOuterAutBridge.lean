/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.General.GroupCharacters
import EverythingIsALie.CompactLie.Classical.Spin6SU4
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.TwistedTwoGroup

/-!
# Compact Lie Group Centers, Outer Automorphisms, and Twisted 2-Group Bridges

Classifies the centers of compact `SU(N)` (`N ≥ 1`) and `Spin(4) = SU(2) × SU(2)`, constructs their
outer automorphisms (charge conjugation on `SU(N)` for `N ≥ 3`, and factor parity swap on
`SU(2) × SU(2)`), proves exact sharpness of `N ≥ 3` via the inner realization of charge conjugation
on `SU(2)`, and bridges the induced center actions to twisted Postnikov cohomology
(`TwistedTwoGroup.lean`).
-/

namespace EverythingIsALie.CompactLie.CenterOuterAut
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.GeneralizedSymmetries

open scoped Matrix
open EverythingIsALie.Lie EverythingIsALie.Gauge

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev s₂ : C₂ := Multiplicative.ofAdd (1 : ZMod 2)

private lemma z2_cases (g : C₂) : g = 1 ∨ g = s₂ := by
  change g.toAdd = 0 ∨ g.toAdd = 1; generalize g.toAdd = z
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
private lemma z2_gen_sq : s₂ * s₂ = 1 := by decide
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma zmod2_eq_of_add_eq_zero (a b : ZMod 2) (h : b + a = 0) : a = b := by
  revert a b h; decide

/-! ### 1. Generic Center Restriction and Involutive Automorphism Actions -/

/-- Every inner automorphism fixes every element of the center. -/
theorem innerAut_eq_on_center {G : Type*} [Group G] (g : G) {z : G}
    (hz : z ∈ Subgroup.center G) : MulAut.conj g z = z := by
  rw [MulAut.conj_apply, Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]

/-- Restriction of a group automorphism to the center of the group. -/
def centerRestrictAut {G : Type*} [Group G] (φ : MulAut G) : MulAut (Subgroup.center G) where
  toFun z := ⟨φ z.1, Subgroup.mem_center_iff.mpr fun y => by
    simpa [map_mul] using congrArg φ (Subgroup.mem_center_iff.mp z.2 (φ.symm y))⟩
  invFun z := ⟨φ.symm z.1, Subgroup.mem_center_iff.mpr fun y => by
    simpa [map_mul] using congrArg φ.symm (Subgroup.mem_center_iff.mp z.2 (φ y))⟩
  left_inv z := Subtype.ext (φ.symm_apply_apply z.1)
  right_inv z := Subtype.ext (φ.apply_symm_apply z.1)
  map_mul' _ _ := Subtype.ext (map_mul φ _ _)
/-- Transport an automorphism of `Z(G)` along `e : Z(G) ≃* Multiplicative A` to an `AddAut A`. -/
def centerAddAut {G A : Type*} [Group G] [AddCommGroup A] (φ : MulAut G)
    (e : Subgroup.center G ≃* Multiplicative A) : AddAut A where
  toFun a := (e (centerRestrictAut φ (e.symm (Multiplicative.ofAdd a)))).toAdd
  invFun a := (e (centerRestrictAut φ.symm (e.symm (Multiplicative.ofAdd a)))).toAdd
  left_inv a := by simp [centerRestrictAut]
  right_inv a := by simp [centerRestrictAut]
  map_add' a b := by
    change (e (centerRestrictAut φ (e.symm (Multiplicative.ofAdd a * Multiplicative.ofAdd b)))).toAdd = _
    simp [map_mul]
/-- The `ℤ₂` `CoefficientAction` on `A` induced by an involutive automorphism of `G` via `e`. -/
def involutiveAutCenterAction {G A : Type*} [Group G] [AddCommGroup A]
    (φ : MulAut G) (hφ : ∀ x, φ (φ x) = x)
    (e : Subgroup.center G ≃* Multiplicative A) : CoefficientAction C₂ A where
  toFun g := Multiplicative.ofAdd (if g = 1 then 0 else centerAddAut φ e)
  map_one' := by simp
  map_mul' g h := by
    rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;> simp [z2_gen_sq]
    change (0 : AddAut A) = centerAddAut φ e + centerAddAut φ e
    ext a; simp only [AddAut.add_apply]
    change a = (e (centerRestrictAut φ (e.symm (e (centerRestrictAut φ
      (e.symm (Multiplicative.ofAdd a))))))).toAdd
    rw [MulEquiv.symm_apply_apply,
      show centerRestrictAut φ (centerRestrictAut φ (e.symm (Multiplicative.ofAdd a))) =
        e.symm (Multiplicative.ofAdd a) from Subtype.ext (hφ _), MulEquiv.apply_symm_apply]; rfl

/-! ### 2. Exact Center Classification `Z(SU(N)) ≃* Multiplicative (ZMod N)` -/

/-- The `N`-th root of unity `exp(2π i k / N)` associated to `k : ZMod N`. -/
noncomputable def suRoot (N : ℕ) (k : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ))

private lemma suRoot_zero (N : ℕ) : suRoot N 0 = 1 := by simp [suRoot]
private lemma suRoot_mul_star (N : ℕ) (k : ZMod N) : suRoot N k * star (suRoot N k) = 1 := by
  have hst : star (suRoot N k) = Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ))) := by
    rw [suRoot, Complex.star_def, ← Complex.exp_conj]; congr 1
    simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
  rw [hst, suRoot, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
private lemma suRoot_add (N : ℕ) [NeZero N] (a b : ZMod N) :
    suRoot N (a + b) = suRoot N a * suRoot N b := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdivC : ((a.val : ℂ) + (b.val : ℂ)) =
      ((a + b).val : ℂ) + (N : ℂ) * (((a.val + b.val) / N : ℕ) : ℂ) := by
    exact_mod_cast (show ((a + b).val : ℕ) + N * ((a.val + b.val) / N) = a.val + b.val by
      rw [ZMod.val_add]; exact Nat.mod_add_div _ N).symm
  rw [suRoot, suRoot, suRoot, ← Complex.exp_add,
    show 2 * Real.pi * Complex.I * (a.val : ℂ) / (N : ℂ) +
        2 * Real.pi * Complex.I * (b.val : ℂ) / (N : ℂ) =
      2 * Real.pi * Complex.I * ((a + b).val : ℂ) / (N : ℂ) +
        (((a.val + b.val) / N : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by
      rw [← add_div, ← mul_add, hdivC]; field_simp [hN],
    Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
private lemma suRoot_pow (N : ℕ) [NeZero N] (k : ZMod N) : suRoot N k ^ N = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [suRoot, ← Complex.exp_nat_mul,
    show (N : ℂ) * (2 * Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ)) =
      (k.val : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN],
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
private lemma star_suRoot (N : ℕ) [NeZero N] (k : ZMod N) : star (suRoot N k) = suRoot N (-k) :=
  mul_left_cancel₀ (Complex.exp_ne_zero _) (by
    change suRoot N k * star (suRoot N k) = suRoot N k * suRoot N (-k)
    rw [suRoot_mul_star, ← suRoot_add, add_neg_cancel, suRoot_zero])

/-- Central embedding `Multiplicative (ZMod N) →* SU(N)` sending `k ↦ exp(2π i k / N) • I_N`. -/
noncomputable def suCenterHom (N : ℕ) [NeZero N] : Multiplicative (ZMod N) →* CompactSU N where
  toFun x := ⟨suRoot N x.toAdd • (1 : Mat N),
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by
        rw [star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          smul_smul, suRoot_mul_star, one_smul]),
      by change (suRoot N x.toAdd • (1 : Mat N)).det = 1
         rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, suRoot_pow]⟩⟩
  map_one' := Subtype.ext (by change suRoot N 0 • (1 : Mat N) = 1; rw [suRoot_zero, one_smul])
  map_mul' x y := Subtype.ext (by
    change suRoot N (x.toAdd + y.toAdd) • (1 : Mat N) =
      (suRoot N x.toAdd • (1 : Mat N)) * (suRoot N y.toAdd • (1 : Mat N))
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, suRoot_add])
theorem suCenterHom_mem_center (N : ℕ) [NeZero N] (x : Multiplicative (ZMod N)) :
    suCenterHom N x ∈ Subgroup.center (CompactSU N) :=
  Subgroup.mem_center_iff.mpr fun U => Subtype.ext (by
    change U.1 * (suRoot N x.toAdd • (1 : Mat N)) = (suRoot N x.toAdd • (1 : Mat N)) * U.1; simp)
theorem suCenterHom_injective (N : ℕ) [NeZero N] : Function.Injective (suCenterHom N) := by
  intro x y hxy; have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (show suRoot N x.toAdd = suRoot N y.toAdd by
    simpa [suCenterHom, Matrix.one_apply] using
      congrFun (congrFun (congrArg Subtype.val hxy) ⟨0, NeZero.pos N⟩) ⟨0, NeZero.pos N⟩)
  have hm' : (x.toAdd.val : ℂ) = (y.toAdd.val : ℂ) + (m : ℂ) * (N : ℂ) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    have hmul := congrArg (fun z => z * (N : ℂ)) hm
    rw [add_mul, div_mul_cancel₀ _ hN, div_mul_cancel₀ _ hN] at hmul; linear_combination hmul
  have hmZ : (x.toAdd.val : ℤ) = (y.toAdd.val : ℤ) + m * (N : ℤ) := by
    have hre := congrArg Complex.re hm'
    simp only [Complex.natCast_re, Complex.add_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero] at hre; exact_mod_cast hre
  have hm0 : m = 0 := by
    have := Int.ofNat_lt.mpr (ZMod.val_lt x.toAdd); have := Int.ofNat_lt.mpr (ZMod.val_lt y.toAdd)
    nlinarith
  subst hm0
  exact Multiplicative.toAdd.injective (ZMod.val_injective N (Int.ofNat.inj (by simpa using hmZ)))

private lemma diag_mul_star_eq_one {N : ℕ} (d : Fin N → ℂ) (hu : ∀ i, d i * star (d i) = 1) :
    Matrix.diagonal d * star (Matrix.diagonal d) = 1 := by
  have hst : star (Matrix.diagonal d) = Matrix.diagonal (fun i => star (d i)) := by
    ext r c; by_cases hrc : r = c
    · subst hrc; simp
    · simp [Matrix.star_apply, Matrix.diagonal_apply_ne _ hrc, Matrix.diagonal_apply_ne _ (Ne.symm hrc)]
  rw [hst, Matrix.diagonal_mul_diagonal]; ext r c; by_cases hrc : r = c
  · subst hrc; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; exact hu r
  · simp [Matrix.diagonal_apply_ne _ hrc, Matrix.one_apply_ne hrc]
private def diagTestSU {N : ℕ} (a b : Fin N) (hab : a ≠ b) : CompactSU N :=
  ⟨Matrix.diagonal (fun k => if k = a then Complex.I else if k = b then -Complex.I else 1),
    ⟨Matrix.mem_unitaryGroup_iff.mpr (diag_mul_star_eq_one _ fun k => by
        by_cases ha : k = a
        · subst ha; simp [Complex.conj_I, Complex.I_mul_I]
        · by_cases hb : k = b
          · subst hb; simp [ha, Complex.conj_I, Complex.I_mul_I]
          · simp [ha, hb]),
      by change (Matrix.diagonal _).det = 1
         rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
           ← Finset.mul_prod_erase (Finset.univ.erase b) _
             (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
           Finset.prod_eq_one fun k hk => by
             simp [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1],
           mul_one]; simp [hab.symm, Complex.I_mul_I]⟩⟩
private def rotBlockMat {N : ℕ} (a b : Fin N) : Mat N :=
  (Matrix.diagonal (fun k : Fin N => if k = a then (-1 : ℂ) else 1)).submatrix id (Equiv.swap a b)
private def rotBlockSU {N : ℕ} (a b : Fin N) (hab : a ≠ b) : CompactSU N :=
  ⟨rotBlockMat a b, by
    let D : Mat N := Matrix.diagonal (fun k : Fin N => if k = a then (-1 : ℂ) else 1)
    let P : Mat N := (1 : Mat N).submatrix id (Equiv.swap a b)
    have hfac : rotBlockMat a b = D * P := by
      ext r c; simp [rotBlockMat, D, P, Matrix.mul_apply, Matrix.one_apply]
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · have hD : D * star D = 1 := diag_mul_star_eq_one _ fun k => by by_cases ha : k = a <;> simp [ha]
      have hP : P * star P = 1 := by
        ext r c; simp only [P, Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply, id_eq,
          Matrix.one_apply]
        rw [Finset.sum_eq_single (Equiv.swap a b r)
          (fun k _ hk => by simp [show r ≠ Equiv.swap a b k from fun h => hk ((Equiv.swap a b).injective (by simp [h]))])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [Equiv.swap_apply_self, eq_comm]
      rw [hfac, star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P, hP, Matrix.one_mul, hD]
    · change (rotBlockMat a b).det = 1; rw [hfac, Matrix.det_mul]
      have hdetD : D.det = -1 := by
        rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
          Finset.prod_eq_one (fun k hk => if_neg (Finset.mem_erase.mp hk).1), mul_one]; simp
      have hdetP : P.det = -1 := by
        rw [show P = (1 : Mat N).submatrix (Equiv.swap a b) id from by
          ext r c; simp only [P, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
          by_cases h : r = Equiv.swap a b c
          · rw [if_pos h, if_pos (by rw [h, Equiv.swap_apply_self])]
          · rw [if_neg h, if_neg (fun h' => h (by rw [← h', Equiv.swap_apply_self]))],
          Matrix.det_permute, Matrix.det_one, mul_one, Equiv.Perm.sign_swap hab]; simp
      rw [hdetD, hdetP]; norm_num⟩

private lemma exists_suRoot_of_pow_eq_one {N : ℕ} [NeZero N] {c : ℂ} (hc : c ^ N = 1) :
    ∃ k : ZMod N, suRoot N k = c := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hnorm : ‖c‖ = 1 :=
    (pow_left_inj₀ (norm_nonneg c) zero_le_one (NeZero.ne N)).mp (by rw [← norm_pow, hc, norm_one, one_pow])
  have hexp : Complex.exp ((c.arg : ℂ) * Complex.I) = c := by
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I c
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp
    (show Complex.exp ((N : ℂ) * ((c.arg : ℂ) * Complex.I)) = 1 by rw [Complex.exp_nat_mul, hexp, hc])
  obtain ⟨q, hq⟩ : (N : ℤ) ∣ (((m : ZMod N).val : ℤ) - m) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub m ((m : ZMod N).val : ℤ) N).mp (by simp)
  refine ⟨(m : ZMod N), ?_⟩; rw [← hexp, suRoot, Complex.exp_eq_exp_iff_exists_int]; refine ⟨q, ?_⟩
  have harg : (c.arg : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) / (N : ℂ) :=
    mul_left_cancel₀ hN (by rw [hm, mul_div_cancel₀ _ hN])
  have hqC : ((m : ZMod N).val : ℂ) = (m : ℂ) + (N : ℂ) * (q : ℂ) := by
    exact_mod_cast (sub_eq_iff_eq_add'.mp hq)
  rw [harg, hqC]; field_simp [hN]

/-- Exact characterization: `U ∈ Z(SU(N))` if and only if `U ∈ range (suCenterHom N)`. -/
theorem mem_center_compactSU_iff (N : ℕ) [NeZero N] (U : CompactSU N) :
    U ∈ Subgroup.center (CompactSU N) ↔ U ∈ Set.range (suCenterHom N) := by
  constructor
  · intro hU
    have hcomm : ∀ V : CompactSU N, V.1 * U.1 = U.1 * V.1 := fun V =>
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hU V)
    have hoff : ∀ i j : Fin N, i ≠ j → U.1 i j = 0 := fun i j hij => by
      have h := congrFun (congrFun (hcomm (diagTestSU i j hij)) i) j
      simp only [diagTestSU, Matrix.diagonal_mul, Matrix.mul_diagonal, hij.symm, ↓reduceIte] at h
      exact (mul_eq_zero.mp (show (2 : ℂ) * Complex.I * U.1 i j = 0 by linear_combination h)).resolve_left
        (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have hdiag : ∀ i j : Fin N, U.1 i i = U.1 j j := fun i j => by
      by_cases hij : i = j
      · subst hij; rfl
      · have h : (rotBlockMat i j * U.1) i j = (U.1 * rotBlockMat i j) i j :=
          congrFun (congrFun (hcomm (rotBlockSU i j hij)) i) j
        rw [Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hkj => by rw [hoff k j hkj, mul_zero])
            (fun hm => absurd (Finset.mem_univ j) hm),
          Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hki => by rw [hoff i k hki.symm, zero_mul])
            (fun hm => absurd (Finset.mem_univ i) hm)] at h
        simp only [rotBlockMat, Matrix.submatrix_apply, id_eq, Equiv.swap_apply_right,
          Matrix.diagonal_apply_eq, ↓reduceIte, neg_one_mul, mul_neg_one] at h
        exact neg_inj.mp h.symm
    let i₀ : Fin N := ⟨0, NeZero.pos N⟩
    have hUscalar : U.1 = U.1 i₀ i₀ • (1 : Mat N) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [hdiag i i₀]
      · simp [hoff i j hij, hij]
    have hc_pow : U.1 i₀ i₀ ^ N = 1 := by
      have hdet : U.1.det = 1 := U.2.2
      rwa [hUscalar, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
    obtain ⟨k, hk⟩ := exists_suRoot_of_pow_eq_one hc_pow
    exact ⟨Multiplicative.ofAdd k, Subtype.ext (by change suRoot N k • (1 : Mat N) = U.1; rw [hk, ← hUscalar])⟩
  · rintro ⟨x, rfl⟩; exact suCenterHom_mem_center N x
/-- Explicit group isomorphism `Z(SU(N)) ≃* Multiplicative (ZMod N)` for every `N ≥ 1`. -/
noncomputable def compactSUCenterEquiv (N : ℕ) [NeZero N] :
    Subgroup.center (CompactSU N) ≃* Multiplicative (ZMod N) :=
  (MulEquiv.ofBijective
    ((suCenterHom N).codRestrict (Subgroup.center (CompactSU N)) (suCenterHom_mem_center N))
    ⟨fun _ _ h => suCenterHom_injective N (congrArg Subtype.val h),
     fun ⟨U, hU⟩ => by
       obtain ⟨x, hx⟩ := (mem_center_compactSU_iff N U).mp hU; exact ⟨x, Subtype.ext hx⟩⟩).symm
theorem compactSUCenterEquiv_suCenterHom (N : ℕ) [NeZero N] (x : Multiplicative (ZMod N)) :
    compactSUCenterEquiv N ⟨suCenterHom N x, suCenterHom_mem_center N x⟩ = x :=
  (compactSUCenterEquiv N).apply_symm_apply x
/-- Sanity check: the generator `1 ∈ ZMod 2` maps to `-I₂ ∈ Z(SU(2))`. -/
theorem suCenterHom_two_one : suCenterHom 2 (Multiplicative.ofAdd (1 : ZMod 2)) = su2NegOne := by
  ext i j; change (suRoot 2 (1 : ZMod 2) • (1 : Mat 2)) i j = (-1 : Mat 2) i j
  rw [show suRoot 2 (1 : ZMod 2) = -1 by
    rw [suRoot, show (1 : ZMod 2).val = 1 by decide]; push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I]]; simp
/-- Sanity check: the generator `1 ∈ ZMod 4` maps to `i · I₄ ∈ Z(SU(4))` (`Spin(6) = SU(4)`). -/
theorem suCenterHom_four_one : suCenterHom 4 (Multiplicative.ofAdd (1 : ZMod 4)) = su4CenterI := by
  ext i j; change (suRoot 4 (1 : ZMod 4) • (1 : Mat 4)) i j = (Complex.I • (1 : Mat 4)) i j
  rw [show suRoot 4 (1 : ZMod 4) = Complex.I by
    rw [suRoot, show (1 : ZMod 4).val = 1 by decide]; push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * 1 / 4 = (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]]

/-! ### 3. Charge-Conjugation Outer Automorphism and `SU(N)` Postnikov Bridge -/

private lemma map_conj_mul {N : ℕ} (A B : Mat N) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
private lemma map_conj_mem_compactSU {N : ℕ} (U : CompactSU N) :
    U.1.map (starRingEnd ℂ) ∈ CompactSU N := by
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · have hst : star (U.1.map (starRingEnd ℂ)) = (star U.1).map (starRingEnd ℂ) := by
      ext i j; simp [Matrix.star_apply]
    have h1 : (1 : Mat N).map (starRingEnd ℂ) = 1 := by ext i j; simp [Matrix.one_apply]
    rw [hst, ← map_conj_mul, Matrix.mem_unitaryGroup_iff.mp U.2.1, h1]
  · change (U.1.map (starRingEnd ℂ)).det = 1; have hdet : U.1.det = 1 := U.2.2
    simpa [RingHom.mapMatrix_apply, hdet] using (RingHom.map_det (starRingEnd ℂ) U.1).symm

/-- Charge-conjugation automorphism of `SU(N)` given by entrywise complex conjugation. -/
def suChargeConj (N : ℕ) : MulAut (CompactSU N) where
  toFun U := ⟨U.1.map (starRingEnd ℂ), map_conj_mem_compactSU U⟩
  invFun U := ⟨U.1.map (starRingEnd ℂ), map_conj_mem_compactSU U⟩
  left_inv U := Subtype.ext (by ext i j; simp)
  right_inv U := Subtype.ext (by ext i j; simp)
  map_mul' U V := Subtype.ext (map_conj_mul U.1 V.1)
theorem suChargeConj_involutive (N : ℕ) (U : CompactSU N) :
    suChargeConj N (suChargeConj N U) = U := (suChargeConj N).symm_apply_apply U
/-- Charge conjugation acts on `Z(SU(N)) ≅ ZMod N` by exact negation `k ↦ -k`. -/
theorem suChargeConj_suCenterHom (N : ℕ) [NeZero N] (k : ZMod N) :
    suChargeConj N (suCenterHom N (Multiplicative.ofAdd k)) =
      suCenterHom N (Multiplicative.ofAdd (-k)) := by
  apply Subtype.ext; change (suRoot N k • (1 : Mat N)).map (starRingEnd ℂ) = suRoot N (-k) • (1 : Mat N)
  ext i j; by_cases hij : i = j
  · subst hij; simpa [Complex.star_def] using star_suRoot N k
  · simp [hij]
/-- For every `N ≥ 3`, charge conjugation on `SU(N)` is an outer automorphism (not inner). -/
theorem suChargeConj_isOuter {N : ℕ} (hN : 3 ≤ N) (g : CompactSU N) :
    suChargeConj N ≠ MulAut.conj g := by
  have : NeZero N := ⟨by omega⟩; intro h
  have h1 := congrArg (fun φ : MulAut (CompactSU N) => φ (suCenterHom N (Multiplicative.ofAdd 1))) h
  rw [suChargeConj_suCenterHom, innerAut_eq_on_center g (suCenterHom_mem_center N _)] at h1
  have heq : (-1 : ZMod N) = 1 := Multiplicative.ofAdd.injective (suCenterHom_injective N h1)
  have h2 : (2 : ZMod N) = 0 := by
    simpa [one_add_one_eq_two] using (show (1 : ZMod N) + 1 = 0 by linear_combination -heq)
  have hle : N ≤ 2 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h2))
  omega
/-- Sharpness sanity check: for `N = 2`, charge conjugation is inner (conjugation by `i σ₂`). -/
theorem suChargeConj_two_isInner : ∃ g : CompactSU 2, suChargeConj 2 = MulAut.conj g := by
  refine ⟨rotBlockSU (0 : Fin 2) 1 (by decide), MulEquiv.ext fun U => Subtype.ext ?_⟩
  have hdet : U.1.det = 1 := U.2.2
  have hstar : star U.1 = U.1.adjugate := by
    calc star U.1 = star U.1 * (U.1 * U.1.adjugate) := by rw [Matrix.mul_adjugate, hdet, one_smul, Matrix.mul_one]
      _ = (star U.1 * U.1) * U.1.adjugate := by rw [Matrix.mul_assoc]
      _ = U.1.adjugate := by rw [Matrix.mem_unitaryGroup_iff'.mp U.2.1, Matrix.one_mul]
  have hconj : U.1.map (starRingEnd ℂ) = U.1.adjugateᵀ := by
    rw [← hstar]; ext i j; simp [Matrix.star_apply]
  change U.1.map (starRingEnd ℂ) = rotBlockMat (0 : Fin 2) 1 * U.1 * star (rotBlockMat (0 : Fin 2) 1)
  rw [hconj]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotBlockMat, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
/-- The `ℤ₂` `CoefficientAction` on `ZMod N` induced by charge conjugation on `Z(SU(N))`. -/
noncomputable def suChargeConjCenterAction (N : ℕ) [NeZero N] : CoefficientAction C₂ (ZMod N) :=
  involutiveAutCenterAction (suChargeConj N) (suChargeConj_involutive N) (compactSUCenterEquiv N)
/-- Exact bridge: the charge-conjugation action on `Z(SU(N)) ≅ ZMod N` equals `z2NegationActionOn`. -/
theorem suChargeConj_centerAction_eq_z2Negation (N : ℕ) [NeZero N] :
    suChargeConjCenterAction N = z2NegationActionOn (ZMod N) := by
  apply MonoidHom.ext; intro g; apply Multiplicative.toAdd.injective; ext a
  rcases z2_cases g with rfl | rfl
  · simp [suChargeConjCenterAction, involutiveAutCenterAction, z2NegationActionOn]
  · rw [z2NegationActionOn_generator]
    change (compactSUCenterEquiv N (centerRestrictAut (suChargeConj N)
      ((compactSUCenterEquiv N).symm (Multiplicative.ofAdd a)))).toAdd = -a
    rw [show centerRestrictAut (suChargeConj N)
        ((compactSUCenterEquiv N).symm (Multiplicative.ofAdd a)) =
        ⟨suCenterHom N (Multiplicative.ofAdd (-a)), suCenterHom_mem_center N _⟩ from
      Subtype.ext (suChargeConj_suCenterHom N a), compactSUCenterEquiv_suCenterHom]; rfl
/-- Reduction modulo two `ZMod (2 * k) →+* ZMod 2`. -/
def zEvenReduceModTwo (k : ℕ) : ZMod (2 * k) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 k) (ZMod 2)
private lemma mem_doubles_zmod_even_iff {k : ℕ} (hk : 0 < k) (a : ZMod (2 * k)) :
    a ∈ coefficientDoubles (ZMod (2 * k)) ↔ zEvenReduceModTwo k a = 0 := by
  have : NeZero (2 * k) := ⟨by omega⟩; constructor
  · rintro ⟨x, rfl⟩; change zEvenReduceModTwo k (x + x) = 0; rw [map_add]; exact zmod2_add_self _
  · intro ha
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff a.val 2).mp
      (by simpa [zEvenReduceModTwo, ZMod.natCast_zmod_val] using ha)
    exact ⟨(m : ZMod (2 * k)), by
      change (m : ZMod (2 * k)) + (m : ZMod (2 * k)) = a
      rw [← Nat.cast_add, ← two_mul, ← hm, ZMod.natCast_zmod_val]⟩

/-- For even `N = 2k` (`k ≥ 1`), the `ℤ₂` Postnikov classes on `Z(SU(2k))` are in bijection with `ℤ₂`. -/
noncomputable def suEven_postnikovClassesEquiv {k : ℕ} (hk : 0 < k) :
    Quotient (z2NegationPostnikovSetoidOn (ZMod (2 * k))) ≃ ZMod 2 := by
  have : NeZero (2 * k) := ⟨by omega⟩
  let φ : (ZMod (2 * k) ⧸ coefficientDoubles (ZMod (2 * k))) → ZMod 2 :=
    QuotientAddGroup.lift (coefficientDoubles (ZMod (2 * k)))
      (zEvenReduceModTwo k).toAddMonoidHom (fun a ha => (mem_doubles_zmod_even_iff hk a).mp ha)
  refine (z2NegationPostnikovQuotientEquiv (ZMod (2 * k))).trans (Equiv.ofBijective φ ⟨?_, ?_⟩)
  · intro x y hxy
    induction x using QuotientAddGroup.induction_on with | H a =>
    induction y using QuotientAddGroup.induction_on with | H b =>
    apply QuotientAddGroup.eq.mpr; rw [mem_doubles_zmod_even_iff hk, map_add, map_neg]
    have h' : zEvenReduceModTwo k a = zEvenReduceModTwo k b := hxy; rw [h', neg_add_cancel]
  · intro r; exact ⟨QuotientAddGroup.mk (r.val : ZMod (2 * k)), by
      change zEvenReduceModTwo k (r.val : ZMod (2 * k)) = r; simp [zEvenReduceModTwo]⟩
/-- For odd `N` (`SU(3)`, `SU(5)`, etc.), charge conjugation on `Z(SU(N))` admits a unique class. -/
theorem suOdd_postnikov_unique {N : ℕ} (hN : Odd N) :
    Subsingleton (Quotient (z2NegationPostnikovSetoidOn (ZMod N))) := z2_negation_unique_class_zmod_odd hN
theorem su3_postnikov_unique : Subsingleton (Quotient (z2NegationPostnikovSetoidOn (ZMod 3))) :=
  suOdd_postnikov_unique (by decide : Odd 3)
theorem su5_postnikov_unique : Subsingleton (Quotient (z2NegationPostnikovSetoidOn (ZMod 5))) :=
  suOdd_postnikov_unique (by decide : Odd 5)
/-- For `SU(4) = Spin(6)` (Pati–Salam), charge conjugation on `ℤ₄` admits a nonsplit 2-group witness. -/
theorem su4_chargeConj_nonsplit_witness :
    z4ReduceModTwo (1 : ZMod 4) ≠ 0 ∧
      ¬ IsTwistedCoboundary (suChargeConjCenterAction 4) (z2NegationPostnikov 1).toFun := by
  refine ⟨by decide, ?_⟩
  rw [suChargeConj_centerAction_eq_z2Negation 4]; exact z2_negation_distinct_classes.2

/-! ### 4. Compact `Spin(4) = SU(2) × SU(2)` Center, Parity Swap, and Vanishing `H³` -/

/-- Center of a direct product splits as the direct product of the factor centers. -/
def centerProdEquiv (G H : Type*) [Group G] [Group H] :
    Subgroup.center (G × H) ≃* Subgroup.center G × Subgroup.center H where
  toFun z := (⟨z.1.1, Subgroup.mem_center_iff.mpr fun g =>
      congrArg Prod.fst (Subgroup.mem_center_iff.mp z.2 (g, 1))⟩,
    ⟨z.1.2, Subgroup.mem_center_iff.mpr fun h =>
      congrArg Prod.snd (Subgroup.mem_center_iff.mp z.2 (1, h))⟩)
  invFun p := ⟨(p.1.1, p.2.1), Subgroup.mem_center_iff.mpr fun ⟨g, h⟩ =>
    Prod.ext (Subgroup.mem_center_iff.mp p.1.2 g) (Subgroup.mem_center_iff.mp p.2.2 h)⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl
/-- Product isomorphism `Multiplicative A × Multiplicative B ≃* Multiplicative (A × B)`. -/
def mulProdEquiv (A B : Type*) [Add A] [Add B] :
    Multiplicative A × Multiplicative B ≃* Multiplicative (A × B) where
  toFun p := Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
  invFun x := (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl
/-- Explicit group isomorphism `Z(Spin(4)) = Z(SU(2) × SU(2)) ≃* Multiplicative (ℤ₂ × ℤ₂)`. -/
noncomputable def compactSpin4CenterEquiv :
    Subgroup.center (CompactSU 2 × CompactSU 2) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
  ((centerProdEquiv (CompactSU 2) (CompactSU 2)).trans
    ((compactSUCenterEquiv 2).prodCongr (compactSUCenterEquiv 2))).trans (mulProdEquiv (ZMod 2) (ZMod 2))
/-- Parity swap outer automorphism of `Spin(4) = SU(2) × SU(2)` exchanging chiral factors. -/
def spin4ParitySwap : MulAut (CompactSU 2 × CompactSU 2) := MulEquiv.prodComm
theorem spin4ParitySwap_involutive (p : CompactSU 2 × CompactSU 2) :
    spin4ParitySwap (spin4ParitySwap p) = p := rfl
/-- Parity swap on `Spin(4) = SU(2) × SU(2)` is outer (acts nontrivially on `Z(Spin(4))`). -/
theorem spin4ParitySwap_isOuter (g : CompactSU 2 × CompactSU 2) : spin4ParitySwap ≠ MulAut.conj g := by
  intro h; let z : CompactSU 2 × CompactSU 2 := (su2NegOne, 1)
  have hz : z ∈ Subgroup.center (CompactSU 2 × CompactSU 2) :=
    Subgroup.mem_center_iff.mpr fun ⟨U, V⟩ => Prod.ext (su2NegOne_center U).symm (by simp [z])
  have heq := congrArg (fun φ : MulAut (CompactSU 2 × CompactSU 2) => (φ z).1) h
  rw [innerAut_eq_on_center g hz] at heq
  have h00 : (1 : Mat 2) 0 0 = (-1 : Mat 2) 0 0 :=
    congrFun (congrFun (congrArg Subtype.val (show (1 : CompactSU 2) = su2NegOne from heq)) 0) 0
  simp at h00; norm_num at h00
/-- The `ℤ₂` swap `CoefficientAction` on `ZMod 2 × ZMod 2` sending `(a, b) ↦ (b, a)`. -/
def z2SwapAction : CoefficientAction C₂ (ZMod 2 × ZMod 2) where
  toFun g := Multiplicative.ofAdd (if g = 1 then 0 else AddEquiv.prodComm)
  map_one' := by simp
  map_mul' g h := by
    rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;> simp [z2_gen_sq]
    change (0 : AddAut (ZMod 2 × ZMod 2)) = AddEquiv.prodComm + AddEquiv.prodComm
    ext ⟨a, b⟩ <;> rfl
@[simp] theorem z2SwapAction_generator (p : ZMod 2 × ZMod 2) :
    (z2SwapAction s₂).toAdd p = (p.2, p.1) := by simp [z2SwapAction]; rfl
/-- The `ℤ₂` `CoefficientAction` on `ZMod 2 × ZMod 2` induced by `spin4ParitySwap` on `Z(Spin(4))`. -/
noncomputable def spin4ParityCenterAction : CoefficientAction C₂ (ZMod 2 × ZMod 2) :=
  involutiveAutCenterAction spin4ParitySwap spin4ParitySwap_involutive compactSpin4CenterEquiv
/-- Exact bridge: `spin4ParitySwap` induces the exact swap action `z2SwapAction` on `Z(Spin(4))`. -/
theorem spin4Parity_centerAction_eq_z2Swap : spin4ParityCenterAction = z2SwapAction := by
  apply MonoidHom.ext; intro g; apply Multiplicative.toAdd.injective; apply AddEquiv.ext; intro p
  rcases z2_cases g with rfl | rfl
  · simp [spin4ParityCenterAction, involutiveAutCenterAction, z2SwapAction]
  · rw [z2SwapAction_generator]
    have hswap : centerRestrictAut spin4ParitySwap
        (compactSpin4CenterEquiv.symm (Multiplicative.ofAdd p)) =
        compactSpin4CenterEquiv.symm (Multiplicative.ofAdd (p.2, p.1)) := rfl
    change (compactSpin4CenterEquiv (centerRestrictAut spin4ParitySwap
      (compactSpin4CenterEquiv.symm (Multiplicative.ofAdd p)))).toAdd = (p.2, p.1)
    rw [hswap, MulEquiv.apply_symm_apply]; rfl
private def swapCochain2 (p : ZMod 2 × ZMod 2) (g h : C₂) : ZMod 2 × ZMod 2 :=
  if g = 1 ∨ h = 1 then (0, 0) else p
/-- Every normalized 3-cocycle for `z2SwapAction` takes a swap-invariant value `(c, c)` on `(s, s, s)`. -/
theorem z2Swap_cocycle_eval_diag (β : TwistedPostnikovCocycle z2SwapAction) :
    (β.toFun s₂ s₂ s₂).1 = (β.toFun s₂ s₂ s₂).2 := by
  have hc := β.cocycle s₂ s₂ s₂ s₂
  simp only [twistedCoboundary3, z2_gen_sq, β.normalized.1, β.normalized.2.1, β.normalized.2.2,
    sub_zero, add_zero, z2SwapAction_generator] at hc
  exact zmod2_eq_of_add_eq_zero _ _ (congrArg Prod.fst hc)
/-- The twisted 2-coboundary of a normalized cochain `(x, y)` evaluates to `(x + y, x + y)`. -/
theorem z2Swap_coboundary2_eval (p : ZMod 2 × ZMod 2) :
    twistedCoboundary2 z2SwapAction (swapCochain2 p) s₂ s₂ s₂ = (p.1 + p.2, p.1 + p.2) := by
  simp only [twistedCoboundary2, swapCochain2, z2_gen_sq, show s₂ ≠ 1 by decide,
    or_self, ↓reduceIte, true_or, or_true, z2SwapAction_generator]
  rcases p with ⟨x, y⟩; revert x y; decide
/-- Vanishing of `H³(Bℤ₂, (ℤ₂ × ℤ₂)_swap)`: every normalized 3-cocycle is a twisted coboundary. -/
theorem z2Swap_every_cocycle_is_coboundary (β : TwistedPostnikovCocycle z2SwapAction) :
    IsTwistedCoboundary z2SwapAction β.toFun := by
  let c : ZMod 2 := (β.toFun s₂ s₂ s₂).1
  refine ⟨swapCochain2 (c, 0), funext fun g => funext fun h => funext fun k => ?_⟩
  rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl <;>
    rcases z2_cases k with rfl | rfl
  all_goals first
    | (simp [twistedCoboundary2, swapCochain2, β.normalized.1, β.normalized.2.1, β.normalized.2.2,
        zmod2_add_self]; done)
    | (rw [z2Swap_coboundary2_eval]; exact Prod.ext (by simp [c]) (by simp [c, z2Swap_cocycle_eval_diag β]))
/-- Cohomology setoid on normalized 3-cocycles for the parity-swap action on `Z(Spin(4))`. -/
def z2SwapPostnikovSetoid : Setoid (TwistedPostnikovCocycle z2SwapAction) where
  r β γ := IsTwistedCoboundary z2SwapAction (fun g h k => β.toFun g h k - γ.toFun g h k)
  iseqv := {
    refl _ := ⟨fun _ _ => 0, by funext g h k; simp [twistedCoboundary2]⟩
    symm := fun {β γ} ⟨η, hη⟩ => ⟨fun g h => -η g h, funext fun g => funext fun h => funext fun k => by
      have h' := congrFun (congrFun (congrFun hη g) h) k
      simp only [twistedCoboundary2, map_neg] at h' ⊢
      rw [← neg_sub (β.toFun g h k) (γ.toFun g h k), ← h']; abel⟩
    trans := fun {β γ δ} ⟨η₁, h₁⟩ ⟨η₂, h₂⟩ => ⟨fun g h => η₁ g h + η₂ g h,
      funext fun g => funext fun h => funext fun k => by
        have h1 := congrFun (congrFun (congrFun h₁ g) h) k
        have h2 := congrFun (congrFun (congrFun h₂ g) h) k
        simp only [twistedCoboundary2, map_add] at h1 h2 ⊢
        rw [show β.toFun g h k - δ.toFun g h k =
          (β.toFun g h k - γ.toFun g h k) + (γ.toFun g h k - δ.toFun g h k) by abel, ← h1, ← h2]; abel⟩ }

/-- The trivial normalized 3-cocycle for `z2SwapAction`. -/
def z2SwapTrivialCocycle : TwistedPostnikovCocycle z2SwapAction where
  toFun _ _ _ := (0, 0); normalized := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  cocycle _ _ _ _ := by simp [twistedCoboundary3]
/-- `H³(Bℤ₂, (ℤ₂ × ℤ₂)_swap) = 0`: every `Spin(4)` parity-swap 2-group splits (unique class). -/
theorem z2Swap_postnikov_unique : Nonempty (Unique (Quotient z2SwapPostnikovSetoid)) := by
  refine ⟨{ default := Quotient.mk _ z2SwapTrivialCocycle
            uniq := fun q => Quotient.inductionOn q fun β => Quotient.sound ?_ }⟩
  obtain ⟨η, hη⟩ := z2Swap_every_cocycle_is_coboundary β
  refine ⟨η, funext fun g => funext fun h => funext fun k => ?_⟩
  change twistedCoboundary2 z2SwapAction η g h k = β.toFun g h k - (0, 0)
  rw [Prod.mk_zero_zero, sub_zero]; exact congrFun (congrFun (congrFun hη g) h) k

/-! ### 5. Master Summary Theorem -/

/-- Master summary bridging compact Lie group centers and outer automorphisms (`SU(N)` charge
conjugation and `Spin(4) = SU(2) × SU(2)` parity swap) to twisted Postnikov 2-group cohomology. -/
theorem compact_center_outer_aut_bridge_master :
    (∀ (N : ℕ) [NeZero N] (U : CompactSU N),
      U ∈ Subgroup.center (CompactSU N) ↔ U ∈ Set.range (suCenterHom N)) ∧
    (∀ (N : ℕ) [NeZero N], Function.Injective (suCenterHom N)) ∧
    (∀ (N : ℕ), 3 ≤ N → ∀ g : CompactSU N, suChargeConj N ≠ MulAut.conj g) ∧
    (∃ g : CompactSU 2, suChargeConj 2 = MulAut.conj g) ∧
    (∀ (N : ℕ) [NeZero N], suChargeConjCenterAction N = z2NegationActionOn (ZMod N)) ∧
    (∀ (N : ℕ), Odd N → Subsingleton (Quotient (z2NegationPostnikovSetoidOn (ZMod N)))) ∧
    (∀ (k : ℕ), 0 < k → Nonempty (Quotient (z2NegationPostnikovSetoidOn (ZMod (2 * k))) ≃ ZMod 2)) ∧
    (suCenterHom 4 (Multiplicative.ofAdd (1 : ZMod 4)) = su4CenterI ∧
      spin6ToSO6 su4CenterI = so6NegOne ∧ z4ReduceModTwo (1 : ZMod 4) ≠ 0 ∧
      ¬ IsTwistedCoboundary (suChargeConjCenterAction 4) (z2NegationPostnikov 1).toFun) ∧
    (∀ g : CompactSU 2 × CompactSU 2, spin4ParitySwap ≠ MulAut.conj g) ∧
    spin4ParityCenterAction = z2SwapAction ∧
    (∀ β : TwistedPostnikovCocycle z2SwapAction, IsTwistedCoboundary z2SwapAction β.toFun) ∧
    Nonempty (Unique (Quotient z2SwapPostnikovSetoid)) :=
  ⟨fun N _ U => mem_center_compactSU_iff N U, fun N _ => suCenterHom_injective N,
    fun _ hN => suChargeConj_isOuter hN, suChargeConj_two_isInner,
    fun N _ => suChargeConj_centerAction_eq_z2Negation N, fun _ hN => suOdd_postnikov_unique hN,
    fun _ hk => ⟨suEven_postnikovClassesEquiv hk⟩,
    ⟨suCenterHom_four_one, spin6ToSO6_center_i, su4_chargeConj_nonsplit_witness.1,
      su4_chargeConj_nonsplit_witness.2⟩,
    spin4ParitySwap_isOuter, spin4Parity_centerAction_eq_z2Swap,
    z2Swap_every_cocycle_is_coboundary, z2Swap_postnikov_unique⟩

end EverythingIsALie.CompactLie.CenterOuterAut
