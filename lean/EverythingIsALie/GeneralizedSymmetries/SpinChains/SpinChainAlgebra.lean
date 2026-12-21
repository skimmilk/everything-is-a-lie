/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# General Spin-`S = d / 2` Periodic Chain Algebra

Constructs the local spin-`d / 2` Hilbert space `LocalHilb d := Fin (d + 1) → ℂ`, the periodic
`L`-site chain Hilbert space `SpinHilb d L := (ZMod L → Fin (d + 1)) → ℂ`, computational-basis
inner products `localInner` and `innerProd`, site-lifting `liftSite`, the exact local `su(2)`
representation (`SpOp`, `SmOp`, `SxOp`, `SyOp`, `SzOp`) with Hermiticity, commutation relations,
Casimir identity, and `U(1)` rotation laws, as well as the global magnetization `SzTot` and
unitary lattice translation `transOp`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.LiebSchultzMattis

/-! ### 1. Local and Chain Hilbert Spaces, Inner Products, and Site Lifting -/

/-- Local spin-`d / 2` Hilbert space `ℂ^{d + 1}` indexed by `m : Fin (d + 1)`. -/
abbrev LocalHilb (d : ℕ) := Fin (d + 1) → ℂ
/-- Linear operators on `LocalHilb d`. -/
abbrev LocalOp (d : ℕ) := Module.End ℂ (LocalHilb d)
/-- Spin configurations `c : ZMod L → Fin (d + 1)` on a periodic chain of length `L`. -/
abbrev SpinCfg (d L : ℕ) := ZMod L → Fin (d + 1)
/-- Many-body Hilbert space `(ℂ^{d + 1})^⊗L`. -/
abbrev SpinHilb (d L : ℕ) := SpinCfg d L → ℂ
/-- Linear operators on `SpinHilb d L`. -/
abbrev SpinOp (d L : ℕ) := Module.End ℂ (SpinHilb d L)

/-- Eigenvalue `m - d / 2 ∈ {-S, -S + 1, …, +S}` of `S^z` on basis state `|m⟩`. -/
noncomputable def szVal (d : ℕ) (m : Fin (d + 1)) : ℝ := (m.val : ℝ) - (d : ℝ) / 2

/-- Local computational basis vector `|m⟩`. -/
def localBasis {d : ℕ} (m : Fin (d + 1)) : LocalHilb d := Pi.single m (1 : ℂ)

/-- Many-body computational basis vector `|c⟩`. -/
def basisVec {d L : ℕ} [NeZero L] (c : SpinCfg d L) : SpinHilb d L := Pi.single c (1 : ℂ)

lemma localOp_ext {d : ℕ} {A B : LocalOp d} (h : ∀ v m, A v m = B v m) : A = B :=
  LinearMap.ext fun v => funext (h v)

lemma spinOp_ext {d L : ℕ} {A B : SpinOp d L} (h : ∀ ψ c, A ψ c = B ψ c) : A = B :=
  LinearMap.ext fun ψ => funext (h ψ)

/-- Standard Hermitian inner product on `LocalHilb d`. -/
def localInner {d : ℕ} (u v : LocalHilb d) : ℂ := ∑ m : Fin (d + 1), star (u m) * v m

/-- Standard Hermitian inner product `⟨ψ, φ⟩ = ∑_c star (ψ c) * φ c` on `SpinHilb d L`. -/
def innerProd {d L : ℕ} [NeZero L] (ψ φ : SpinHilb d L) : ℂ :=
  ∑ c : SpinCfg d L, star (ψ c) * φ c

/-- Squared Euclidean norm `‖ψ‖² = ∑_c ‖ψ c‖²` on `SpinHilb d L`. -/
def normSq {d L : ℕ} [NeZero L] (ψ : SpinHilb d L) : ℝ :=
  ∑ c : SpinCfg d L, Complex.normSq (ψ c)

lemma innerProd_self_eq_normSq {d L : ℕ} [NeZero L] (ψ : SpinHilb d L) :
    innerProd ψ ψ = (normSq ψ : ℂ) := by
  unfold innerProd normSq
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

lemma normSq_nonneg {d L : ℕ} [NeZero L] (ψ : SpinHilb d L) : 0 ≤ normSq ψ :=
  Finset.sum_nonneg fun c _ => Complex.normSq_nonneg (ψ c)

lemma normSq_eq_zero_iff {d L : ℕ} [NeZero L] (ψ : SpinHilb d L) :
    normSq ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Complex.normSq_nonneg (ψ c))).mp h
    funext c
    exact Complex.normSq_eq_zero.mp (h0 c (Finset.mem_univ c))
  · rintro rfl; simp [normSq]

lemma innerProd_add_right {d L : ℕ} [NeZero L] (ψ φ₁ φ₂ : SpinHilb d L) :
    innerProd ψ (φ₁ + φ₂) = innerProd ψ φ₁ + innerProd ψ φ₂ := by
  simp [innerProd, mul_add, Finset.sum_add_distrib]

lemma innerProd_sub_right {d L : ℕ} [NeZero L] (ψ φ₁ φ₂ : SpinHilb d L) :
    innerProd ψ (φ₁ - φ₂) = innerProd ψ φ₁ - innerProd ψ φ₂ := by
  simp [innerProd, mul_sub, Finset.sum_sub_distrib]

lemma innerProd_smul_left {d L : ℕ} [NeZero L] (a : ℂ) (ψ φ : SpinHilb d L) :
    innerProd (a • ψ) φ = star a * innerProd ψ φ := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma innerProd_smul_right {d L : ℕ} [NeZero L] (a : ℂ) (ψ φ : SpinHilb d L) :
    innerProd ψ (a • φ) = a * innerProd ψ φ := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma innerProd_sum_right {d L : ℕ} [NeZero L] {ι : Type*} (s : Finset ι)
    (ψ : SpinHilb d L) (f : ι → SpinHilb d L) :
    innerProd ψ (∑ i ∈ s, f i) = ∑ i ∈ s, innerProd ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [innerProd]
  | insert a s ha ih => rw [Finset.sum_insert ha, innerProd_add_right, ih, Finset.sum_insert ha]

lemma innerProd_conj_symm {d L : ℕ} [NeZero L] (ψ φ : SpinHilb d L) :
    star (innerProd ψ φ) = innerProd φ ψ := by
  simp only [innerProd, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Elementary quadratic-form bound `|Re ⟨u, v⟩| ≤ (‖u‖² + ‖v‖²) / 2`. -/
lemma abs_re_innerProd_le {d L : ℕ} [NeZero L] (u v : SpinHilb d L) :
    |(innerProd u v).re| ≤ (normSq u + normSq v) / 2 := by
  have h1 : 0 ≤ normSq (u - v) := normSq_nonneg _
  have h2 : 0 ≤ normSq (u + v) := normSq_nonneg _
  have hsub : normSq (u - v) = normSq u + normSq v - 2 * (innerProd u v).re := by
    have hc : innerProd (u - v) (u - v) =
        innerProd u u + innerProd v v - innerProd u v - innerProd v u := by
      simp only [innerProd, Pi.sub_apply, star_sub]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hre := congrArg Complex.re hc
    rw [innerProd_self_eq_normSq, innerProd_self_eq_normSq, innerProd_self_eq_normSq,
      ← innerProd_conj_symm u v] at hre
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.star_def,
      Complex.conj_re] at hre
    linarith
  have hadd : normSq (u + v) = normSq u + normSq v + 2 * (innerProd u v).re := by
    have hc : innerProd (u + v) (u + v) =
        innerProd u u + innerProd v v + innerProd u v + innerProd v u := by
      simp only [innerProd, Pi.add_apply, star_add]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hre := congrArg Complex.re hc
    rw [innerProd_self_eq_normSq, innerProd_self_eq_normSq, innerProd_self_eq_normSq,
      ← innerProd_conj_symm u v] at hre
    simp only [Complex.ofReal_re, Complex.add_re, Complex.star_def, Complex.conj_re] at hre
    linarith
  rw [abs_le]; constructor <;> linarith

/-- Matrix entry `A_{m, n} = (A |n⟩)_m` of a local operator. -/
def localMat {d : ℕ} (A : LocalOp d) (m n : Fin (d + 1)) : ℂ := A (localBasis n) m

lemma localOp_apply_eq_sum {d : ℕ} (A : LocalOp d) (v : LocalHilb d) (m : Fin (d + 1)) :
    A v m = ∑ n : Fin (d + 1), localMat A m n * v n := by
  have hexp : v = ∑ n : Fin (d + 1), v n • localBasis n := funext fun k => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, localBasis]
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [Pi.single_eq_of_ne (Ne.symm hb)]) (by simp)]
    simp
  conv_lhs => rw [hexp]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, localMat, mul_comm]

/-- Lift a local spin-`d / 2` operator `A` to site `j : ZMod L`. -/
def liftSite {d L : ℕ} (A : LocalOp d) (j : ZMod L) : SpinOp d L where
  toFun ψ c := A (fun m => ψ (Function.update c j m)) (c j)
  map_add' ψ φ := funext fun c => congrFun (map_add A (fun m => ψ (Function.update c j m))
    (fun m => φ (Function.update c j m))) (c j)
  map_smul' a ψ := funext fun c => congrFun (map_smul A a (fun m => ψ (Function.update c j m))) (c j)

lemma liftSite_one {d L : ℕ} (j : ZMod L) : liftSite (1 : LocalOp d) j = 1 :=
  spinOp_ext fun ψ c => by simp [liftSite]

lemma liftSite_add {d L : ℕ} (A B : LocalOp d) (j : ZMod L) :
    liftSite (A + B) j = liftSite A j + liftSite B j :=
  spinOp_ext fun ψ c => by simp [liftSite]

lemma liftSite_sub {d L : ℕ} (A B : LocalOp d) (j : ZMod L) :
    liftSite (A - B) j = liftSite A j - liftSite B j :=
  spinOp_ext fun ψ c => by simp [liftSite]

lemma liftSite_smul {d L : ℕ} (a : ℂ) (A : LocalOp d) (j : ZMod L) :
    liftSite (a • A) j = a • liftSite A j :=
  spinOp_ext fun ψ c => by simp [liftSite]

lemma liftSite_mul {d L : ℕ} (A B : LocalOp d) (j : ZMod L) :
    liftSite (A * B) j = liftSite A j * liftSite B j :=
  spinOp_ext fun ψ c => by
    simp only [liftSite, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact congrFun (congrArg A (funext fun m => by simp [Function.update_self, Function.update_idem])) (c j)

lemma liftSite_apply_eq_sum {d L : ℕ} (A : LocalOp d) (j : ZMod L) (ψ : SpinHilb d L)
    (c : SpinCfg d L) :
    liftSite A j ψ c = ∑ m : Fin (d + 1), localMat A (c j) m * ψ (Function.update c j m) := by
  simpa [liftSite] using localOp_apply_eq_sum A (fun m => ψ (Function.update c j m)) (c j)

lemma liftSite_comm_of_ne {d L : ℕ} (A B : LocalOp d) {j k : ZMod L} (hjk : j ≠ k) :
    liftSite A j * liftSite B k = liftSite B k * liftSite A j :=
  spinOp_ext fun ψ c => by
    simp only [Module.End.mul_apply, liftSite_apply_eq_sum]
    calc ∑ m, localMat A (c j) m * ∑ n, localMat B (Function.update c j m k) n *
            ψ (Function.update (Function.update c j m) k n)
        = ∑ m, ∑ n, localMat A (c j) m * localMat B (c k) n *
            ψ (Function.update (Function.update c j m) k n) :=
          Finset.sum_congr rfl fun m _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
            rw [Function.update_of_ne hjk.symm]; ring
      _ = ∑ n, ∑ m, localMat B (c k) n * (localMat A (Function.update c k n j) m *
            ψ (Function.update (Function.update c k n) j m)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
          rw [Function.update_of_ne hjk, Function.update_comm hjk]; ring
      _ = ∑ n, localMat B (c k) n * ∑ m, localMat A (Function.update c k n j) m *
            ψ (Function.update (Function.update c k n) j m) :=
          Finset.sum_congr rfl fun n _ => by rw [Finset.mul_sum]

theorem innerProd_liftSite_adjoint {d L : ℕ} [NeZero L] (A B : LocalOp d)
    (hAB : ∀ u v, localInner (A u) v = localInner u (B v)) (j : ZMod L)
    (ψ φ : SpinHilb d L) :
    innerProd (liftSite A j ψ) φ = innerProd ψ (liftSite B j φ) := by
  have hmat : ∀ m n, star (localMat A m n) = localMat B n m := fun m n => by
    have h := hAB (localBasis n) (localBasis m)
    unfold localInner localBasis at h
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
        Finset.sum_eq_single n (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)] at h
    simpa [localMat, localBasis] using h
  let swap : SpinCfg d L × Fin (d + 1) ≃ SpinCfg d L × Fin (d + 1) :=
    { toFun := fun p => (Function.update p.1 j p.2, p.1 j)
      invFun := fun p => (Function.update p.1 j p.2, p.1 j)
      left_inv := fun ⟨c, m⟩ => Prod.ext (by simp) (by simp)
      right_inv := fun ⟨c, m⟩ => Prod.ext (by simp) (by simp) }
  unfold innerProd
  calc ∑ c, star (liftSite A j ψ c) * φ c
      = ∑ p : SpinCfg d L × Fin (d + 1),
          star (localMat A (p.1 j) p.2) * star (ψ (Function.update p.1 j p.2)) * φ p.1 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [liftSite_apply_eq_sum, star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by rw [star_mul']
    _ = ∑ p : SpinCfg d L × Fin (d + 1),
          star (localMat A p.2 (p.1 j)) * star (ψ p.1) * φ (Function.update p.1 j p.2) := by
        rw [← Equiv.sum_comp swap]
        refine Finset.sum_congr rfl fun ⟨c, m⟩ _ => ?_
        simp [swap]
    _ = ∑ c, star (ψ c) * liftSite B j φ c := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [liftSite_apply_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hmat]; ring

/-! ### 2. Exact Local Spin-`d / 2` Representation of `su(2)` -/

/-- Spin raising operator `S^+ |m⟩ = √((m + 1)(d - m)) |m + 1⟩` on `LocalHilb d`. -/
noncomputable def SpOp (d : ℕ) : LocalOp d where
  toFun v m :=
    if h : 0 < m.val then
      (Real.sqrt ((m.val : ℝ) * ((d + 1 - m.val : ℕ) : ℝ)) : ℂ) * v ⟨m.val - 1, by omega⟩
    else 0
  map_add' u v := funext fun m => by simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' a v := funext fun m => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Spin lowering operator `S^- |m⟩ = √(m(d - m + 1)) |m - 1⟩` on `LocalHilb d`. -/
noncomputable def SmOp (d : ℕ) : LocalOp d where
  toFun v m :=
    if h : m.val < d then
      (Real.sqrt (((m.val + 1 : ℕ) : ℝ) * ((d - m.val : ℕ) : ℝ)) : ℂ) * v ⟨m.val + 1, by omega⟩
    else 0
  map_add' u v := funext fun m => by simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' a v := funext fun m => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Local `S^z` operator: `(S^z v)_m = (m - d / 2) v_m`. -/
noncomputable def SzOp (d : ℕ) : LocalOp d where
  toFun v m := (szVal d m : ℂ) * v m
  map_add' u v := funext fun m => by simp [mul_add]
  map_smul' a v := funext fun m => by simp; ring

/-- Local `S^x = (S^+ + S^-) / 2`. -/
noncomputable def SxOp (d : ℕ) : LocalOp d := (1 / 2 : ℂ) • (SpOp d + SmOp d)

/-- Local `S^y = (S^+ - S^-) / (2 i) = (-i / 2)(S^+ - S^-)`. -/
noncomputable def SyOp (d : ℕ) : LocalOp d := (-(Complex.I / 2)) • (SpOp d - SmOp d)

private lemma localInner_conj_symm {d : ℕ} (u v : LocalHilb d) :
    star (localInner u v) = localInner v u := by
  simp only [localInner, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem localInner_Sp_Sm (d : ℕ) (u v : LocalHilb d) :
    localInner (SpOp d u) v = localInner u (SmOp d v) := by
  unfold localInner
  have hL : (∑ m : Fin (d + 1), star (SpOp d u m) * v m) =
      ∑ k : Fin d, (Real.sqrt (((k.val + 1 : ℕ) : ℝ) * ((d - k.val : ℕ) : ℝ)) : ℂ) *
        star (u k.castSucc) * v k.succ := by
    rw [Fin.sum_univ_succ]
    simp only [SpOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, lt_self_iff_false, ↓reduceDIte,
      star_zero, zero_mul, zero_add, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : d + 1 - (k.val + 1) = d - k.val := by omega
    rw [hsub, star_mul', Complex.star_def, Complex.conj_ofReal]
    rfl
  have hR : (∑ m : Fin (d + 1), star (u m) * SmOp d v m) =
      ∑ k : Fin d, (Real.sqrt (((k.val + 1 : ℕ) : ℝ) * ((d - k.val : ℕ) : ℝ)) : ℂ) *
        star (u k.castSucc) * v k.succ := by
    rw [Fin.sum_univ_castSucc]
    simp only [SmOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
      mul_zero, add_zero, Fin.val_castSucc, Fin.is_lt]
    refine Finset.sum_congr rfl fun k _ => ?_
    change star (u k.castSucc) *
        ((Real.sqrt (((k.val + 1 : ℕ) : ℝ) * ((d - k.val : ℕ) : ℝ)) : ℂ) * v k.succ) = _
    ring
  rw [hL, hR]

theorem localInner_Sm_Sp (d : ℕ) (u v : LocalHilb d) :
    localInner (SmOp d u) v = localInner u (SpOp d v) := by
  rw [← localInner_conj_symm v (SmOp d u), ← localInner_Sp_Sm d v u, localInner_conj_symm]

theorem localInner_Sz_herm (d : ℕ) (u v : LocalHilb d) :
    localInner (SzOp d u) v = localInner u (SzOp d v) := by
  unfold localInner SzOp
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [LinearMap.coe_mk, AddHom.coe_mk, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

private lemma localInner_add_left {d : ℕ} (u₁ u₂ v : LocalHilb d) :
    localInner (u₁ + u₂) v = localInner u₁ v + localInner u₂ v := by
  simp [localInner, add_mul, Finset.sum_add_distrib]

private lemma localInner_sub_left {d : ℕ} (u₁ u₂ v : LocalHilb d) :
    localInner (u₁ - u₂) v = localInner u₁ v - localInner u₂ v := by
  simp [localInner, sub_mul, Finset.sum_sub_distrib]

private lemma localInner_add_right {d : ℕ} (u v₁ v₂ : LocalHilb d) :
    localInner u (v₁ + v₂) = localInner u v₁ + localInner u v₂ := by
  simp [localInner, mul_add, Finset.sum_add_distrib]

private lemma localInner_sub_right {d : ℕ} (u v₁ v₂ : LocalHilb d) :
    localInner u (v₁ - v₂) = localInner u v₁ - localInner u v₂ := by
  simp [localInner, mul_sub, Finset.sum_sub_distrib]

private lemma localInner_smul_left {d : ℕ} (a : ℂ) (u v : LocalHilb d) :
    localInner (a • u) v = star a * localInner u v := by
  simp only [localInner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma localInner_smul_right {d : ℕ} (a : ℂ) (u v : LocalHilb d) :
    localInner u (a • v) = a * localInner u v := by
  simp only [localInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem localInner_Sx_herm (d : ℕ) (u v : LocalHilb d) :
    localInner (SxOp d u) v = localInner u (SxOp d v) := by
  simp only [SxOp, LinearMap.smul_apply, LinearMap.add_apply, localInner_smul_left,
    localInner_smul_right, localInner_add_left, localInner_add_right,
    localInner_Sp_Sm, localInner_Sm_Sp]
  have hstar : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [hstar, add_comm]

theorem localInner_Sy_herm (d : ℕ) (u v : LocalHilb d) :
    localInner (SyOp d u) v = localInner u (SyOp d v) := by
  simp only [SyOp, LinearMap.smul_apply, LinearMap.sub_apply, localInner_smul_left,
    localInner_smul_right, localInner_sub_left, localInner_sub_right,
    localInner_Sp_Sm, localInner_Sm_Sp]
  have hstar : star (-(Complex.I / 2)) = Complex.I / 2 := by simp; ring
  rw [hstar]; ring

lemma Sp_mul_Sm_apply (d : ℕ) (v : LocalHilb d) (m : Fin (d + 1)) :
    (SpOp d * SmOp d) v m = ((m.val : ℂ) * ((d + 1 - m.val : ℕ) : ℂ)) * v m := by
  simp only [Module.End.mul_apply, SpOp, SmOp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hm : 0 < m.val
  · have hm' : m.val - 1 < d := by omega
    simp only [hm, hm', ↓reduceDIte]
    have h1 : m.val - 1 + 1 = m.val := by omega
    have h2 : d - (m.val - 1) = d + 1 - m.val := by omega
    have hfin : (⟨m.val - 1 + 1, by omega⟩ : Fin (d + 1)) = m := Fin.ext h1
    rw [hfin, h1, h2, ← mul_assoc]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (m.val : ℝ) * ((d + 1 - m.val : ℕ) : ℝ))
  · have hm0 : m.val = 0 := by omega
    simp [hm0]

lemma Sm_mul_Sp_apply (d : ℕ) (v : LocalHilb d) (m : Fin (d + 1)) :
    (SmOp d * SpOp d) v m = (((m.val + 1 : ℕ) : ℂ) * ((d - m.val : ℕ) : ℂ)) * v m := by
  simp only [Module.End.mul_apply, SpOp, SmOp, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hm : m.val < d
  · have hm' : 0 < m.val + 1 := Nat.succ_pos _
    simp only [hm, hm', ↓reduceDIte]
    have h1 : d + 1 - (m.val + 1) = d - m.val := by omega
    have hfin : (⟨m.val + 1 - 1, by omega⟩ : Fin (d + 1)) = m := Fin.ext (Nat.add_sub_cancel _ _)
    rw [hfin, h1, ← mul_assoc]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((m.val + 1 : ℕ) : ℝ) * ((d - m.val : ℕ) : ℝ))
  · have hmd : m.val = d := by omega
    simp [hmd]

theorem Sp_Sm_comm (d : ℕ) : SpOp d * SmOp d - SmOp d * SpOp d = (2 : ℂ) • SzOp d :=
  localOp_ext fun v m => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Sp_mul_Sm_apply, Sm_mul_Sp_apply, SzOp, LinearMap.coe_mk, AddHom.coe_mk, szVal]
    have hle1 : m.val ≤ d + 1 := by omega
    have hle2 : m.val ≤ d := by omega
    push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]
    ring

theorem Sz_Sp_comm (d : ℕ) : SzOp d * SpOp d - SpOp d * SzOp d = SpOp d :=
  localOp_ext fun v m => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, SzOp, SpOp,
      LinearMap.coe_mk, AddHom.coe_mk, szVal]
    split_ifs with h
    · have hcast : ((m.val - 1 : ℕ) : ℂ) = (m.val : ℂ) - 1 := by
        exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m.val)
      push_cast; rw [hcast]; ring
    · simp

theorem Sz_Sm_comm (d : ℕ) : SzOp d * SmOp d - SmOp d * SzOp d = -(SmOp d) :=
  localOp_ext fun v m => by
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, Module.End.mul_apply, Pi.sub_apply,
      Pi.neg_apply, SzOp, SmOp, LinearMap.coe_mk, AddHom.coe_mk, szVal]
    split_ifs with h
    · push_cast; ring
    · simp

/-- Exact `su(2)` commutator `[S^x, S^y] = i S^z` for every spin `S = d / 2`. -/
theorem Sx_Sy_comm (d : ℕ) : SxOp d * SyOp d - SyOp d * SxOp d = Complex.I • SzOp d := by
  have hpm := Sp_Sm_comm d
  apply localOp_ext; intro v m
  have hpm' := congrFun (congrArg (fun T : LocalOp d => T v) hpm) m
  simp only [SxOp, SyOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    Module.End.mul_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    map_smul, map_add, map_sub] at hpm' ⊢
  linear_combination (Complex.I / 2) * hpm'

/-- Exact `su(2)` commutator `[S^y, S^z] = i S^x` for every spin `S = d / 2`. -/
theorem Sy_Sz_comm (d : ℕ) : SyOp d * SzOp d - SzOp d * SyOp d = Complex.I • SxOp d := by
  have hp := Sz_Sp_comm d
  have hm := Sz_Sm_comm d
  apply localOp_ext; intro v m
  have hp' := congrFun (congrArg (fun T : LocalOp d => T v) hp) m
  have hm' := congrFun (congrArg (fun T : LocalOp d => T v) hm) m
  simp only [SxOp, SyOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.neg_apply, Module.End.mul_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    Pi.neg_apply, smul_eq_mul, map_smul, map_sub] at hp' hm' ⊢
  linear_combination (Complex.I / 2) * hp' - (Complex.I / 2) * hm'

/-- Exact `su(2)` commutator `[S^z, S^x] = i S^y` for every spin `S = d / 2`. -/
theorem Sz_Sx_comm (d : ℕ) : SzOp d * SxOp d - SxOp d * SzOp d = Complex.I • SyOp d := by
  have hp := Sz_Sp_comm d
  have hm := Sz_Sm_comm d
  apply localOp_ext; intro v m
  have hp' := congrFun (congrArg (fun T : LocalOp d => T v) hp) m
  have hm' := congrFun (congrArg (fun T : LocalOp d => T v) hm) m
  simp only [SxOp, SyOp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.neg_apply, Module.End.mul_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    Pi.neg_apply, smul_eq_mul, map_smul, map_add] at hp' hm' ⊢
  linear_combination (1 / 2 : ℂ) * hp' + (1 / 2 : ℂ) * hm' +
    ((1 / 2 : ℂ) * (SpOp d v m - SmOp d v m)) * Complex.I_sq

/-- Exact spin-`d / 2` Casimir identity `(S^+ S^- + S^- S^+) + 2 (S^z)² = 2 S (S + 1) I`. -/
theorem Sp_Sm_anticomm_plus_Sz_sq (d : ℕ) :
    SpOp d * SmOp d + SmOp d * SpOp d + (2 : ℂ) • (SzOp d * SzOp d) =
      ((2 * ((d : ℝ) / 2) * ((d : ℝ) / 2 + 1) : ℝ) : ℂ) • (1 : LocalOp d) :=
  localOp_ext fun v m => by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Module.End.one_apply]
    rw [Sp_mul_Sm_apply, Sm_mul_Sp_apply]
    simp only [Module.End.mul_apply, SzOp, LinearMap.coe_mk, AddHom.coe_mk, szVal]
    have hle1 : m.val ≤ d + 1 := by omega
    have hle2 : m.val ≤ d := by omega
    push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]
    ring

/-- Local `U(1)` spin rotation `e^{i θ S^z}` around the `z`-axis. -/
noncomputable def rotZOp (d : ℕ) (θ : ℝ) : LocalOp d where
  toFun v m := Complex.exp (Complex.I * (θ : ℂ) * (szVal d m : ℂ)) * v m
  map_add' u v := funext fun m => by simp [mul_add]
  map_smul' a v := funext fun m => by simp; ring

/-- Exact `U(1)` rotation law `e^{-i θ S^z} S^+ e^{i θ S^z} = e^{-i θ} S^+`. -/
theorem rotZ_conj_Sp (d : ℕ) (θ : ℝ) :
    rotZOp d (-θ) * SpOp d * rotZOp d θ = Complex.exp (-(Complex.I * (θ : ℂ))) • SpOp d :=
  localOp_ext fun v m => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      rotZOp, SpOp, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · have hcast : ((m.val - 1 : ℕ) : ℂ) = (m.val : ℂ) - 1 := by
        exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m.val)
      have hexp : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (szVal d m : ℂ)) *
          Complex.exp (Complex.I * (θ : ℂ) * (szVal d ⟨m.val - 1, by omega⟩ : ℂ)) =
          Complex.exp (-(Complex.I * (θ : ℂ))) := by
        rw [← Complex.exp_add]; congr 1
        simp only [szVal]; push_cast; rw [hcast]; ring
      calc Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (szVal d m : ℂ)) *
            ((Real.sqrt ((m.val : ℝ) * ((d + 1 - m.val : ℕ) : ℝ)) : ℂ) *
              (Complex.exp (Complex.I * (θ : ℂ) * (szVal d ⟨m.val - 1, by omega⟩ : ℂ)) *
                v ⟨m.val - 1, by omega⟩))
          = (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (szVal d m : ℂ)) *
              Complex.exp (Complex.I * (θ : ℂ) * (szVal d ⟨m.val - 1, by omega⟩ : ℂ))) *
            ((Real.sqrt ((m.val : ℝ) * ((d + 1 - m.val : ℕ) : ℝ)) : ℂ) *
              v ⟨m.val - 1, by omega⟩) := by ring
        _ = _ := by rw [hexp]
    · simp

/-- Exact `U(1)` rotation law `e^{-i θ S^z} S^- e^{i θ S^z} = e^{i θ} S^-`. -/
theorem rotZ_conj_Sm (d : ℕ) (θ : ℝ) :
    rotZOp d (-θ) * SmOp d * rotZOp d θ = Complex.exp (Complex.I * (θ : ℂ)) • SmOp d :=
  localOp_ext fun v m => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      rotZOp, SmOp, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · have hexp : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (szVal d m : ℂ)) *
          Complex.exp (Complex.I * (θ : ℂ) * (szVal d ⟨m.val + 1, by omega⟩ : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        simp only [szVal]; push_cast; ring
      calc Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (szVal d m : ℂ)) *
            ((Real.sqrt (((m.val + 1 : ℕ) : ℝ) * ((d - m.val : ℕ) : ℝ)) : ℂ) *
              (Complex.exp (Complex.I * (θ : ℂ) * (szVal d ⟨m.val + 1, by omega⟩ : ℂ)) *
                v ⟨m.val + 1, by omega⟩))
          = (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ) * (szVal d m : ℂ)) *
              Complex.exp (Complex.I * (θ : ℂ) * (szVal d ⟨m.val + 1, by omega⟩ : ℂ))) *
            ((Real.sqrt (((m.val + 1 : ℕ) : ℝ) * ((d - m.val : ℕ) : ℝ)) : ℂ) *
              v ⟨m.val + 1, by omega⟩) := by ring
        _ = _ := by rw [hexp]
    · simp

/-! ### 3. Site-Lifted Spin Operators, Total Magnetization, and Translation -/

/-- Site-lifted spin operators `S^+_j, S^-_j, S^x_j, S^y_j, S^z_j`. -/
noncomputable def SpSite (d L : ℕ) (j : ZMod L) : SpinOp d L := liftSite (SpOp d) j
noncomputable def SmSite (d L : ℕ) (j : ZMod L) : SpinOp d L := liftSite (SmOp d) j
noncomputable def SxSite (d L : ℕ) (j : ZMod L) : SpinOp d L := liftSite (SxOp d) j
noncomputable def SySite (d L : ℕ) (j : ZMod L) : SpinOp d L := liftSite (SyOp d) j
noncomputable def SzSite (d L : ℕ) (j : ZMod L) : SpinOp d L := liftSite (SzOp d) j

lemma SzSite_apply (d L : ℕ) (j : ZMod L) (ψ : SpinHilb d L) (c : SpinCfg d L) :
    SzSite d L j ψ c = (szVal d (c j) : ℂ) * ψ c := by
  simp [SzSite, liftSite, SzOp]

/-- Global `U(1)` total magnetization `S^z_tot = ∑_j S^z_j`. -/
noncomputable def SzTot (d L : ℕ) [NeZero L] : SpinOp d L := ∑ j : ZMod L, SzSite d L j

lemma SzTot_apply (d L : ℕ) [NeZero L] (ψ : SpinHilb d L) (c : SpinCfg d L) :
    SzTot d L ψ c = ((∑ j : ZMod L, szVal d (c j) : ℝ) : ℂ) * ψ c := by
  simp only [SzTot, LinearMap.sum_apply, Finset.sum_apply, SzSite_apply, ← Finset.sum_mul]
  push_cast; rfl

/-- Lattice translation operator `(T ψ)(c) = ψ(j ↦ c (j + 1))`. -/
def transOp (d L : ℕ) : SpinOp d L where
  toFun ψ c := ψ (fun j => c (j + 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unitarity of lattice translation: `⟨T ψ, T φ⟩ = ⟨ψ, φ⟩`. -/
theorem innerProd_transOp (d L : ℕ) [NeZero L] (ψ φ : SpinHilb d L) :
    innerProd (transOp d L ψ) (transOp d L φ) = innerProd ψ φ := by
  let e : SpinCfg d L ≃ SpinCfg d L :=
    { toFun := fun c j => c (j + 1)
      invFun := fun c j => c (j - 1)
      left_inv := fun c => funext fun j => by simp
      right_inv := fun c => funext fun j => by simp }
  exact Equiv.sum_comp e (fun c => star (ψ c) * φ c)

end EverythingIsALie.GeneralizedSymmetries.LiebSchultzMattis
