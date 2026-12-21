/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.LiebSchultzMattisChain
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exact Integer-Spin `S = 1` AKLT (1987) Haldane-Phase VBS Ground State

Constructs the exact spin-1 (`d = 2`) Affleck–Kennedy–Lieb–Tasaki VBS matrix product state
`akltState L` on the periodic chain of every length `L ≥ 2`, proving translation and `SzTot = 0`
invariance, frustration-free zero-energy ground state of `H_AKLT L = ∑_j P^{(2)}_{j, j+1}`,
exact `4 × 4` transfer-matrix norm `3^L + 3 (-1)^L ≠ 0`, exact finite-size spin–spin correlation
and thermodynamic exponential decay (`ξ = 1 / log 3`), projective `ℤ₂ × ℤ₂` SPT edge-mode anomaly
(`σ_x σ_z = -σ_z σ_x`, nontrivial in `H²(ℤ₂ × ℤ₂, ℂˣ)`), and `lsm_and_aklt_haldane_master`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.AKLT

open EverythingIsALie.GeneralizedSymmetries.LiebSchultzMattis

/-! ### 1. Spin-1 AKLT MPS Matrices, Periodic VBS State, Translation & `U(1)` Invariance -/

/-- Exact `2 × 2` AKLT MPS tensors `A_{-1}, A_0, A_{+1}`, ordered product, and periodic VBS state. -/
noncomputable def akltA : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => (-(Real.sqrt 2 : ℂ)) • !![0, 0; 1, 0]
  | ⟨1, _⟩ => !![-1, 0; 0, 1]
  | ⟨2, _⟩ => (Real.sqrt 2 : ℂ) • !![0, 1; 0, 0]
noncomputable def akltProd (L : ℕ) [NeZero L] (c : SpinCfg 2 L) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.finRange L).map fun j : Fin L => akltA (c (j.val : ZMod L))).prod
noncomputable def akltState (L : ℕ) [NeZero L] : SpinHilb 2 L := fun c => (akltProd L c).trace
private lemma sqrt2_sq_C : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
private lemma zmod_ne_add_one {L : ℕ} (hL : 2 ≤ L) (j : ZMod L) : j ≠ j + 1 := fun h => by
  have : Fact (1 < L) := ⟨by omega⟩; exact one_ne_zero (by linear_combination -h : (1 : ZMod L) = 0)

/-- Exact translation invariance of the periodic AKLT state for every `L ≥ 1`. -/
theorem akltState_trans_inv (L : ℕ) [NeZero L] : transOp 2 L (akltState L) = akltState L := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  funext c
  let f : ZMod (n + 1) → Matrix (Fin 2) (Fin 2) ℂ := fun j => akltA (c j)
  have hL : (List.finRange (n + 1)).map (fun j : Fin (n + 1) => f ((j.val : ZMod (n + 1)) + 1)) =
      ((List.finRange n).map fun j : Fin n => f ((j.val + 1 : ℕ) : ZMod (n + 1))) ++ [f 0] := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_append, List.length_map,
      List.length_finRange, Fin.val_cast]
    by_cases hin : i < n
    · simp [hin, Nat.cast_add]
    · have hiq : i = n := by simp at hi1; omega
      subst i; simp only [lt_self_iff_false, ↓reduceDIte, Nat.sub_self, List.getElem_singleton]
      rw [show (n : ZMod (n + 1)) + 1 = ((n + 1 : ℕ) : ZMod (n + 1)) by push_cast; rfl, ZMod.natCast_self]
  have hR : (List.finRange (n + 1)).map (fun j : Fin (n + 1) => f (j.val : ZMod (n + 1))) =
      f 0 :: ((List.finRange n).map fun j : Fin n => f ((j.val + 1 : ℕ) : ZMod (n + 1))) := by
    rw [List.finRange_succ]; simp
  change (((List.finRange (n + 1)).map fun j : Fin (n + 1) => f ((j.val : ZMod (n + 1)) + 1)).prod).trace =
    (((List.finRange (n + 1)).map fun j : Fin (n + 1) => f (j.val : ZMod (n + 1))).prod).trace
  rw [hL, hR, List.prod_append, List.prod_singleton, List.prod_cons, Matrix.trace_mul_comm]

/-- Exact `S^z_tot = 0` invariance of the periodic AKLT state for every `L ≥ 1`. -/
theorem akltState_szTot_zero (L : ℕ) [NeZero L] : SzTot 2 L (akltState L) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![(2 : ℂ), 0; 0, 1]
  let Dinv : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 0; 0, 1]
  have hDD : Dinv * D = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv]
  have hconj : ∀ s : Fin 3, D * akltA s * Dinv = (2 : ℂ) ^ ((s.val : ℤ) - 1) • akltA s := fun s => by
    fin_cases s <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Dinv, akltA, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
  have hlist : ∀ l : List (Fin 3), D * (l.map akltA).prod * Dinv =
      (2 : ℂ) ^ (l.map fun s : Fin 3 => (s.val : ℤ) - 1).sum • (l.map akltA).prod := fun l => by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, zpow_zero, one_smul, mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv]
    | cons s t ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have h1 : D * (akltA s * (t.map akltA).prod) * Dinv = (D * akltA s * Dinv) * (D * (t.map akltA).prod * Dinv) := by
        calc D * (akltA s * (t.map akltA).prod) * Dinv = D * akltA s * 1 * (t.map akltA).prod * Dinv := by simp [Matrix.mul_assoc]
          _ = D * akltA s * (Dinv * D) * (t.map akltA).prod * Dinv := by rw [hDD]
          _ = _ := by simp [Matrix.mul_assoc]
      rw [h1, hconj s, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
  funext c; rw [SzTot_apply, Pi.zero_apply]
  by_cases h0 : akltState (n + 1) c = 0
  · simp [h0]
  · set l : List (Fin 3) := (List.finRange (n + 1)).map fun j : Fin (n + 1) => c (j.val : ZMod (n + 1))
    set Z : ℤ := (l.map fun s : Fin 3 => (s.val : ℤ) - 1).sum
    have htr : akltState (n + 1) c = (2 : ℂ) ^ Z * akltState (n + 1) c := by
      have htr1 : (D * akltProd (n + 1) c * Dinv).trace = (akltProd (n + 1) c).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hDD, one_mul]
      have h2 := congrArg Matrix.trace (hlist l)
      rw [show (l.map akltA).prod = akltProd (n + 1) c by simp [akltProd, l, Function.comp_def],
        htr1, Matrix.trace_smul, smul_eq_mul] at h2; exact h2
    have hpowR : (2 : ℝ) ^ Z = 1 :=
      Complex.ofReal_injective (by simpa using mul_right_cancel₀ h0 (by simpa using htr.symm))
    have hZ0 : Z = 0 := by
      rcases Z with ⟨_ | k⟩ | k
      · rfl
      · exact absurd (by rw [← zpow_natCast]; exact hpowR) (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.succ_ne_zero k)).ne'
      · exact absurd (by simpa [zpow_negSucc] using hpowR)
          (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.succ_ne_zero k))).ne
    have hsum : ∑ j : ZMod (n + 1), szVal 2 (c j) = (Z : ℝ) := by
      have h1 : (Z : ℝ) = ∑ j : Fin (n + 1), szVal 2 (c (j.val : ZMod (n + 1))) := by
        simp only [Z, l, List.map_map, Function.comp_def, szVal]; rw [← Fin.sum_univ_def, Int.cast_sum]
        exact Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [h1]; exact Finset.sum_congr rfl fun j _ => by congr 2; exact (ZMod.natCast_zmod_val j).symm
    rw [hsum, hZ0]; simp

/-! ### 2. Spin-2 Orthogonal Projector `P^{(2)}` and Frustration-Free AKLT Ground State -/

/-- Exact `9 × 9` integer matrix of `S₁ · S₂` on two spin-1 sites `Fin 3 × Fin 3`. -/
def sDotMatZ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℤ := fun p q =>
  (if p = q then ((p.1.val : ℤ) - 1) * ((p.2.val : ℤ) - 1) else 0) +
  (if p.1.val = q.1.val + 1 ∧ q.2.val = p.2.val + 1 then 1 else 0) +
  (if q.1.val = p.1.val + 1 ∧ p.2.val = q.2.val + 1 then 1 else 0)

/-- Exact `9 × 9` integer matrix `6 P^{(2)}` of the spin-2 orthogonal projector. -/
def p2Mat6Z : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℤ := fun p q =>
  if p.1.val + p.2.val ≠ q.1.val + q.2.val then 0
  else match p.1.val + p.2.val with
  | 0 | 4 => 6 | 1 | 3 => 3
  | 2 => (if p.1.val = 1 then 2 else 1) * (if q.1.val = 1 then 2 else 1)
  | _ => 0

private lemma p2Mat6Z_eq : p2Mat6Z = (2 : ℤ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℤ) + (3 : ℤ) • sDotMatZ + sDotMatZ * sDotMatZ := by decide
private lemma p2Mat6Z_transpose : p2Mat6Z.transpose = p2Mat6Z := by decide
private lemma p2Mat6Z_sq : p2Mat6Z * p2Mat6Z = (6 : ℤ) • p2Mat6Z := by decide

/-- Rational matrix `P^{(2)} = (1 / 6) • p2Mat6Z` of the two-site spin-2 projector. -/
def p2Mat : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ := fun p q => (p2Mat6Z p q : ℚ) / 6

/-- Two-site Heisenberg coupling `S_j · S_{j+1}` and spin-2 projector `P^{(2)}_{j, j+1}`. -/
noncomputable def sDotBond (L : ℕ) (j : ZMod L) : SpinOp 2 L :=
  SxSite 2 L j * SxSite 2 L (j + 1) + SySite 2 L j * SySite 2 L (j + 1) + SzSite 2 L j * SzSite 2 L (j + 1)
noncomputable def akltBondProjSite (L : ℕ) (j : ZMod L) : SpinOp 2 L :=
  (1 / 3 : ℂ) • (1 : SpinOp 2 L) + (1 / 2 : ℂ) • sDotBond L j + (1 / 6 : ℂ) • (sDotBond L j * sDotBond L j)
noncomputable def H_AKLT (L : ℕ) [NeZero L] : SpinOp 2 L := ∑ j : ZMod L, akltBondProjSite L j

/-- Lift a `9 × 9` two-site rational matrix `M` to bond `(j, j + 1)`. -/
def liftBondMat {L : ℕ} (M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ) (j : ZMod L) : SpinOp 2 L where
  toFun ψ c := ∑ q : Fin 3 × Fin 3, (M (c j, c (j + 1)) q : ℂ) * ψ (Function.update (Function.update c j q.1) (j + 1) q.2)
  map_add' ψ φ := funext fun c => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a ψ := funext fun c => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma update_pair_idem {L : ℕ} (hL : 2 ≤ L) (j : ZMod L) (c : SpinCfg 2 L) (q r : Fin 3 × Fin 3) :
    Function.update (Function.update (Function.update (Function.update c j q.1) (j + 1) q.2) j r.1) (j + 1) r.2 =
      Function.update (Function.update c j r.1) (j + 1) r.2 := by
  have hjne := zmod_ne_add_one hL j
  funext x; by_cases hx1 : x = j + 1 <;> by_cases hx0 : x = j <;> simp [hx0, hx1, hjne]

private lemma liftBondMat_mul {L : ℕ} (hL : 2 ≤ L)
    (M N : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ) (j : ZMod L) :
    liftBondMat M j * liftBondMat N j = liftBondMat (M * N) j := by
  have hjne := zmod_ne_add_one hL j
  apply spinOp_ext; intro ψ c
  simp only [Module.End.mul_apply, liftBondMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply]
  have hpair : ∀ q : Fin 3 × Fin 3, ((Function.update (Function.update c j q.1) (j + 1) q.2) j,
      (Function.update (Function.update c j q.1) (j + 1) q.2) (j + 1)) = q := fun q => by simp [Function.update_of_ne hjne]
  calc ∑ q, (M (c j, c (j + 1)) q : ℂ) * ∑ r, (N _ r : ℂ) * ψ _
      = ∑ q, ∑ r, (M (c j, c (j + 1)) q : ℂ) * (N q r : ℂ) * ψ (Function.update (Function.update c j r.1) (j + 1) r.2) :=
        Finset.sum_congr rfl fun q _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [hpair q, update_pair_idem hL j c q r]; ring
    _ = ∑ r, ((∑ q, M (c j, c (j + 1)) q * N q r : ℚ) : ℂ) * ψ (Function.update (Function.update c j r.1) (j + 1) r.2) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_mul]; push_cast; rfl

private lemma sDotBond_eq_liftBondMat {L : ℕ} (hL : 2 ≤ L) (j : ZMod L) :
    sDotBond L j = liftBondMat (sDotMatZ.map (Int.cast : ℤ → ℚ)) j := by
  have hjne := zmod_ne_add_one hL j
  apply spinOp_ext; intro ψ c
  have hxy : sDotBond L j = (1 / 2 : ℂ) • (SpSite 2 L j * SmSite 2 L (j + 1) + SmSite 2 L j * SpSite 2 L (j + 1)) +
      SzSite 2 L j * SzSite 2 L (j + 1) := by unfold sDotBond; rw [← xyBond, xyBond_eq_SpSm]
  rw [hxy]
  have hmain : ∀ (a b : Fin 3), c j = a → c (j + 1) = b →
      ((1 / 2 : ℂ) • (SpSite 2 L j * SmSite 2 L (j + 1) + SmSite 2 L j * SpSite 2 L (j + 1)) +
        SzSite 2 L j * SzSite 2 L (j + 1)) ψ c = liftBondMat (sDotMatZ.map (Int.cast : ℤ → ℚ)) j ψ c := fun a b ha hb => by
    have h1 : ∀ x : Fin 3, Function.update c j x (j + 1) = b := fun x => by rw [Function.update_of_ne hjne.symm, hb]
    have hself : Function.update (Function.update c j a) (j + 1) b = c := by rw [← ha, ← hb]; simp
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, SzSite_apply, SpSite, SmSite, liftSite, SpOp, SmOp,
      liftBondMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply, sDotMatZ,
      Fintype.sum_prod_type, Fin.sum_univ_three, h1, ha, hb]
    fin_cases a <;> fin_cases b <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hself;
       simp [hself, szVal, sqrt2_sq_C, ← mul_assoc]; try ring)
  exact hmain (c j) (c (j + 1)) rfl rfl

/-- Exact matrix representation `akltBondProjSite L j = liftBondMat p2Mat j`. -/
lemma akltBondProjSite_eq_liftBondMat {L : ℕ} (hL : 2 ≤ L) (j : ZMod L) :
    akltBondProjSite L j = liftBondMat p2Mat j := by
  let sQ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ := sDotMatZ.map (Int.cast : ℤ → ℚ)
  have h1 : (1 : SpinOp 2 L) = liftBondMat 1 j := spinOp_ext fun ψ c => by
    simp only [Module.End.one_apply, liftBondMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_apply]
    rw [Finset.sum_eq_single (c j, c (j + 1)) (fun q _ hq => by simp [hq.symm]) (by simp)]; simp
  have hp2 : ∀ p q, (p2Mat p q : ℂ) = (1 / 3 : ℂ) * ((1 : Matrix _ _ ℚ) p q : ℂ) +
      (1 / 2 : ℂ) * (sQ p q : ℂ) + (1 / 6 : ℂ) * ((sQ * sQ) p q : ℂ) := fun p q => by
    have h6 := congrFun (congrFun p2Mat6Z_eq p) q
    have h6Q : (p2Mat6Z p q : ℚ) = 2 * (1 : Matrix _ _ ℚ) p q + 3 * sQ p q + (sQ * sQ) p q := by
      simp only [sQ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.map_apply, Matrix.one_apply] at h6 ⊢
      have hc := congrArg (Int.cast : ℤ → ℚ) h6; push_cast at hc; simpa using hc
    unfold p2Mat; rw [h6Q]; push_cast; ring
  unfold akltBondProjSite; rw [sDotBond_eq_liftBondMat hL j, liftBondMat_mul hL, h1]
  apply spinOp_ext; intro ψ c
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    liftBondMat, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by rw [hp2]; ring

theorem akltBondProjSite_idempotent {L : ℕ} (hL : 2 ≤ L) (j : ZMod L) :
    akltBondProjSite L j * akltBondProjSite L j = akltBondProjSite L j := by
  have hp2sq : p2Mat * p2Mat = p2Mat := by
    ext p q
    have hQ : (∑ r, (p2Mat6Z p r : ℚ) * (p2Mat6Z r q : ℚ)) = 6 * (p2Mat6Z p q : ℚ) := by
      exact_mod_cast congrFun (congrFun p2Mat6Z_sq p) q
    simp only [Matrix.mul_apply, p2Mat]
    rw [show ∑ r, (p2Mat6Z p r : ℚ) / 6 * ((p2Mat6Z r q : ℚ) / 6) =
      (∑ r, (p2Mat6Z p r : ℚ) * (p2Mat6Z r q : ℚ)) / 36 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring, hQ]; ring
  rw [akltBondProjSite_eq_liftBondMat hL j, liftBondMat_mul hL, hp2sq]

theorem innerProd_akltBondProjSite_herm {L : ℕ} (hL : 2 ≤ L) [NeZero L] (j : ZMod L)
    (ψ φ : SpinHilb 2 L) : innerProd (akltBondProjSite L j ψ) φ = innerProd ψ (akltBondProjSite L j φ) := by
  have hjne := zmod_ne_add_one hL j
  rw [akltBondProjSite_eq_liftBondMat hL j]
  have hcancel : ∀ (c : SpinCfg 2 L) (q : Fin 3 × Fin 3),
      Function.update (Function.update (Function.update (Function.update c j q.1) (j + 1) q.2) j (c j)) (j + 1) (c (j + 1)) = c := fun c q => by
    rw [update_pair_idem hL j c q (c j, c (j + 1))]; simp
  let swap : SpinCfg 2 L × (Fin 3 × Fin 3) ≃ SpinCfg 2 L × (Fin 3 × Fin 3) :=
    { toFun := fun x => (Function.update (Function.update x.1 j x.2.1) (j + 1) x.2.2, (x.1 j, x.1 (j + 1)))
      invFun := fun x => (Function.update (Function.update x.1 j x.2.1) (j + 1) x.2.2, (x.1 j, x.1 (j + 1)))
      left_inv := fun ⟨c, q⟩ => Prod.ext (hcancel c q) (by simp [Function.update_of_ne hjne])
      right_inv := fun ⟨c, q⟩ => Prod.ext (hcancel c q) (by simp [Function.update_of_ne hjne]) }
  have hsym : ∀ p q : Fin 3 × Fin 3, p2Mat p q = p2Mat q p := fun p q =>
    congrArg (fun z : ℤ => (z : ℚ) / 6) (congrFun (congrFun p2Mat6Z_transpose q) p)
  unfold innerProd liftBondMat; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  calc ∑ c, star (∑ q, (p2Mat (c j, c (j + 1)) q : ℂ) * ψ (Function.update (Function.update c j q.1) (j + 1) q.2)) * φ c
      = ∑ x : SpinCfg 2 L × (Fin 3 × Fin 3),
          (p2Mat (x.1 j, x.1 (j + 1)) x.2 : ℂ) * star (ψ (Function.update (Function.update x.1 j x.2.1) (j + 1) x.2.2)) * φ x.1 := by
        rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun c _ => by
          rw [star_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ => by rw [star_mul', Complex.star_def, map_ratCast]
    _ = ∑ x : SpinCfg 2 L × (Fin 3 × Fin 3), (p2Mat x.2 (x.1 j, x.1 (j + 1)) : ℂ) * star (ψ x.1) *
            φ (Function.update (Function.update x.1 j x.2.1) (j + 1) x.2.2) := by
        rw [← Equiv.sum_comp swap]; exact Finset.sum_congr rfl fun ⟨c, q⟩ _ => by simp [swap, Function.update_of_ne hjne, hcancel c q]
    _ = ∑ c, star (ψ c) * ∑ q, (p2Mat (c j, c (j + 1)) q : ℂ) * φ (Function.update (Function.update c j q.1) (j + 1) q.2) := by
        rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun c _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by rw [hsym]; ring

/-- Positive semidefiniteness of `H_AKLT`: `0 ≤ Re ⟨ψ, H_AKLT L ψ⟩` for every state `ψ`. -/
theorem H_AKLT_nonneg {L : ℕ} (hL : 2 ≤ L) [NeZero L] (ψ : SpinHilb 2 L) :
    0 ≤ (innerProd ψ (H_AKLT L ψ)).re := by
  unfold H_AKLT; rw [LinearMap.sum_apply, innerProd_sum_right, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  have hid : akltBondProjSite L j ψ = akltBondProjSite L j (akltBondProjSite L j ψ) := by
    simpa [Module.End.mul_apply] using congrArg (fun T : SpinOp 2 L => T ψ) (akltBondProjSite_idempotent hL j).symm
  rw [hid, ← innerProd_akltBondProjSite_herm hL j, innerProd_self_eq_normSq, Complex.ofReal_re]
  exact normSq_nonneg _

private lemma p2Mat_annihilates_akltA (s : Fin 3 × Fin 3) :
    ∑ t : Fin 3 × Fin 3, (p2Mat s t : ℂ) • (akltA t.1 * akltA t.2) = 0 := by
  have h00 : akltA 0 * akltA 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [akltA]
  have h22 : akltA 2 * akltA 2 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [akltA]
  have h10 : akltA 0 * akltA 1 + akltA 1 * akltA 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [akltA]
  have h21 : akltA 1 * akltA 2 + akltA 2 * akltA 1 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [akltA]
  have h20 : (1 / 6 : ℂ) • (akltA 0 * akltA 2) + (1 / 3 : ℂ) • (akltA 1 * akltA 1) + (1 / 6 : ℂ) • (akltA 2 * akltA 0) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [akltA, sqrt2_sq_C] <;> ring
  have h20' : (1 / 3 : ℂ) • (akltA 0 * akltA 2) + (2 / 3 : ℂ) • (akltA 1 * akltA 1) + (1 / 3 : ℂ) • (akltA 2 * akltA 0) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [akltA, sqrt2_sq_C] <;> ring
  rcases s with ⟨s1, s2⟩
  rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_three, p2Mat, p2Mat6Z]
  fin_cases s1 <;> fin_cases s2 <;> norm_num <;>
    first | exact h00 | exact h22 | exact h20 | exact h20' | (rw [← smul_add, h10, smul_zero]) | (rw [← smul_add, h21, smul_zero])

/-- Exact frustration-free annihilation: `P^{(2)}_{j, j+1} |AKLT_L⟩ = 0` for every bond `j`. -/
theorem akltBondProjSite_akltState_eq_zero {L : ℕ} (hL : 2 ≤ L) [NeZero L] (j : ZMod L) :
    akltBondProjSite L j (akltState L) = 0 := by
  rw [akltBondProjSite_eq_liftBondMat hL j]
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
  have h0 : liftBondMat p2Mat (0 : ZMod (n + 2)) (akltState (n + 2)) = 0 := by
    funext c; simp only [liftBondMat, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_add]
    set Mrest : Matrix (Fin 2) (Fin 2) ℂ :=
      ((List.finRange n).map fun k : Fin n => akltA (c ((k.val + 2 : ℕ) : ZMod (n + 2)))).prod
    have hprod : ∀ q : Fin 3 × Fin 3,
        akltProd (n + 2) (Function.update (Function.update c 0 q.1) 1 q.2) = (akltA q.1 * akltA q.2) * Mrest := fun q => by
      have : Fact (1 < n + 2) := ⟨by omega⟩
      have hlist2 : List.finRange (n + 2) =
          ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: (List.finRange n).map (fun k : Fin n => ⟨k.val + 2, by omega⟩) := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_; rcases i with _ | _ | i <;> simp
      unfold akltProd
      rw [hlist2, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← Matrix.mul_assoc, List.map_map]
      simp only [Nat.cast_zero, Nat.cast_one, Function.update_of_ne (zero_ne_one : (0 : ZMod (n + 2)) ≠ 1), Function.update_self]
      congr 1; congr 1; refine List.map_congr_left fun k _ => ?_
      have hk0 : ((k.val + 2 : ℕ) : ZMod (n + 2)) ≠ 0 := fun h => by
        have hv := ZMod.val_natCast_of_lt (n := n + 2) (by omega : k.val + 2 < n + 2); rw [h, ZMod.val_zero] at hv; omega
      have hk1 : ((k.val + 2 : ℕ) : ZMod (n + 2)) ≠ 1 := fun h => by
        have hv := ZMod.val_natCast_of_lt (n := n + 2) (by omega : k.val + 2 < n + 2); rw [h, ZMod.val_one] at hv; omega
      rw [Function.comp_apply, Function.update_of_ne hk1, Function.update_of_ne hk0]
    have hterm : ∀ q : Fin 3 × Fin 3,
        (p2Mat (c 0, c 1) q : ℂ) * akltState (n + 2) (Function.update (Function.update c 0 q.1) 1 q.2) =
          (((p2Mat (c 0, c 1) q : ℂ) • (akltA q.1 * akltA q.2)) * Mrest).trace := fun q => by
      rw [akltState, hprod q, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl fun q _ => hterm q, ← Matrix.trace_sum, ← Finset.sum_mul,
      p2Mat_annihilates_akltA, Matrix.zero_mul, Matrix.trace_zero]
  have hcov : ∀ k : ZMod (n + 2), transOp 2 (n + 2) * liftBondMat p2Mat k =
      liftBondMat p2Mat (k + 1) * transOp 2 (n + 2) := fun k => spinOp_ext fun ψ c => by
    simp only [Module.End.mul_apply, transOp, liftBondMat, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun q _ => ?_; congr 2; funext x
    by_cases hx1 : x = k + 1
    · subst x; simp [Function.update_self]
    · by_cases hx0 : x = k
      · subst x; simp [Function.update_of_ne (zmod_ne_add_one hL k), Function.update_of_ne (zmod_ne_add_one hL (k + 1))]
      · have h1 : x + 1 ≠ k + 1 + 1 := fun h => hx1 (by linear_combination h)
        have h0 : x + 1 ≠ k + 1 := fun h => hx0 (by linear_combination h)
        simp [Function.update_of_ne hx1, Function.update_of_ne hx0, Function.update_of_ne h1, Function.update_of_ne h0]
  have hnat : ∀ k : ℕ, liftBondMat p2Mat (k : ZMod (n + 2)) (akltState (n + 2)) = 0 := fun k => by
    induction k with
    | zero => rw [Nat.cast_zero]; exact h0
    | succ k ih =>
      have hstep := congrArg (fun T : SpinOp 2 (n + 2) => T (akltState (n + 2))) (hcov (k : ZMod (n + 2)))
      simp only [Module.End.mul_apply, akltState_trans_inv (n + 2), ih, map_zero] at hstep
      rw [Nat.cast_succ]; exact hstep.symm
  rw [← ZMod.natCast_zmod_val j]; exact hnat j.val

/-- **Exact Zero-Energy AKLT Ground State:** `H_AKLT L |AKLT_L⟩ = 0` and `E(ψ) ≥ 0` for all `ψ`. -/
theorem akltState_is_zero_energy_ground_state {L : ℕ} (hL : 2 ≤ L) [NeZero L] :
    H_AKLT L (akltState L) = 0 ∧ ∀ ψ : SpinHilb 2 L, 0 ≤ (innerProd ψ (H_AKLT L ψ)).re :=
  ⟨by unfold H_AKLT; simp [LinearMap.sum_apply, akltBondProjSite_akltState_eq_zero hL], H_AKLT_nonneg hL⟩

/-! ### 3. Exact `4 × 4` Transfer Matrix, Norm `3^L + 3 (-1)^L`, and Exponential Correlation Decay -/

/-- Conjugate Kronecker product `(M^* ⊗ N)_{(a,b), (a',b')} = star (M a a') * N b b'`. -/
def kronConj (M N : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => star (M p.1 q.1) * N p.2 q.2
private lemma kronConj_one : kronConj 1 1 = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [kronConj]
private lemma kronConj_mul (M₁ M₂ N₁ N₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kronConj (M₁ * M₂) (N₁ * N₂) = kronConj M₁ N₁ * kronConj M₂ N₂ := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp only [kronConj, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_add, star_mul']; ring
private lemma kronConj_trace (M N : Matrix (Fin 2) (Fin 2) ℂ) : (kronConj M N).trace = star M.trace * N.trace := by
  simp only [Matrix.trace, Matrix.diag, kronConj, Fintype.sum_prod_type, Fin.sum_univ_two, star_add]; ring

/-- Site-dressed, undressed (`E_AKLT`), and `S^z`-dressed (`E_z`) `4 × 4` AKLT transfer matrices. -/
noncomputable def transferMat (w : Fin 3 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ s : Fin 3, w s • kronConj (akltA s) (akltA s)
noncomputable def E_AKLT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := transferMat (fun _ => 1)
noncomputable def E_z : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := transferMat (fun s => (szVal 2 s : ℂ))

/-- Closed-form `n`-th power of `E_AKLT` (eigenvalues `3, -1, -1, -1`) and `E_z` helpers. -/
noncomputable def akltPowMat (n : ℕ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun p q =>
  if p = (0, 0) ∧ q = (0, 0) ∨ p = (1, 1) ∧ q = (1, 1) then ((3 : ℂ) ^ n + (-1 : ℂ) ^ n) / 2
  else if p = (0, 0) ∧ q = (1, 1) ∨ p = (1, 1) ∧ q = (0, 0) then ((3 : ℂ) ^ n - (-1 : ℂ) ^ n) / 2
  else if p = (0, 1) ∧ q = (0, 1) ∨ p = (1, 0) ∧ q = (1, 0) then (-1 : ℂ) ^ n else 0
private def ezMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun p q =>
  if p = (0, 0) ∧ q = (1, 1) then 2 else if p = (1, 1) ∧ q = (0, 0) then -2 else 0
private def ezPowMat (n : ℕ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun p q =>
  if p = (0, 0) ∧ q = (0, 0) then (3 : ℂ) ^ n - (-1 : ℂ) ^ n
  else if p = (0, 0) ∧ q = (1, 1) then (3 : ℂ) ^ n + (-1 : ℂ) ^ n
  else if p = (1, 1) ∧ q = (0, 0) then -((3 : ℂ) ^ n + (-1 : ℂ) ^ n)
  else if p = (1, 1) ∧ q = (1, 1) then -((3 : ℂ) ^ n - (-1 : ℂ) ^ n) else 0

private lemma E_AKLT_eq : E_AKLT = akltPowMat 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp only [E_AKLT, transferMat, Fin.sum_univ_three, Matrix.sum_apply, Matrix.smul_apply, kronConj]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [akltPowMat, akltA, sqrt2_sq_C] <;> norm_num
private lemma E_z_eq : E_z = ezMat := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp only [E_z, transferMat, Fin.sum_univ_three, Matrix.sum_apply, Matrix.smul_apply, kronConj]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> (simp [ezMat, akltA, szVal, sqrt2_sq_C]; try norm_num)
private lemma E_AKLT_pow (n : ℕ) : E_AKLT ^ n = akltPowMat n := by
  induction n with
  | zero => ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [akltPowMat]
  | succ n ih =>
    rw [pow_succ, ih, E_AKLT_eq]; ext ⟨a, b⟩ ⟨c, d⟩; simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [akltPowMat] <;> ring

private lemma transfer_prod_eq_sum : ∀ (n : ℕ) (w : Fin n → Fin 3 → ℂ),
    ((List.finRange n).map fun j => transferMat (w j)).prod =
      ∑ f : Fin n → Fin 3, (∏ j : Fin n, w j (f j)) •
        kronConj ((List.finRange n).map fun j => akltA (f j)).prod ((List.finRange n).map fun j => akltA (f j)).prod
  | 0, w => by simp [kronConj_one]
  | n + 1, w => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    have ih := transfer_prod_eq_sum n (fun j => w j.succ)
    change transferMat (w 0) * ((List.finRange n).map fun j => transferMat (w j.succ)).prod = _
    rw [ih]; unfold transferMat; rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← kronConj_mul]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3)) _ _ fun ⟨s, g⟩ => by
      simp [Fin.prod_univ_succ, Function.comp_def]

private lemma aklt_weighted_sum_eq_trace {L : ℕ} [NeZero L] (w : Fin L → Fin 3 → ℂ) :
    (∑ c : SpinCfg 2 L, (∏ j : Fin L, w j (c (j.val : ZMod L))) * star (akltState L c) * akltState L c) =
      (((List.finRange L).map fun j => transferMat (w j)).prod).trace := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rw [transfer_prod_eq_sum (n + 1) w, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hfn : ∀ j : Fin (n + 1), c (j.val : ZMod (n + 1)) = c j := fun j =>
    congrArg c (ZMod.natCast_zmod_val (show ZMod (n + 1) from j))
  simp only [Matrix.trace_smul, smul_eq_mul, kronConj_trace, akltState, akltProd, hfn, mul_assoc]

/-- **Exact AKLT State Norm:** `⟨AKLT_L, AKLT_L⟩ = 3^L + 3 (-1)^L` for every `L ≥ 1`. -/
theorem akltState_norm_sq (L : ℕ) [NeZero L] :
    innerProd (akltState L) (akltState L) = (3 : ℂ) ^ L + 3 * (-1 : ℂ) ^ L := by
  have h1 := aklt_weighted_sum_eq_trace (L := L) (fun _ _ => 1)
  have hprod : ((List.finRange L).map fun _ : Fin L => transferMat (fun _ => 1)).prod = E_AKLT ^ L := by
    rw [List.map_const', List.length_finRange, List.prod_replicate]; rfl
  rw [hprod, E_AKLT_pow] at h1
  have htr : (akltPowMat L).trace = (3 : ℂ) ^ L + 3 * (-1 : ℂ) ^ L := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, akltPowMat]; norm_num; ring
  rw [htr] at h1; simpa [innerProd] using h1

/-- Nonvanishing of the periodic AKLT state for every `L ≥ 2`. -/
theorem akltState_ne_zero {L : ℕ} (hL : 2 ≤ L) [NeZero L] : akltState L ≠ 0 := by
  intro h0; have h := akltState_norm_sq L
  rw [h0, innerProd_self_eq_normSq, show normSq (0 : SpinHilb 2 L) = 0 by simp [normSq]] at h
  have hR : (0 : ℝ) = (3 : ℝ) ^ L + 3 * (-1 : ℝ) ^ L :=
    Complex.ofReal_injective (by simpa [show ((3 : ℝ) ^ L + 3 * (-1 : ℝ) ^ L : ℂ) =
      (3 : ℂ) ^ L + 3 * (-1 : ℂ) ^ L by push_cast; rfl] using h)
  have h3 : (9 : ℝ) ≤ (3 : ℝ) ^ L := by linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hL]
  have hm : (-1 : ℝ) ≤ (-1 : ℝ) ^ L := by
    rcases Nat.even_or_odd L with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, pow_mul]; norm_num
    · rw [pow_add, pow_mul]; norm_num
  linarith

private lemma trace_Ez_pow_Ez_pow (a b : ℕ) :
    (E_z * E_AKLT ^ a * E_z * E_AKLT ^ b).trace = -4 * ((3 : ℂ) ^ b * (-1 : ℂ) ^ a + (3 : ℂ) ^ a * (-1 : ℂ) ^ b) := by
  rw [E_AKLT_pow a, E_AKLT_pow b, E_z_eq]
  have hmul : ∀ n : ℕ, ezMat * akltPowMat n = ezPowMat n := fun n => by
    ext ⟨i, j⟩ ⟨k, l⟩; simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [ezMat, akltPowMat, ezPowMat] <;> ring
  rw [Matrix.mul_assoc (ezMat * akltPowMat a) ezMat (akltPowMat b), hmul a, hmul b]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ezPowMat]
  norm_num; ring

/-- **Exact Finite-Size AKLT Spin–Spin Correlation:** for every `L ≥ 2` and `1 ≤ r < L`,
`⟨S^z_0 S^z_r⟩_L = (4 / 3) ((-1/3)^r + (-1/3)^(L - r)) / (1 + 3 (-1/3)^L)`. -/
theorem aklt_sz_correlation_exact {L r : ℕ} (hL : 2 ≤ L) [NeZero L] (hr1 : 1 ≤ r) (hrL : r < L) :
    innerProd (akltState L) (SzSite 2 L 0 (SzSite 2 L (r : ZMod L) (akltState L))) /
      innerProd (akltState L) (akltState L) =
      (4 / 3 : ℂ) * ((-1 / 3 : ℂ) ^ r + (-1 / 3 : ℂ) ^ (L - r)) / (1 + 3 * (-1 / 3 : ℂ) ^ L) := by
  let w : Fin L → Fin 3 → ℂ := fun j s => if j.val = 0 ∨ j.val = r then (szVal 2 s : ℂ) else 1
  have hnum : innerProd (akltState L) (SzSite 2 L 0 (SzSite 2 L (r : ZMod L) (akltState L))) =
      (((List.finRange L).map fun j => transferMat (w j)).prod).trace := by
    rw [← aklt_weighted_sum_eq_trace w]; unfold innerProd
    refine Finset.sum_congr rfl fun c _ => ?_; simp only [SzSite_apply]
    have h0r : (⟨0, by omega⟩ : Fin L) ≠ ⟨r, hrL⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    have hprod : (∏ j : Fin L, w j (c (j.val : ZMod L))) = (szVal 2 (c 0) : ℂ) * (szVal 2 (c (r : ZMod L)) : ℂ) := by
      rw [Finset.prod_eq_mul (⟨0, by omega⟩ : Fin L) (⟨r, hrL⟩ : Fin L) h0r
        (fun j _ hj => by
          have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
          have hjr : j.val ≠ r := fun h => hj.2 (Fin.ext h)
          simp only [w, hj0, hjr, or_self, ↓reduceIte]) (by simp) (by simp)]
      simp [w]
    rw [hprod]; ring
  have hlist : ((List.finRange L).map fun j => transferMat (w j)) =
      ([E_z] ++ List.replicate (r - 1) E_AKLT) ++ ([E_z] ++ List.replicate (L - r - 1) E_AKLT) := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    have hiL : i < L := by simpa using hi1
    simp only [List.getElem_map, List.getElem_finRange]
    have hlenA : ([E_z] ++ List.replicate (r - 1) E_AKLT).length = r := by simp; omega
    by_cases hlt : i < r
    · rw [List.getElem_append_left (by omega : i < ([E_z] ++ List.replicate (r - 1) E_AKLT).length)]
      by_cases h0 : i = 0
      · subst i; simp [w, E_z]
      · rw [List.getElem_append_right (by simp; omega)]; simp [w, E_AKLT, show ¬ (i = 0 ∨ i = r) by omega]
    · rw [List.getElem_append_right (by omega : ([E_z] ++ List.replicate (r - 1) E_AKLT).length ≤ i)]; simp only [hlenA]
      by_cases heq : i = r
      · subst i; simp [w, E_z]
      · rw [List.getElem_append_right (by simp; omega)]; simp [w, E_AKLT, show ¬ (i = 0 ∨ i = r) by omega]
  rw [hlist, List.prod_append, List.prod_append, List.prod_append, List.prod_singleton,
    List.prod_replicate, List.prod_replicate, ← Matrix.mul_assoc, trace_Ez_pow_Ez_pow (r - 1) (L - r - 1)] at hnum
  rw [hnum, akltState_norm_sq L]
  have hden : (3 : ℂ) ^ L + 3 * (-1 : ℂ) ^ L ≠ 0 := fun h0 => akltState_ne_zero hL (by
    have h := akltState_norm_sq L; rw [h0, innerProd_self_eq_normSq] at h
    exact (normSq_eq_zero_iff _).mp (Complex.ofReal_eq_zero.mp h))
  have hdivpow : ∀ k : ℕ, (-1 / 3 : ℂ) ^ k * (3 : ℂ) ^ k = (-1 : ℂ) ^ k := fun k => by rw [← mul_pow]; norm_num
  have hkey1 : (3 : ℂ) ^ L * (1 + 3 * (-1 / 3 : ℂ) ^ L) = (3 : ℂ) ^ L + 3 * (-1 : ℂ) ^ L := by linear_combination 3 * hdivpow L
  have hden2 : (1 : ℂ) + 3 * (-1 / 3 : ℂ) ^ L ≠ 0 := fun h0 => hden (by rw [← hkey1, h0, mul_zero])
  have hkey2 : (3 : ℂ) ^ L * ((4 / 3 : ℂ) * ((-1 / 3 : ℂ) ^ r + (-1 / 3 : ℂ) ^ (L - r))) =
      -4 * ((3 : ℂ) ^ (L - r - 1) * (-1 : ℂ) ^ (r - 1) + (3 : ℂ) ^ (r - 1) * (-1 : ℂ) ^ (L - r - 1)) := by
    have hLsplit : (3 : ℂ) ^ L = (3 : ℂ) ^ r * (3 : ℂ) ^ (L - r) := by rw [← pow_add, Nat.add_sub_of_le hrL.le]
    have hp1 : (3 : ℂ) ^ (L - r - 1) * 3 = (3 : ℂ) ^ (L - r) := by rw [← pow_succ, show L - r - 1 + 1 = L - r by omega]
    have hp2 : (-1 : ℂ) ^ (r - 1) * (-1) = (-1 : ℂ) ^ r := by rw [← pow_succ, show r - 1 + 1 = r by omega]
    have hp3 : (3 : ℂ) ^ (r - 1) * 3 = (3 : ℂ) ^ r := by rw [← pow_succ, show r - 1 + 1 = r by omega]
    have hp4 : (-1 : ℂ) ^ (L - r - 1) * (-1) = (-1 : ℂ) ^ (L - r) := by rw [← pow_succ, show L - r - 1 + 1 = L - r by omega]
    have h3 : (3 : ℂ) ^ L * ((-1 / 3 : ℂ) ^ r + (-1 / 3 : ℂ) ^ (L - r)) =
        (3 : ℂ) ^ (L - r) * (-1 : ℂ) ^ r + (3 : ℂ) ^ r * (-1 : ℂ) ^ (L - r) := by
      rw [hLsplit]; linear_combination (3 : ℂ) ^ (L - r) * hdivpow r + (3 : ℂ) ^ r * hdivpow (L - r)
    linear_combination (4 / 3 : ℂ) * h3 - (4 / 3 : ℂ) * (-1 : ℂ) ^ r * hp1 -
      4 * (3 : ℂ) ^ (L - r - 1) * hp2 - (4 / 3 : ℂ) * (-1 : ℂ) ^ (L - r) * hp3 - 4 * (3 : ℂ) ^ (r - 1) * hp4
  rw [div_eq_div_iff hden hden2, ← hkey1, ← hkey2]; ring

/-- Real finite-size AKLT spin–spin correlation function `⟨S^z_0 S^z_r⟩_L`. -/
noncomputable def akltSzCorr (L r : ℕ) : ℝ :=
  (4 / 3 : ℝ) * ((-1 / 3 : ℝ) ^ r + (-1 / 3 : ℝ) ^ (L - r)) / (1 + 3 * (-1 / 3 : ℝ) ^ L)

/-- **Exact Thermodynamic Limit & Exponential Decay (`ξ = 1 / log 3`)** of the AKLT correlation. -/
theorem aklt_sz_correlation_tendsto (r : ℕ) :
    Filter.Tendsto (fun L => akltSzCorr L r) Filter.atTop (nhds ((4 / 3 : ℝ) * (-1 / 3 : ℝ) ^ r)) ∧
    |(4 / 3 : ℝ) * (-1 / 3 : ℝ) ^ r| = (4 / 3 : ℝ) * Real.exp (-(r : ℝ) * Real.log 3) := by
  have ht0 : Filter.Tendsto (fun L : ℕ => (-1 / 3 : ℝ) ^ L) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hnum : Filter.Tendsto (fun L : ℕ => (4 / 3 : ℝ) * ((-1 / 3 : ℝ) ^ r + (-1 / 3 : ℝ) ^ (L - r)))
      Filter.atTop (nhds ((4 / 3 : ℝ) * ((-1 / 3 : ℝ) ^ r + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add (ht0.comp (Filter.tendsto_sub_atTop_nat r)))
  have hden : Filter.Tendsto (fun L : ℕ => 1 + 3 * (-1 / 3 : ℝ) ^ L) Filter.atTop (nhds (1 + 3 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul ht0)
  refine ⟨?_, ?_⟩
  · have hdiv := hnum.div hden (by norm_num : (1 : ℝ) + 3 * 0 ≠ 0)
    rw [show ((4 / 3 : ℝ) * ((-1 / 3 : ℝ) ^ r + 0)) / (1 + 3 * 0) = (4 / 3 : ℝ) * (-1 / 3 : ℝ) ^ r by ring] at hdiv
    exact hdiv
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), abs_pow,
      show |(-1 / 3 : ℝ)| = (3 : ℝ)⁻¹ by norm_num, neg_mul, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 3), inv_pow]

/-! ### 4. Exact Projective `ℤ₂ × ℤ₂` SPT Edge-Mode Anomaly and Master Theorem -/

/-- Virtual bond-space Pauli matrices `σ_x, σ_z, σ_y` and physical spin-1 `π`-rotations `R_x, R_z`. -/
def pauliX2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliZ2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def pauliY2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def rotX1 : LocalOp 2 where
  toFun v m := -v ⟨2 - m.val, by omega⟩
  map_add' u v := funext fun m => by simp only [Pi.add_apply]; ring
  map_smul' a v := funext fun m => by simp
def rotZ1 : LocalOp 2 where
  toFun v m := (if m.val = 1 then (1 : ℂ) else -1) * v m
  map_add' u v := funext fun m => by simp [mul_add]
  map_smul' a v := funext fun m => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
/-- Projective representation `V : ℤ₂ × ℤ₂ → M₂(ℂ)` and 2-cocycle `ω` on the AKLT edge space. -/
def bondRep (g : ZMod 2 × ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if g.1 = 0 then (if g.2 = 0 then 1 else pauliZ2) else (if g.2 = 0 then pauliX2 else pauliY2)
def akltCocycle (g h : ZMod 2 × ZMod 2) : ℂ :=
  if g = (0, 1) ∧ h = (1, 0) ∨ g = (1, 0) ∧ h = (1, 1) ∨ g = (1, 1) ∧ h = (0, 1) then Complex.I
  else if g = (1, 0) ∧ h = (0, 1) ∨ g = (1, 1) ∧ h = (1, 0) ∨ g = (0, 1) ∧ h = (1, 1) then -Complex.I
  else 1

/-- **Exact Projective `ℤ₂ × ℤ₂` SPT Edge-Mode Anomaly:**
physical `π`-rotations `R_x, R_z` form a commuting linear `ℤ₂ × ℤ₂` symmetry, intertwine the AKLT
MPS tensors via conjugation by `σ_x, σ_z`, yet `σ_x σ_z = -(σ_z σ_x)` realizes the unique
nontrivial projective class in `H²(ℤ₂ × ℤ₂, ℂˣ) ≃ ℤ₂`. -/
theorem aklt_spt_projective_z2xz2 :
    (rotX1 * rotX1 = 1 ∧ rotZ1 * rotZ1 = 1 ∧ rotX1 * rotZ1 = rotZ1 * rotX1) ∧
    (∀ s : Fin 3, pauliX2 * akltA s * pauliX2 = -akltA ⟨2 - s.val, by omega⟩) ∧
    (∀ s : Fin 3, pauliZ2 * akltA s * pauliZ2 = (if s.val = 1 then (1 : ℂ) else -1) • akltA s) ∧
    pauliX2 * pauliZ2 = -(pauliZ2 * pauliX2) ∧
    (∀ g h : ZMod 2 × ZMod 2, bondRep g * bondRep h = akltCocycle g h • bondRep (g + h)) ∧
    ¬ ∃ α : ZMod 2 × ZMod 2 → ℂ, (∀ g, α g ≠ 0) ∧
        ∀ g h, akltCocycle g h = α g * α h / α (g + h) := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by fin_cases x; exact Or.inl rfl; exact Or.inr rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact localOp_ext fun v m => by fin_cases m <;> simp [rotX1]
  · exact localOp_ext fun v m => by fin_cases m <;> simp [rotZ1]
  · exact localOp_ext fun v m => by fin_cases m <;> simp [rotX1, rotZ1]
  · intro s; fin_cases s <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, akltA, Matrix.mul_apply, Fin.sum_univ_two])
  · intro s; fin_cases s <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ2, akltA, Matrix.mul_apply, Fin.sum_univ_two])
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, pauliZ2, Matrix.mul_apply, Fin.sum_univ_two]
  · intro ⟨g1, g2⟩ ⟨h1, h2⟩
    rcases hz2 g1 with rfl | rfl <;> rcases hz2 g2 with rfl | rfl <;>
      rcases hz2 h1 with rfl | rfl <;> rcases hz2 h2 with rfl | rfl <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [bondRep, akltCocycle, pauliX2, pauliZ2, pauliY2, Matrix.mul_apply, Fin.sum_univ_two, h10, h11])
  · rintro ⟨α, _, hcob⟩
    have heq : akltCocycle (1, 0) (0, 1) = akltCocycle (0, 1) (1, 0) := by
      rw [hcob (1, 0) (0, 1), hcob (0, 1) (1, 0), add_comm (1, 0) (0, 1), mul_comm (α (1, 0))]
    simp [akltCocycle, h10] at heq
    exact Complex.I_ne_zero (by linear_combination -heq / 2)

/-- **Master Theorem (1+1D LSM vs. Haldane-Phase AKLT):**
combines half-odd-integer LSM (`Odd d`), integer-spin twist commutation (`Even d`), and the exact
spin-1 (`d = 2`) AKLT zero-energy ground state with exponential decay (`ξ = 1 / log 3`) and
projective `ℤ₂ × ℤ₂` SPT edge-mode anomaly. -/
theorem lsm_and_aklt_haldane_master :
    (∀ d : ℕ, Odd d → ∀ Δ : ℝ,
      ¬ ∃ γ : ℝ, 0 < γ ∧
        ∀ (L : ℕ) (_hL : 2 ≤ L) (_heven : Even L) [NeZero L] (ψ : SpinHilb d L) (μ : ℂ),
          normSq ψ = 1 → SzTot d L ψ = 0 → transOp d L ψ = μ • ψ →
          ∀ φ : SpinHilb d L, normSq φ = 1 → innerProd ψ φ = 0 →
            γ ≤ (innerProd φ (H_XXZ d L Δ φ) - innerProd ψ (H_XXZ d L Δ ψ)).re) ∧
    (∀ (L : ℕ) (_hL : 2 ≤ L) [NeZero L],
      akltState L ≠ 0 ∧ transOp 2 L (akltState L) = akltState L ∧ SzTot 2 L (akltState L) = 0 ∧
      transOp 2 L (lsmTwist 2 L 1 (akltState L)) = lsmTwist 2 L 1 (transOp 2 L (akltState L)) ∧
      H_AKLT L (akltState L) = 0 ∧ (∀ ψ : SpinHilb 2 L, 0 ≤ (innerProd ψ (H_AKLT L ψ)).re) ∧
      innerProd (akltState L) (akltState L) = (3 : ℂ) ^ L + 3 * (-1 : ℂ) ^ L) ∧
    (∀ r : ℕ, Filter.Tendsto (fun L => akltSzCorr L r) Filter.atTop (nhds ((4 / 3 : ℝ) * (-1 / 3 : ℝ) ^ r)) ∧
      |(4 / 3 : ℝ) * (-1 / 3 : ℝ) ^ r| = (4 / 3 : ℝ) * Real.exp (-(r : ℝ) * Real.log 3)) ∧
    (pauliX2 * pauliZ2 = -(pauliZ2 * pauliX2) ∧
      ¬ ∃ α : ZMod 2 × ZMod 2 → ℂ, (∀ g, α g ≠ 0) ∧
        ∀ g h, akltCocycle g h = α g * α h / α (g + h)) := by
  refine ⟨fun d hd Δ => lsm_no_uniform_gap_half_integer hd Δ, ?_, aklt_sz_correlation_tendsto, ?_⟩
  · intro L hL _
    exact ⟨akltState_ne_zero hL, akltState_trans_inv L, akltState_szTot_zero L,
      lsm_twist_commutes_of_even (⟨1, rfl⟩ : Even 2) 1 (akltState_szTot_zero L),
      (akltState_is_zero_energy_ground_state hL).1, (akltState_is_zero_energy_ground_state hL).2,
      akltState_norm_sq L⟩
  · have h := aklt_spt_projective_z2xz2
    exact ⟨h.2.2.2.1, h.2.2.2.2.2⟩

end EverythingIsALie.GeneralizedSymmetries.AKLT
