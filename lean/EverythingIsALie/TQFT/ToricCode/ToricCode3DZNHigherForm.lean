/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.TQFT.ToricCode.ToricCode3DZNSpectrum

/-!
# 3+1D `ℤ_N` Higher-Form Symmetries, Mixed `ℤ_N⁽¹⁾ × ℤ_N⁽²⁾` 't Hooft Anomaly (`N³ ∣ dim`), and Master Theorem

Constructs on every periodic cubic 3-torus `T³(Lx, Ly, Lz)` (`N ≥ 2`, `Lx, Ly, Lz ≥ 2`):

1. **Tight Excitation Witnesses:** Electric-dipole eigenstate at `E₀ + 2` (tightening `Δ = 2`)
   and 4-plaquette magnetic flux-loop eigenstate at `E₀ + 4`.
2. **Higher-Form Operators & Exact Mixed 't Hooft Anomaly:** The 3 electric 1-form Wilson loops
   `W_0, W_1, W_2` and 3 magnetic 2-form 't Hooft surfaces `Σ_0, Σ_1, Σ_2`, proved unitary, of exact
   order `N`, commuting with `H_3D_ZN`, mutually commuting within each family, and obeying the exact
   3+1D Weyl–Heisenberg mixed anomaly `W_i * Σ_j = (if i = j then ω_N else 1) • (Σ_j * W_i)`.
3. **Universal Anomaly-Matching Obstruction (`N^k ∣ dim`, specializing to `N³ ∣ dim`):** Pure
   linear algebra proving that every invariant subspace of `(W_i, Σ_j)` — and in particular every
   eigenspace `ker (H_3D_ZN - E • 1)` at every energy `E ∈ ℂ` — has dimension divisible by `N ^ 3`.
4. **Concrete `ℤ_2, ℤ_3` (`SU(3)` center), `ℤ_4, ℤ_5` Benchmarks & Master Theorem.**
-/

namespace EverythingIsALie.TQFT.ToricCode3DZN

section HigherFormAndMaster
variable {N Lx Ly Lz : ℕ} [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-! ### 1. Tight Excitation Witnesses (`E₀ + 2` Electric Dipole & `E₀ + 4` Magnetic Flux Loop) -/

omit [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma sum_ite_mem_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (ψ : Hilb3D N Lx Ly Lz) :
    (∑ i : ι, if i ∈ S then (0 : Hilb3D N Lx Ly Lz) else ψ) =
      ((Fintype.card ι : ℂ) - (S.card : ℂ)) • ψ := by
  have hfilt : (∑ i : ι, if i ∈ S then (0 : Hilb3D N Lx Ly Lz) else ψ) =
      ∑ i ∈ Finset.univ.filter (fun i : ι => i ∉ S), ψ := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [h]
  have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) (fun i => i ∈ S) (fun _ => (1 : ℂ))
  have hfeq : Finset.univ.filter (fun i : ι => i ∈ S) = S := by ext i; simp
  simp only [hfeq, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at htot
  rw [hfilt, Finset.sum_const, ← Nat.cast_smul_eq_nsmul (R := ℂ)]; congr 1; linear_combination htot

/-- **Tightness Witness for Exact Spectral Gap `Δ = 2` (Electric Dipole Excitation):**
Applying `clockOp (basisCfg ((0,0,0), 0))` to `gsVec3DZN 0 0 0` yields a nonzero excited
eigenstate with exact energy `E₀ + 2`. -/
theorem spectral_gap_attained (hN : 2 ≤ N) (hLx : 2 ≤ Lx) :
    ∃ ψ : Hilb3D N Lx Ly Lz, ψ ≠ 0 ∧ ψ ∉ groundSpace3DZN N Lx Ly Lz ∧
      H_3D_ZN N Lx Ly Lz ψ = ((groundEnergy3DZN Lx Ly Lz + 2 : ℝ) : ℂ) • ψ := by
  classical
  let e₀ : E Lx Ly Lz := ((0, 0, 0), 0); let ψ₀ : Hilb3D N Lx Ly Lz := gsVec3DZN 0 0 0
  have hmem := gsVec3DZN_mem_groundSpace (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) 0 0 0
  let ψ : Hilb3D N Lx Ly Lz := clockOp (basisCfg e₀) ψ₀
  have hψne : ψ ≠ 0 := fun h => by
    have h0 := congrFun h (canonFlat 0 0 0)
    have hcf : canonFlat (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) 0 0 0 e₀ = 0 := by simp [canonFlat, e₀]
    simp [ψ, ψ₀, clockOp_apply, dot_basisCfg_left, hcf, chi_zero, gsVec3DZN, d1_canonFlat,
      holX_canonFlat, holY_canonFlat, holZ_canonFlat] at h0
  have h01 : ((0 : ZMod Lx), (0 : ZMod Ly), (0 : ZMod Lz)) ≠ (1, 0, 0) := fun h =>
    zmod_one_ne_zero hLx (congrArg Prod.fst h).symm
  let dipSet : Finset (V Lx Ly Lz) := {(0, 0, 0), (1, 0, 0)}
  have hd0_val : ∀ (v : V Lx Ly Lz) (k : ZMod N),
      d0 (Pi.single v k) e₀ = (if v = (1, 0, 0) then k else 0) - (if v = (0, 0, 0) then k else 0) := by
    intro v k; simp only [d0, e₀, step, zero_add]
    by_cases hv1 : v = (1, 0, 0)
    · subst hv1; simp [zmod_one_ne_zero hLx]
    · by_cases hv0 : v = (0, 0, 0)
      · subst hv0; simp [(zmod_one_ne_zero hLx).symm]
      · simp [hv1, hv0]
  have hstar : ∀ v : V Lx Ly Lz, starProj N Lx Ly Lz v ψ = if v ∈ dipSet then 0 else ψ := fun v => by
    have hshift : ∀ k : ZMod N, starShift v k ψ = chi N (-d0 (Pi.single v k) e₀) • ψ := fun k => by
      change ((starShift v k * clockOp (basisCfg e₀)) : Op3D N Lx Ly Lz) ψ₀ = _
      rw [starShift, ketShift_mul_clockOp, dot_basisCfg_left]
      change chi N (-d0 (Pi.single v k) e₀) • clockOp (basisCfg e₀) (starShift v k ψ₀) = _
      rw [show starShift v k ψ₀ = ψ₀ from by
        calc starShift v k ψ₀ = (starShift v k * starProj N Lx Ly Lz v) ψ₀ := by rw [Module.End.mul_apply, hmem.1 v]
          _ = ψ₀ := by rw [starShift_mul_starProj, hmem.1 v]]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp only [starProj, LinearMap.smul_apply, LinearMap.sum_apply, hshift, ← Finset.sum_smul, smul_smul]
    by_cases hv0 : v = (0, 0, 0)
    · subst hv0; rw [if_pos (by simp [dipSet]),
        show (∑ k : ZMod N, chi N (-d0 (Pi.single (0, 0, 0) k) e₀)) = 0 by
          simp only [hd0_val, h01, ↓reduceIte, zero_sub, neg_neg]; exact sum_chi hN, mul_zero, zero_smul]
    · by_cases hv1 : v = (1, 0, 0)
      · subst hv1; rw [if_pos (by simp [dipSet]),
          show (∑ k : ZMod N, chi N (-d0 (Pi.single (1, 0, 0) k) e₀)) = 0 by
            simp only [hd0_val, h01.symm, ↓reduceIte, sub_zero]
            exact (Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun _ => rfl).trans (sum_chi hN), mul_zero, zero_smul]
      · rw [if_neg (by simp [dipSet, hv0, hv1]),
          show (∑ k : ZMod N, chi N (-d0 (Pi.single v k) e₀)) = (N : ℂ) by simp [hd0_val, hv0, hv1, chi_zero, ZMod.card],
          show (1 : ℂ) / (N : ℂ) * (N : ℂ) = 1 by field_simp [hN0], one_smul]
  have hplaq : ∀ p : P Lx Ly Lz, plaqProj N Lx Ly Lz p ψ = ψ := fun p => by
    have hcomm : plaqProj N Lx Ly Lz p * clockOp (basisCfg e₀) = clockOp (basisCfg e₀) * plaqProj N Lx Ly Lz p :=
      op3D_ext fun φ A => by simp only [Module.End.mul_apply, plaqProj_apply, clockOp_apply]; split_ifs <;> ring
    change ((plaqProj N Lx Ly Lz p * clockOp (basisCfg e₀)) : Op3D N Lx Ly Lz) ψ₀ = _
    rw [hcomm]; change clockOp (basisCfg e₀) (plaqProj N Lx Ly Lz p ψ₀) = _; rw [hmem.2 p]
  have hnot : ψ ∉ groundSpace3DZN N Lx Ly Lz := fun h => by
    have h0 := h.1 (0, 0, 0); rw [hstar (0, 0, 0), if_pos (by simp [dipSet])] at h0; exact hψne h0.symm
  refine ⟨ψ, hψne, hnot, ?_⟩
  have hcard2 : dipSet.card = 2 := Finset.card_pair h01
  rw [H_3D_ZN, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  simp_rw [hstar, hplaq, sum_ite_mem_zero, hcard2]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (R := ℂ)]
  ext A; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, card_V_eq, card_P_eq,
    groundEnergy3DZN]; push_cast; ring

/-- **Magnetic Flux-Loop Excitation Witness (`E = E₀ + 4`):**
Applying `ketShift (basisCfg ((0,0,0), 0))` to `gsVec3DZN 0 0 0` creates a 4-plaquette magnetic
flux loop with exact energy `E₀ + 4`. -/
theorem magnetic_loop_excited_state (hN : 2 ≤ N) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    ∃ ψ : Hilb3D N Lx Ly Lz, ψ ≠ 0 ∧ ψ ∉ groundSpace3DZN N Lx Ly Lz ∧
      H_3D_ZN N Lx Ly Lz ψ = ((groundEnergy3DZN Lx Ly Lz + 4 : ℝ) : ℂ) • ψ := by
  classical
  let e₀ : E Lx Ly Lz := ((0, 0, 0), 0); let ψ₀ : Hilb3D N Lx Ly Lz := gsVec3DZN 0 0 0
  have hmem := gsVec3DZN_mem_groundSpace (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) 0 0 0
  let ψ : Hilb3D N Lx Ly Lz := ketShift (basisCfg e₀) ψ₀
  have hψne : ψ ≠ 0 := fun h => by
    have h0 := congrFun h (canonFlat 0 0 0 + basisCfg e₀)
    simp [ψ, ψ₀, ketShift_apply, gsVec3DZN, d1_canonFlat, holX_canonFlat, holY_canonFlat,
      holZ_canonFlat] at h0
  have hstar : ∀ v : V Lx Ly Lz, starProj N Lx Ly Lz v ψ = ψ := fun v => by
    have hcomm : starProj N Lx Ly Lz v * ketShift (basisCfg e₀) = ketShift (basisCfg e₀) * starProj N Lx Ly Lz v := by
      unfold starProj; rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ => ketShift_comm _ _
    change ((starProj N Lx Ly Lz v * ketShift (basisCfg e₀)) : Op3D N Lx Ly Lz) ψ₀ = _
    rw [hcomm]; change ketShift (basisCfg e₀) (starProj N Lx Ly Lz v ψ₀) = _; rw [hmem.1 v]
  let p₁ : P Lx Ly Lz := ((0, 0, 0), 1); let p₂ : P Lx Ly Lz := ((0, 0, -1), 1)
  let p₃ : P Lx Ly Lz := ((0, 0, 0), 2); let p₄ : P Lx Ly Lz := ((0, -1, 0), 2)
  let loopSet : Finset (P Lx Ly Lz) := {p₁, p₂, p₃, p₄}
  have h1N : (1 : ZMod N) ≠ 0 := zmod_one_ne_zero hN
  have hm1N : (-1 : ZMod N) ≠ 0 := neg_ne_zero.mpr h1N
  have hneg1y : (-1 : ZMod Ly) ≠ 0 := fun h => zmod_one_ne_zero hLy (by linear_combination -h)
  have hneg1z : (-1 : ZMod Lz) ≠ 0 := fun h => zmod_one_ne_zero hLz (by linear_combination -h)
  have hd1_e0 : ∀ p : P Lx Ly Lz, d1 (basisCfg (N := N) e₀) p ≠ 0 ↔ p ∈ loopSet := by
    intro ⟨⟨x, y, z⟩, d⟩; fin_cases d
    · simp [d1, plaqDirs, step, basisCfg, e₀, loopSet, p₁, p₂, p₃, p₄]
    · have hz1 : z + 1 = 0 ↔ z = -1 := ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
      simp only [d1, plaqDirs, step, basisCfg, e₀, loopSet, p₁, p₂, p₃, p₄, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      by_cases h0 : x = 0 ∧ y = 0 ∧ z = 0
      · rcases h0 with ⟨rfl, rfl, rfl⟩; simp [hm1N, zmod_one_ne_zero hLz]
      · by_cases h1 : x = 0 ∧ y = 0 ∧ z = -1
        · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [h1N, hneg1z]
        · have hnot1 : ¬ (x = 0 ∧ y = 0 ∧ z + 1 = 0) := fun h => h1 ⟨h.1, h.2.1, hz1.mp h.2.2⟩
          simp [h0, h1, hnot1, Pi.single_eq_of_ne]
    · have hy1 : y + 1 = 0 ↔ y = -1 := ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
      simp only [d1, plaqDirs, step, basisCfg, e₀, loopSet, p₁, p₂, p₃, p₄, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      by_cases h0 : x = 0 ∧ y = 0 ∧ z = 0
      · rcases h0 with ⟨rfl, rfl, rfl⟩; simp [h1N, zmod_one_ne_zero hLy]
      · by_cases h1 : x = 0 ∧ y = -1 ∧ z = 0
        · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [hm1N, hneg1y]
        · have hnot1 : ¬ (x = 0 ∧ y + 1 = 0 ∧ z = 0) := fun h => h1 ⟨h.1, hy1.mp h.2.1, h.2.2⟩
          simp [h0, h1, hnot1, Pi.single_eq_of_ne]
  have hplaq : ∀ p : P Lx Ly Lz, plaqProj N Lx Ly Lz p ψ = if p ∈ loopSet then 0 else ψ := fun p => by
    funext A; simp only [plaqProj_apply]
    by_cases hflat : IsFlat (A - basisCfg e₀)
    · have hd1A : d1 A p = d1 (basisCfg e₀) p := by
        have h := congrFun (d1_sub A (basisCfg e₀)) p; rw [hflat] at h; exact sub_eq_zero.mp h.symm
      rw [hd1A]; by_cases hp : p ∈ loopSet
      · rw [if_pos hp, if_neg ((hd1_e0 p).mpr hp)]; rfl
      · rw [if_neg hp, if_pos (not_not.mp fun h => hp ((hd1_e0 p).mp h))]
    · have h0 : ψ A = 0 := by simp [ψ, ψ₀, ketShift_apply, gsVec3DZN, hflat]
      by_cases hp : p ∈ loopSet <;> simp [hp, h0]
  have hcard4 : loopSet.card = 4 := by
    simp only [loopSet]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [p₃, p₄, hneg1y.symm]
    · simp [p₂, p₃, p₄]
    · simp [p₁, p₂, p₃, p₄, hneg1z.symm]
  have hnot : ψ ∉ groundSpace3DZN N Lx Ly Lz := fun h => by
    have h0 := h.2 p₁; rw [hplaq p₁, if_pos (by simp [loopSet])] at h0; exact hψne h0.symm
  refine ⟨ψ, hψne, hnot, ?_⟩
  rw [H_3D_ZN, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  simp_rw [hstar, hplaq, sum_ite_mem_zero, hcard4]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (R := ℂ)]
  ext A; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, card_V_eq, card_P_eq, groundEnergy3DZN]; push_cast; ring

/-! ### 2. Electric 1-Form Wilson Loops `W_i`, Magnetic 2-Form 't Hooft Surfaces `Σ_j`, & Mixed Anomaly -/

/-- Indicator 1-cycles for the three 1-form electric Wilson loops along `x, y, z`. -/
def loopVec : Fin 3 → Cfg3D N Lx Ly Lz
  | 0 => fun | ((_, y, z), 0) => if y = 0 ∧ z = 0 then 1 else 0 | _ => 0
  | 1 => fun | ((x, _, z), 1) => if x = 0 ∧ z = 0 then 1 else 0 | _ => 0
  | 2 => fun | ((x, y, _), 2) => if x = 0 ∧ y = 0 then 1 else 0 | _ => 0
/-- Indicator dual 2-tori for the three 2-form magnetic 't Hooft surfaces `S_{yz}, S_{zx}, S_{xy}`. -/
def surfVec : Fin 3 → Cfg3D N Lx Ly Lz
  | 0 => fun | ((x, _, _), 0) => if x = 0 then 1 else 0 | _ => 0
  | 1 => fun | ((_, y, _), 1) => if y = 0 then 1 else 0 | _ => 0
  | 2 => fun | ((_, _, z), 2) => if z = 0 then 1 else 0 | _ => 0
/-- Electric 1-form Wilson-loop operators `W_0, W_1, W_2`. -/
noncomputable def wilsonOp (i : Fin 3) : Op3D N Lx Ly Lz := clockOp (loopVec i)
/-- Magnetic 2-form 't Hooft surface operators `Σ_0, Σ_1, Σ_2`. -/
def thooftOp (j : Fin 3) : Op3D N Lx Ly Lz := ketShift (surfVec j)

omit [NeZero N] in
private lemma dot_loopVec_0 (A : Cfg3D N Lx Ly Lz) : dot (loopVec 0) A = holX A := by
  unfold dot holX; rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_three]
  simp only [loopVec, zero_mul, add_zero, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (0 : ZMod Ly) (fun y _ hy => Finset.sum_eq_zero fun z _ => by simp [hy]) (by simp),
    Finset.sum_eq_single (0 : ZMod Lz) (fun z _ hz => by simp [hz]) (by simp)]; simp
omit [NeZero N] in
private lemma dot_loopVec_1 (A : Cfg3D N Lx Ly Lz) : dot (loopVec 1) A = holY A := by
  unfold dot holY; rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_three]
  simp only [loopVec, zero_mul, zero_add, add_zero, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : ZMod Lx) (fun x _ hx => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => by simp [hx]) (by simp)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (0 : ZMod Lz) (fun z _ hz => by simp [hz]) (by simp)]; simp
omit [NeZero N] in
private lemma dot_loopVec_2 (A : Cfg3D N Lx Ly Lz) : dot (loopVec 2) A = holZ A := by
  unfold dot holZ; rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_three]
  simp only [loopVec, zero_mul, zero_add, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : ZMod Lx) (fun x _ hx => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => by simp [hx]) (by simp),
    Finset.sum_eq_single (0 : ZMod Ly) (fun y _ hy => Finset.sum_eq_zero fun z _ => by simp [hy]) (by simp)]
  exact Finset.sum_congr rfl fun z _ => by simp
omit [NeZero N] in
lemma dot_loopVec_surfVec (i j : Fin 3) :
    dot (loopVec (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) i) (surfVec j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [dot_loopVec_0, dot_loopVec_1, dot_loopVec_2, holX, holY, holZ, surfVec]
omit [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz] in
lemma d1_surfVec (j : Fin 3) : d1 (surfVec (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) j) = 0 := by
  funext ⟨⟨x, y, z⟩, d⟩; fin_cases j <;> fin_cases d <;> simp only [d1, plaqDirs, step, surfVec, Pi.zero_apply] <;> ring
theorem wilsonOp_unitary (i : Fin 3) (ψ φ : Hilb3D N Lx Ly Lz) :
    innerProd (wilsonOp i ψ) (wilsonOp i φ) = innerProd ψ φ := innerProd_clockOp_unitary _ _ _
theorem thooftOp_unitary (j : Fin 3) (ψ φ : Hilb3D N Lx Ly Lz) :
    innerProd (thooftOp j ψ) (thooftOp j φ) = innerProd ψ φ := innerProd_ketShift_unitary _ _ _
theorem wilsonOp_pow_card (i : Fin 3) : wilsonOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) i ^ N = 1 :=
  clockOp_pow_card _
omit [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz] in
theorem thooftOp_pow_card (j : Fin 3) : thooftOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) j ^ N = 1 :=
  ketShift_pow_card _

/-- Exact order `N` of `W_i`: `W_i ^ m ≠ 1` for every `0 < m < N`. -/
theorem wilsonOp_pow_ne_one (i : Fin 3) {m : ℕ} (hm0 : 0 < m) (hmN : m < N) :
    wilsonOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) i ^ m ≠ 1 := by
  intro heq
  have hpt := congrFun (LinearMap.congr_fun heq (fun _ => (1 : ℂ))) (surfVec i)
  rw [wilsonOp, clockOp_pow, clockOp_apply, dot_nsmul_left, dot_loopVec_surfVec, if_pos rfl,
    mul_one, Module.End.one_apply, mul_one, chi, ZMod.val_natCast_of_lt hmN] at hpt
  exact absurd ((omega_pow_eq_one_iff hmN).mp hpt) (by omega)

omit [NeZero N] in
/-- Exact order `N` of `Σ_j`: `Σ_j ^ m ≠ 1` for every `0 < m < N`. -/
theorem thooftOp_pow_ne_one (j : Fin 3) {m : ℕ} (hm0 : 0 < m) (hmN : m < N) :
    thooftOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) j ^ m ≠ 1 := by
  intro heq
  let δ₀ : Hilb3D N Lx Ly Lz := fun A => if A = 0 then 1 else 0
  have hpt := congrFun (LinearMap.congr_fun heq δ₀) (m • surfVec j)
  rw [thooftOp, ketShift_pow, ketShift_apply, sub_self, Module.End.one_apply] at hpt
  have hne : m • surfVec (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) j ≠ 0 := fun h0 => by
    have he := congrFun h0 ((0, 0, 0), j)
    have h1 : surfVec (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) j ((0, 0, 0), j) = 1 := by
      fin_cases j <;> simp [surfVec]
    simp only [Pi.smul_apply, h1, nsmul_eq_mul, mul_one, Pi.zero_apply] at he
    have hval := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hmN, ZMod.val_zero] at hval; omega
  simp only [δ₀, ↓reduceIte, if_neg hne] at hpt; exact one_ne_zero hpt

theorem wilsonOp_comm (i j : Fin 3) :
    wilsonOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) i * wilsonOp j = wilsonOp j * wilsonOp i :=
  clockOp_comm _ _
omit [NeZero N] [NeZero Lx] [NeZero Ly] [NeZero Lz] in
theorem thooftOp_comm (i j : Fin 3) :
    thooftOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) i * thooftOp j = thooftOp j * thooftOp i :=
  ketShift_comm _ _

theorem wilsonOp_comm_H_3D_ZN (i : Fin 3) :
    wilsonOp i * H_3D_ZN N Lx Ly Lz = H_3D_ZN N Lx Ly Lz * wilsonOp i := by
  refine comm_H_3D_ZN (wilsonOp i) (fun v => ?_) (fun p => ?_)
  · unfold starProj; rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    rw [wilsonOp, starShift, clockOp_mul_ketShift]
    have h0 : dot (loopVec (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) i) (d0 (Pi.single v k)) = 0 := by
      fin_cases i
      · exact (dot_loopVec_0 _).trans (holX_d0 _)
      · exact (dot_loopVec_1 _).trans (holY_d0 _)
      · exact (dot_loopVec_2 _).trans (holZ_d0 _)
    rw [h0, chi_zero, one_smul]
  · refine op3D_ext fun ψ A => ?_
    simp only [Module.End.mul_apply, wilsonOp, clockOp_apply, plaqProj_apply]; split_ifs <;> ring

theorem thooftOp_comm_H_3D_ZN (j : Fin 3) :
    thooftOp j * H_3D_ZN N Lx Ly Lz = H_3D_ZN N Lx Ly Lz * thooftOp j := by
  refine comm_H_3D_ZN (thooftOp j) (fun v => ?_) (fun p => ?_)
  · unfold starProj; rw [mul_smul_comm, smul_mul_assoc, Finset.sum_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ => ketShift_comm _ _
  · refine op3D_ext fun ψ A => ?_
    simp only [Module.End.mul_apply, thooftOp, ketShift_apply, plaqProj_apply, d1_sub, d1_surfVec, sub_zero]

/-- **Exact 3+1D Mixed `ℤ_N⁽¹⁾ × ℤ_N⁽²⁾` 't Hooft Anomaly:**
`W_i * Σ_j = (if i = j then ω_N else 1) • (Σ_j * W_i)` for all `i, j : Fin 3` and `N ≥ 2`. -/
theorem wilsonOp_mul_thooftOp (hN : 2 ≤ N) (i j : Fin 3) :
    wilsonOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) i * thooftOp j =
      (if i = j then omega N else 1) • (thooftOp j * wilsonOp i) := by
  rw [wilsonOp, thooftOp, clockOp_mul_ketShift, dot_loopVec_surfVec]
  split_ifs <;> simp [chi_one hN, chi_zero]

/-! ### 3. Pure Linear Algebra Anomaly-Matching Obstruction (`N^k ∣ dim`, specializing to `N³ ∣ dim`) -/

private lemma geom_sum_root_zero {M : ℕ} {z : ℂ} (hzM : z ^ M = 1) (hz1 : z ≠ 1) :
    ∑ j : Fin M, z ^ j.val = 0 := by
  have h1 : (z - 1) * ∑ j : Fin M, z ^ j.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range, mul_comm, geom_sum_mul, hzM, sub_self]
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hz1)

private lemma mul_pow_of_clock_shift {W : Type*} [AddCommGroup W] [Module ℂ W]
    {A B : Module.End ℂ W} {ζ : ℂ} (hAB : A * B = ζ • (B * A)) (m : ℕ) :
    A * B ^ m = (ζ ^ m) • (B ^ m * A) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hAB, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

private lemma restrict_pow_val {W : Type*} [AddCommGroup W] [Module ℂ W] {U : Submodule ℂ W}
    (T : Module.End ℂ W) (hT : ∀ v ∈ U, T v ∈ U) (m : ℕ) (v : U) :
    (((T.restrict hT) ^ m) v).1 = (T ^ m) v.1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]; exact congrArg T ih

/-- One clock–shift pair `(A, B)` of order `M ≥ 2` with primitive root `ζ` (`A B = ζ B A`) splits
`W` into `M` isomorphic eigenspaces, giving `finrank ℂ W = M * finrank ℂ (ker (A - 1))`. -/
theorem finrank_eq_mul_ker_sub_one_of_clock_shift {M : ℕ} [NeZero M]
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    {A B : Module.End ℂ W} {ζ : ℂ}
    (hζM : ζ ^ M = 1) (hζprim : ∀ m : ℕ, 0 < m → m < M → ζ ^ m ≠ 1)
    (hAM : A ^ M = 1) (hBM : B ^ M = 1) (hAB : A * B = ζ • (B * A)) :
    Module.finrank ℂ W = M * Module.finrank ℂ (LinearMap.ker (A - 1)) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hζ0 : ζ ≠ 0 := fun h0 => by rw [h0, zero_pow (NeZero.ne M)] at hζM; norm_num at hζM
  have hζinvM : (ζ⁻¹) ^ M = 1 := by rw [inv_pow, hζM, inv_one]
  let Eig : Fin M → Submodule ℂ W := fun r => LinearMap.ker (A - (ζ ^ r.val) • 1)
  have hmemEig : ∀ r (v : W), v ∈ Eig r ↔ A v = (ζ ^ r.val) • v := fun r v => by
    simp [Eig, LinearMap.mem_ker, sub_eq_zero]
  have hApow : ∀ r (v : W), v ∈ Eig r → ∀ j : ℕ, (A ^ j) v = (ζ ^ r.val) ^ j • v := fun r v hv j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, (hmemEig r v).mp hv, smul_smul, pow_succ]
  let Proj : Fin M → Module.End ℂ W :=
    fun r => ((M : ℂ)⁻¹) • ∑ j : Fin M, (ζ⁻¹ ^ r.val) ^ j.val • (A ^ j.val)
  have hProj_mem : ∀ r (v : W), Proj r v ∈ Eig r := fun r v => (hmemEig r _).mpr <| by
    have hA_sum : A * ∑ j : Fin M, (ζ⁻¹ ^ r.val) ^ j.val • (A ^ j.val) =
        (ζ ^ r.val) • ∑ j : Fin M, (ζ⁻¹ ^ r.val) ^ j.val • (A ^ j.val) := by
      have hmul : ∀ j : ℕ, A * ((ζ⁻¹ ^ r.val) ^ j • A ^ j) =
          (ζ ^ r.val) • ((ζ⁻¹ ^ r.val) ^ (j + 1) • A ^ (j + 1)) := fun j => by
        rw [mul_smul_comm, ← pow_succ', smul_smul]; congr 1
        rw [pow_succ', ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow, one_mul]
      rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => hmul j.val, ← Finset.smul_sum]; congr 1
      let f : ℕ → Module.End ℂ W := fun j => (ζ⁻¹ ^ r.val) ^ j • A ^ j
      have hf : f M = f 0 := by
        dsimp only [f]; rw [← pow_mul, mul_comm r.val, pow_mul, hζinvM, one_pow, hAM, pow_zero, pow_zero]
      rw [Fin.sum_univ_eq_sum_range (fun j => f (j + 1)) M, Fin.sum_univ_eq_sum_range f M]
      have h1 := Finset.sum_range_succ' f M; have h2 := Finset.sum_range_succ f M
      rw [hf] at h2; exact add_right_cancel (h1.symm.trans h2)
    have hAP : A * Proj r = (ζ ^ r.val) • Proj r := by
      simp only [Proj, mul_smul_comm, hA_sum]; rw [smul_comm]
    exact LinearMap.congr_fun hAP v
  have hProj_eig : ∀ r s (v : W), v ∈ Eig s → Proj r v = if r = s then v else 0 := fun r s v hv => by
    have hev : Proj r v = ((M : ℂ)⁻¹ * ∑ j : Fin M, (ζ⁻¹ ^ r.val * ζ ^ s.val) ^ j.val) • v := by
      simp only [Proj, LinearMap.smul_apply, LinearMap.sum_apply, hApow s v hv, smul_smul,
        ← Finset.sum_smul, mul_pow]
    rw [hev]
    by_cases hrs : r = s
    · subst hrs
      have h1 : ζ⁻¹ ^ r.val * ζ ^ r.val = 1 := by rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow]
      rw [if_pos rfl]
      simp only [h1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, inv_mul_cancel₀ hM0, one_smul]
    · rw [if_neg hrs]
      have hzM : (ζ⁻¹ ^ r.val * ζ ^ s.val) ^ M = 1 := by
        rw [mul_pow, ← pow_mul, mul_comm r.val, pow_mul, hζinvM, one_pow, one_mul,
          ← pow_mul, mul_comm s.val, pow_mul, hζM, one_pow]
      have hz1 : ζ⁻¹ ^ r.val * ζ ^ s.val ≠ 1 := fun h => by
        have hdiff : ∀ {a b : ℕ}, a < b → b < M → ζ ^ a = ζ ^ b → False := fun {a b} hab hb heq => by
          have h1 : ζ ^ (b - a) = 1 := by
            have hmul := congrArg (ζ⁻¹ ^ a * ·) heq.symm
            rw [show ζ ^ b = ζ ^ a * ζ ^ (b - a) by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)],
              ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ0, one_pow, one_mul] at hmul
            simpa [← mul_pow, inv_mul_cancel₀ hζ0] using hmul
          exact hζprim (b - a) (by omega) (by omega) h1
        have heq : ζ ^ r.val = ζ ^ s.val := by
          calc ζ ^ r.val = ζ ^ r.val * (ζ⁻¹ ^ r.val * ζ ^ s.val) := by rw [h, mul_one]
            _ = ζ ^ s.val := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow, one_mul]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrs) with hlt | hlt
        · exact hdiff hlt s.isLt heq
        · exact hdiff hlt r.isLt heq.symm
      rw [geom_sum_root_zero hzM hz1, mul_zero, zero_smul]
  have hProj_sum : ∑ r : Fin M, Proj r = 1 := by
    simp only [Proj, ← Finset.smul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ j : Fin M, ∑ r : Fin M, (ζ⁻¹ ^ r.val) ^ j.val • (A ^ j.val) =
        if j = ⟨0, hMpos⟩ then (M : ℂ) • (1 : Module.End ℂ W) else 0 := fun j => by
      rw [← Finset.sum_smul]
      simp_rw [show ∀ r : Fin M, (ζ⁻¹ ^ r.val) ^ j.val = (ζ⁻¹ ^ j.val) ^ r.val from fun r => by
        rw [← pow_mul, mul_comm, pow_mul]]
      by_cases hj : j = ⟨0, hMpos⟩
      · subst hj; simp [Finset.sum_const, nsmul_eq_mul]
      · rw [if_neg hj]
        have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun h0 => hj (Fin.ext h0)
        have hzM : (ζ⁻¹ ^ j.val) ^ M = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζinvM, one_pow]
        have hz1 : ζ⁻¹ ^ j.val ≠ 1 := fun h => hζprim j.val hj0 j.isLt <| by
          rw [inv_pow, inv_eq_one] at h; exact h
        rw [geom_sum_root_zero hzM hz1, zero_smul]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ (⟨0, hMpos⟩ : Fin M)]
    simp [smul_smul, inv_mul_cancel₀ hM0]
  let decomp : W ≃ₗ[ℂ] (∀ r : Fin M, Eig r) :=
    { toFun := fun v r => ⟨Proj r v, hProj_mem r v⟩
      map_add' := fun u v => funext fun r => Subtype.ext (map_add (Proj r) u v)
      map_smul' := fun c v => funext fun r => Subtype.ext (map_smul (Proj r) c v)
      invFun := fun f => ∑ r : Fin M, (f r).1
      left_inv := fun v => by dsimp only; rw [← LinearMap.sum_apply, hProj_sum]; rfl
      right_inv := fun f => funext fun r₀ => Subtype.ext <| by
        change Proj r₀ (∑ r : Fin M, (f r).1) = (f r₀).1
        rw [map_sum, Finset.sum_congr rfl fun r _ => hProj_eig r₀ r (f r).1 (f r).2]; simp }
  have hshift_iso : ∀ r : Fin M, Eig ⟨0, hMpos⟩ ≃ₗ[ℂ] Eig r := fun r =>
    { toFun := fun v => ⟨(B ^ r.val) v.1, (hmemEig r _).mpr <| by
        change (A * B ^ r.val) v.1 = _
        rw [mul_pow_of_clock_shift hAB r.val]; simp only [LinearMap.smul_apply, Module.End.mul_apply]
        have h0 := (hmemEig ⟨0, hMpos⟩ v.1).mp v.2; simp only [pow_zero, one_smul] at h0; rw [h0]⟩
      map_add' := fun u v => Subtype.ext (map_add _ u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smul _ c v.1)
      invFun := fun w => ⟨(B ^ (M - r.val)) w.1, (hmemEig ⟨0, hMpos⟩ _).mpr <| by
        change (A * B ^ (M - r.val)) w.1 = _
        rw [mul_pow_of_clock_shift hAB (M - r.val)]; simp only [LinearMap.smul_apply, Module.End.mul_apply]
        rw [(hmemEig r w.1).mp w.2, map_smul, smul_smul, ← pow_add, Nat.sub_add_cancel (le_of_lt r.isLt),
          hζM, pow_zero]⟩
      left_inv := fun v => Subtype.ext <| by
        change (B ^ (M - r.val) * B ^ r.val) v.1 = v.1
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt r.isLt), hBM]; rfl
      right_inv := fun w => Subtype.ext <| by
        change (B ^ r.val * B ^ (M - r.val)) w.1 = w.1
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt r.isLt), hBM]; rfl }
  rw [decomp.finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_congr rfl fun r _ => (hshift_iso r).finrank_eq.symm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    show Eig ⟨0, hMpos⟩ = LinearMap.ker (A - 1) by simp [Eig]]

/-- **General `M^k ∣ dim` Clock–Shift Divisibility Theorem:** any finite-dimensional complex
vector space carrying `k` commuting clock–shift pairs of order `M` with primitive root `ζ`
satisfies `M ^ k ∣ finrank ℂ W`. -/
theorem pow_dvd_finrank_of_clock_shift_pairs {M : ℕ} [NeZero M] {ζ : ℂ}
    (hζM : ζ ^ M = 1) (hζprim : ∀ m : ℕ, 0 < m → m < M → ζ ^ m ≠ 1) :
    ∀ (k : ℕ) {W : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
      (A B : Fin k → Module.End ℂ W),
      (∀ i, A i ^ M = 1) → (∀ i, B i ^ M = 1) →
      (∀ i, A i * B i = ζ • (B i * A i)) →
      (∀ i j, A i * A j = A j * A i) → (∀ i j, B i * B j = B j * B i) →
      (∀ i j, i ≠ j → A i * B j = B j * A i) →
      M ^ k ∣ Module.finrank ℂ W
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => one_dvd _
  | k + 1, W, _, _, _, A, B, hAM, hBM, hAB, hAA, hBB, hABne => by
    let W₁ := LinearMap.ker (A 0 - 1)
    have hstep := finrank_eq_mul_ker_sub_one_of_clock_shift hζM hζprim (hAM 0) (hBM 0) (hAB 0)
    have hpres : ∀ (T : Module.End ℂ W), A 0 * T = T * A 0 → ∀ v ∈ W₁, T v ∈ W₁ :=
      fun T hT v hv => by
        simp only [W₁, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv ⊢
        calc A 0 (T v) = (A 0 * T) v := rfl
          _ = (T * A 0) v := by rw [hT]
          _ = T v := by change T (A 0 v) = T v; rw [hv]
    let A' : Fin k → Module.End ℂ W₁ := fun i => (A i.succ).restrict (hpres (A i.succ) (hAA 0 i.succ))
    let B' : Fin k → Module.End ℂ W₁ :=
      fun i => (B i.succ).restrict (hpres (B i.succ) (hABne 0 i.succ (Fin.succ_ne_zero i).symm))
    have hih : M ^ k ∣ Module.finrank ℂ W₁ :=
      pow_dvd_finrank_of_clock_shift_pairs hζM hζprim k A' B'
        (fun i => LinearMap.ext fun v => Subtype.ext <| by rw [restrict_pow_val, hAM]; rfl)
        (fun i => LinearMap.ext fun v => Subtype.ext <| by rw [restrict_pow_val, hBM]; rfl)
        (fun i => LinearMap.ext fun ⟨v, _⟩ => Subtype.ext <| by
          change (A i.succ * B i.succ) v = ζ • ((B i.succ * A i.succ) v); rw [hAB]; rfl)
        (fun i j => LinearMap.ext fun ⟨v, _⟩ => Subtype.ext <| by
          change (A i.succ * A j.succ) v = (A j.succ * A i.succ) v; rw [hAA])
        (fun i j => LinearMap.ext fun ⟨v, _⟩ => Subtype.ext <| by
          change (B i.succ * B j.succ) v = (B j.succ * B i.succ) v; rw [hBB])
        (fun i j hij => LinearMap.ext fun ⟨v, _⟩ => Subtype.ext <| by
          change (A i.succ * B j.succ) v = (B j.succ * A i.succ) v
          exact congrFun (congrArg DFunLike.coe (hABne i.succ j.succ (Fin.succ_inj.ne.mpr hij))) v)
    rw [hstep, pow_succ']; exact mul_dvd_mul_left M hih

/-- **Universal Anomaly-Matching Obstruction (`N³ ∣ dim`):** Every invariant subspace `U` of
`(W_0, W_1, W_2, Σ_0, Σ_1, Σ_2)` satisfies `(N ^ 3) ∣ Module.finrank ℂ U`. -/
theorem cube_dvd_finrank_invariant_subspace (hN : 2 ≤ N) (U : Submodule ℂ (Hilb3D N Lx Ly Lz))
    (hW : ∀ i, ∀ ψ ∈ U, wilsonOp i ψ ∈ U) (hM : ∀ j, ∀ ψ ∈ U, thooftOp j ψ ∈ U) :
    N ^ 3 ∣ Module.finrank ℂ U := by
  let Wf : Fin 3 → Op3D N Lx Ly Lz := wilsonOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz)
  let Mf : Fin 3 → Op3D N Lx Ly Lz := thooftOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz)
  let A : Fin 3 → Module.End ℂ U := fun i => (Wf i).restrict (hW i)
  let B : Fin 3 → Module.End ℂ U := fun j => (Mf j).restrict (hM j)
  exact pow_dvd_finrank_of_clock_shift_pairs (M := N) (ζ := omega N)
    omega_pow_card (fun m hm0 hmN h => absurd ((omega_pow_eq_one_iff hmN).mp h) (by omega))
    3 A B
    (fun i => LinearMap.ext fun v => Subtype.ext <| by rw [restrict_pow_val, wilsonOp_pow_card]; rfl)
    (fun j => LinearMap.ext fun v => Subtype.ext <| by rw [restrict_pow_val, thooftOp_pow_card]; rfl)
    (fun i => LinearMap.ext fun ⟨v, _⟩ => Subtype.ext <| by
      change (Wf i * Mf i) v = omega N • ((Mf i * Wf i) v)
      have h := wilsonOp_mul_thooftOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) hN i i
      simp only [↓reduceIte] at h; rw [h]; rfl)
    (fun i j => LinearMap.ext fun ⟨v, _⟩ => Subtype.ext <| by
      change (Wf i * Wf j) v = (Wf j * Wf i) v; rw [wilsonOp_comm])
    (fun i j => LinearMap.ext fun ⟨v, _⟩ => Subtype.ext <| by
      change (Mf i * Mf j) v = (Mf j * Mf i) v; rw [thooftOp_comm])
    (fun i j hij => LinearMap.ext fun ⟨v, _⟩ => Subtype.ext <| by
      change (Wf i * Mf j) v = (Mf j * Wf i) v
      have h := wilsonOp_mul_thooftOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) hN i j
      rw [if_neg hij, one_smul] at h; rw [h])

/-- **Universal Eigenspace Degeneracy (`N³ ∣ dim` on EVERY Eigenspace):**
For EVERY energy `E ∈ ℂ`, `(N ^ 3) ∣ Module.finrank ℂ (LinearMap.ker (H_3D_ZN - E • 1))`. -/
theorem cube_dvd_finrank_eigenspace_H_3D_ZN (hN : 2 ≤ N) (E : ℂ) :
    N ^ 3 ∣ Module.finrank ℂ (LinearMap.ker (H_3D_ZN N Lx Ly Lz - E • 1)) := by
  have hinv : ∀ (T : Op3D N Lx Ly Lz), T * H_3D_ZN N Lx Ly Lz = H_3D_ZN N Lx Ly Lz * T →
      ∀ ψ ∈ LinearMap.ker (H_3D_ZN N Lx Ly Lz - E • 1),
        T ψ ∈ LinearMap.ker (H_3D_ZN N Lx Ly Lz - E • 1) := fun T hT ψ hψ => by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero] at hψ ⊢
    calc H_3D_ZN N Lx Ly Lz (T ψ) = (H_3D_ZN N Lx Ly Lz * T) ψ := rfl
      _ = (T * H_3D_ZN N Lx Ly Lz) ψ := by rw [hT]
      _ = T (H_3D_ZN N Lx Ly Lz ψ) := rfl
      _ = E • T ψ := by rw [hψ, map_smul]
  exact cube_dvd_finrank_invariant_subspace hN _
    (fun i => hinv _ (wilsonOp_comm_H_3D_ZN i))
    (fun j => hinv _ (thooftOp_comm_H_3D_ZN j))

/-! ### 4. Concrete Benchmarks (`ℤ₂`, `ℤ₃` / `SU(3)` Center, `ℤ₄`, `ℤ₅`) & Master Theorem -/

/-- `ℤ₂` benchmark (3D Toric Code): exact `8`-fold GSD and `8 ∣ dim` on every eigenspace. -/
theorem benchmark_Z2 (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Module.finrank ℂ (groundSpace3DZN 2 Lx Ly Lz) = 8 ∧
    (∀ E : ℂ, 8 ∣ Module.finrank ℂ (LinearMap.ker (H_3D_ZN 2 Lx Ly Lz - E • 1))) :=
  ⟨finrank_groundSpace3DZN hLx hLy hLz, cube_dvd_finrank_eigenspace_H_3D_ZN (by omega)⟩

/-- `ℤ₃` benchmark (`SU(3)` center `ℤ₃⁽¹⁾ × ℤ₃⁽²⁾`): exact `27`-fold GSD, `27 ∣ dim` on every
eigenspace, and exact gap `Δ = 2`. -/
theorem benchmark_Z3_SU3_center (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Module.finrank ℂ (groundSpace3DZN 3 Lx Ly Lz) = 27 ∧
    (∀ E : ℂ, 27 ∣ Module.finrank ℂ (LinearMap.ker (H_3D_ZN 3 Lx Ly Lz - E • 1))) ∧
    (∀ {ψ : Hilb3D 3 Lx Ly Lz}, ψ ∉ groundSpace3DZN 3 Lx Ly Lz →
      ∀ {E : ℝ}, H_3D_ZN 3 Lx Ly Lz ψ = (E : ℂ) • ψ → groundEnergy3DZN Lx Ly Lz + 2 ≤ E) ∧
    (∃ ψ : Hilb3D 3 Lx Ly Lz, ψ ≠ 0 ∧ ψ ∉ groundSpace3DZN 3 Lx Ly Lz ∧
      H_3D_ZN 3 Lx Ly Lz ψ = ((groundEnergy3DZN Lx Ly Lz + 2 : ℝ) : ℂ) • ψ) :=
  ⟨finrank_groundSpace3DZN hLx hLy hLz,
   cube_dvd_finrank_eigenspace_H_3D_ZN (by omega),
   fun {_} hnot {_} hE => spectral_gap_ge_two hLx hLy hLz hnot hE,
   spectral_gap_attained (by omega) hLx⟩

/-- `ℤ₄` and `ℤ₅` benchmarks: exact `64`-fold and `125`-fold topological GSD on `T³`. -/
theorem benchmark_Z4_Z5 (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Module.finrank ℂ (groundSpace3DZN 4 Lx Ly Lz) = 64 ∧
    Module.finrank ℂ (groundSpace3DZN 5 Lx Ly Lz) = 125 :=
  ⟨finrank_groundSpace3DZN hLx hLy hLz, finrank_groundSpace3DZN hLx hLy hLz⟩

/-- **Master Theorem for All-`N` 3+1D `ℤ_N` Lattice Gauge Theory / 3D Toric Code on `T³(Lx, Ly, Lz)`:**
For every `N ≥ 2` and every `Lx, Ly, Lz ≥ 2`, bundles exact cochain complex identities (`d₁∘d₀ = 0`,
3-cube Bianchi `d₂∘d₁ = 0`), commuting Hermitian projectors, global Gauss's law, `|H¹(T³; ℤ_N)| = N³`,
volume-independent `N³`-fold GSD, unconditional variational spectral gap `Δ = 2` with tight `E₀ + 2`
electric-dipole and `E₀ + 4` magnetic-loop witnesses, exact `ℤ_N⁽¹⁾ × ℤ_N⁽²⁾` mixed 't Hooft anomaly,
and universal `N³ ∣ dim` on every eigenspace. -/
theorem toric_code_3d_zn_higher_form_master (hN : 2 ≤ N) (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    (∀ lam : V Lx Ly Lz → ZMod N, d1 (d0 lam) = 0) ∧
    (∀ A : Cfg3D N Lx Ly Lz, d2 (d1 A) = 0) ∧
    (∀ v p, starProj N Lx Ly Lz v * plaqProj N Lx Ly Lz p = plaqProj N Lx Ly Lz p * starProj N Lx Ly Lz v) ∧
    (Nat.card (H1Torus3D N Lx Ly Lz) = N ^ 3) ∧
    (Module.finrank ℂ (groundSpace3DZN N Lx Ly Lz) = N ^ 3) ∧
    (∀ {ψ : Hilb3D N Lx Ly Lz}, (∀ φ ∈ groundSpace3DZN N Lx Ly Lz, innerProd φ ψ = 0) →
      2 * (innerProd ψ ψ).re ≤
        (innerProd ψ ((H_3D_ZN N Lx Ly Lz - (groundEnergy3DZN Lx Ly Lz : ℂ) • 1) ψ)).re) ∧
    (∃ ψ : Hilb3D N Lx Ly Lz, ψ ≠ 0 ∧ ψ ∉ groundSpace3DZN N Lx Ly Lz ∧
      H_3D_ZN N Lx Ly Lz ψ = ((groundEnergy3DZN Lx Ly Lz + 2 : ℝ) : ℂ) • ψ) ∧
    (∃ ψ : Hilb3D N Lx Ly Lz, ψ ≠ 0 ∧ ψ ∉ groundSpace3DZN N Lx Ly Lz ∧
      H_3D_ZN N Lx Ly Lz ψ = ((groundEnergy3DZN Lx Ly Lz + 4 : ℝ) : ℂ) • ψ) ∧
    (∀ i j : Fin 3,
      wilsonOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) i * H_3D_ZN N Lx Ly Lz =
        H_3D_ZN N Lx Ly Lz * wilsonOp i ∧
      thooftOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) j * H_3D_ZN N Lx Ly Lz =
        H_3D_ZN N Lx Ly Lz * thooftOp j ∧
      wilsonOp (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) i * thooftOp j =
        (if i = j then omega N else 1) • (thooftOp j * wilsonOp i)) ∧
    (∀ E : ℂ, N ^ 3 ∣ Module.finrank ℂ (LinearMap.ker (H_3D_ZN N Lx Ly Lz - E • 1))) :=
  ⟨d1_comp_d0, d2_comp_d1, starProj_plaqProj_comm, card_h1Torus3D hLx hLy hLz,
   finrank_groundSpace3DZN hLx hLy hLz,
   fun horth => rayleigh_gap_ge_two hLx hLy hLz horth,
   spectral_gap_attained hN hLx,
   magnetic_loop_excited_state hN hLy hLz,
   fun i j => ⟨wilsonOp_comm_H_3D_ZN i, thooftOp_comm_H_3D_ZN j, wilsonOp_mul_thooftOp hN i j⟩,
   cube_dvd_finrank_eigenspace_H_3D_ZN hN⟩

end HigherFormAndMaster

end EverythingIsALie.TQFT.ToricCode3DZN
