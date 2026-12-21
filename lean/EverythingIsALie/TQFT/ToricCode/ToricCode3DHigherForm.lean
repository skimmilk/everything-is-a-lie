/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.TQFT.ToricCode.ToricCode3DSpectrum

/-!
# 3+1D `ℤ₂` Higher-Form Symmetries, Mixed 't Hooft Anomaly (`8 ∣ dim`), and Error Protection

Constructs on every periodic cubic 3-torus `T³(Lx, Ly, Lz)` (`Lx, Ly, Lz ≥ 2`):

1. **1-form electric Wilson loops** `W_x, W_y, W_z` (1D lines of `Z_e`) and **2-form magnetic
   't Hooft membranes** `M_yz, M_xz, M_xy` (2D dual sheets of `X_e`), proved to be involutive and
   to commute with every star `A_v`, every plaquette `B_p`, and `H_3D`.
2. **Exact mixed 1-form `ℤ₂⁽¹⁾` × 2-form `ℤ₂⁽²⁾` 't Hooft anomaly (3-pair Weyl–Heisenberg
   algebra):** `W_x M_yz = -M_yz W_x`, `W_y M_xz = -M_xz W_y`, `W_z M_xy = -M_xy W_z` (each pair
   intersecting at a single edge), while all other 12 pairs commute.
3. **Purely algebraic anomaly-matching obstruction (`2^n ∣ dim`, specializing to `8 ∣ dim`):**
   any finite-dimensional complex vector space carrying 3 commuting anticommuting involutive
   pairs has dimension divisible by `8`; hence every nonzero eigenspace of `H_3D` has
   degeneracy divisible by `8` (`≥ 8`).
4. **Topological error protection (single-edge indistinguishability):**
   `⟨ψ₁, X_e ψ₂⟩ = 0` and `⟨ψ₁, Z_e ψ₂⟩ = 0` for every single edge `e` and all ground states.
5. **Master summary theorem** `toric_code_3d_higher_form_master`.
-/

namespace EverythingIsALie.TQFT.ToricCode3D

section HigherFormAnomaly
variable {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-- Indicator vectors for the three 1-form electric Wilson loops along `x, y, z`. -/
def loopXVec : Config Lx Ly Lz | ((_, y, z), 0) => if y = 0 ∧ z = 0 then 1 else 0 | _ => 0
def loopYVec : Config Lx Ly Lz | ((x, _, z), 1) => if x = 0 ∧ z = 0 then 1 else 0 | _ => 0
def loopZVec : Config Lx Ly Lz | ((x, y, _), 2) => if x = 0 ∧ y = 0 then 1 else 0 | _ => 0

/-- Indicator vectors for the three 2-form magnetic 't Hooft membranes normal to `x, y, z`. -/
def memYZVec : Config Lx Ly Lz | ((x, _, _), 0) => if x = 0 then 1 else 0 | _ => 0
def memXZVec : Config Lx Ly Lz | ((_, y, _), 1) => if y = 0 then 1 else 0 | _ => 0
def memXYVec : Config Lx Ly Lz | ((_, _, z), 2) => if z = 0 then 1 else 0 | _ => 0

/-- 1-form electric Wilson loop operators `W_x, W_y, W_z` (1D lines of `Z_e`). -/
def wilsonX : Op Lx Ly Lz := phaseOp loopXVec
def wilsonY : Op Lx Ly Lz := phaseOp loopYVec
def wilsonZ : Op Lx Ly Lz := phaseOp loopZVec

/-- 2-form magnetic 't Hooft membrane operators `M_yz, M_xz, M_xy` (2D dual sheets of `X_e`). -/
def thooftYZ : Op Lx Ly Lz := flipOp memYZVec
def thooftXZ : Op Lx Ly Lz := flipOp memXZVec
def thooftXY : Op Lx Ly Lz := flipOp memXYVec

/-- Indexed 1-form electric loop family `(W_x, W_y, W_z)` and 2-form membrane family `(M_yz, M_xz, M_xy)`. -/
def wilsonOp : Fin 3 → Op Lx Ly Lz | 0 => wilsonX | 1 => wilsonY | 2 => wilsonZ
def thooftOp : Fin 3 → Op Lx Ly Lz | 0 => thooftYZ | 1 => thooftXZ | 2 => thooftXY

theorem wilsonX_eq_prod_pauliZ :
    wilsonX (Lx := Lx) (Ly := Ly) (Lz := Lz) =
      (Finset.univ.image fun x : ZMod Lx => ((x, (0 : ZMod Ly), (0 : ZMod Lz)), (0 : Fin 3))).noncommProd
        pauliZ (phaseOp_pairwise_comm _ basisFlip) := by
  change phaseOp loopXVec = (Finset.univ.image _).noncommProd (fun e => phaseOp (basisFlip e)) _
  rw [noncommProd_phaseOp]; congr 1; funext ⟨⟨x, y, z⟩, d⟩
  rw [sum_basisFlip_apply]; fin_cases d <;> simp [loopXVec, eq_comm]

theorem wilsonY_eq_prod_pauliZ :
    wilsonY (Lx := Lx) (Ly := Ly) (Lz := Lz) =
      (Finset.univ.image fun y : ZMod Ly => (((0 : ZMod Lx), y, (0 : ZMod Lz)), (1 : Fin 3))).noncommProd
        pauliZ (phaseOp_pairwise_comm _ basisFlip) := by
  change phaseOp loopYVec = (Finset.univ.image _).noncommProd (fun e => phaseOp (basisFlip e)) _
  rw [noncommProd_phaseOp]; congr 1; funext ⟨⟨x, y, z⟩, d⟩
  rw [sum_basisFlip_apply]; fin_cases d <;> simp [loopYVec, eq_comm]

theorem wilsonZ_eq_prod_pauliZ :
    wilsonZ (Lx := Lx) (Ly := Ly) (Lz := Lz) =
      (Finset.univ.image fun z : ZMod Lz => (((0 : ZMod Lx), (0 : ZMod Ly), z), (2 : Fin 3))).noncommProd
        pauliZ (phaseOp_pairwise_comm _ basisFlip) := by
  change phaseOp loopZVec = (Finset.univ.image _).noncommProd (fun e => phaseOp (basisFlip e)) _
  rw [noncommProd_phaseOp]; congr 1; funext ⟨⟨x, y, z⟩, d⟩
  rw [sum_basisFlip_apply]; fin_cases d <;> simp [loopZVec, eq_comm]

omit [NeZero Lx] in
theorem thooftYZ_eq_prod_pauliX :
    thooftYZ (Lx := Lx) (Ly := Ly) (Lz := Lz) =
      (Finset.univ.image fun yz : ZMod Ly × ZMod Lz =>
        (((0 : ZMod Lx), yz.1, yz.2), (0 : Fin 3))).noncommProd
        pauliX (flipOp_pairwise_comm _ basisFlip) := by
  change flipOp memYZVec = (Finset.univ.image _).noncommProd (fun e => flipOp (basisFlip e)) _
  rw [noncommProd_flipOp]; congr 1; funext ⟨⟨x, y, z⟩, d⟩
  rw [sum_basisFlip_apply]; fin_cases d <;> simp [memYZVec, eq_comm]

omit [NeZero Ly] in
theorem thooftXZ_eq_prod_pauliX :
    thooftXZ (Lx := Lx) (Ly := Ly) (Lz := Lz) =
      (Finset.univ.image fun xz : ZMod Lx × ZMod Lz =>
        ((xz.1, (0 : ZMod Ly), xz.2), (1 : Fin 3))).noncommProd
        pauliX (flipOp_pairwise_comm _ basisFlip) := by
  change flipOp memXZVec = (Finset.univ.image _).noncommProd (fun e => flipOp (basisFlip e)) _
  rw [noncommProd_flipOp]; congr 1; funext ⟨⟨x, y, z⟩, d⟩
  rw [sum_basisFlip_apply]; fin_cases d <;> simp [memXZVec, eq_comm]

omit [NeZero Lz] in
theorem thooftXY_eq_prod_pauliX :
    thooftXY (Lx := Lx) (Ly := Ly) (Lz := Lz) =
      (Finset.univ.image fun xy : ZMod Lx × ZMod Ly =>
        ((xy.1, xy.2, (0 : ZMod Lz)), (2 : Fin 3))).noncommProd
        pauliX (flipOp_pairwise_comm _ basisFlip) := by
  change flipOp memXYVec = (Finset.univ.image _).noncommProd (fun e => flipOp (basisFlip e)) _
  rw [noncommProd_flipOp]; congr 1; funext ⟨⟨x, y, z⟩, d⟩
  rw [sum_basisFlip_apply]; fin_cases d <;> simp [memXYVec, eq_comm]

private lemma dot_loopX (s : Config Lx Ly Lz) : dot s loopXVec = holX s := by
  unfold dot holX; rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_three]
  simp only [loopXVec, mul_zero, add_zero, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (0 : ZMod Ly) (fun y _ hy => Finset.sum_eq_zero fun z _ => by simp [hy])
    (by simp), Finset.sum_eq_single (0 : ZMod Lz) (fun z _ hz => by simp [hz]) (by simp)]; simp

private lemma dot_loopY (s : Config Lx Ly Lz) : dot s loopYVec = holY s := by
  unfold dot holY; rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_three]
  simp only [loopYVec, mul_zero, zero_add, add_zero, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : ZMod Lx) (fun x _ hx => Finset.sum_eq_zero fun y _ =>
    Finset.sum_eq_zero fun z _ => by simp [hx]) (by simp)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (0 : ZMod Lz) (fun z _ hz => by simp [hz]) (by simp)]; simp

private lemma dot_loopZ (s : Config Lx Ly Lz) : dot s loopZVec = holZ s := by
  unfold dot holZ; rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_three]
  simp only [loopZVec, mul_zero, zero_add, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : ZMod Lx) (fun x _ hx => Finset.sum_eq_zero fun y _ =>
    Finset.sum_eq_zero fun z _ => by simp [hx]) (by simp),
    Finset.sum_eq_single (0 : ZMod Ly) (fun y _ hy => Finset.sum_eq_zero fun z _ => by simp [hy])
    (by simp)]
  exact Finset.sum_congr rfl fun z _ => by simp

theorem wilsonOp_sq (i : Fin 3) : wilsonOp (Lx := Lx) (Ly := Ly) (Lz := Lz) i * wilsonOp i = 1 := by
  fin_cases i <;> exact phaseOp_sq _
omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
theorem thooftOp_sq (i : Fin 3) : thooftOp (Lx := Lx) (Ly := Ly) (Lz := Lz) i * thooftOp i = 1 := by
  fin_cases i <;> exact flipOp_sq _

theorem wilsonOp_comm_starOp (i : Fin 3) (v : V Lx Ly Lz) :
    wilsonOp i * starOp v = starOp v * wilsonOp i := by
  fin_cases i
  · exact (flipOp_phaseOp_comm (by rw [dot_loopX]; exact holX_d0 _)).symm
  · exact (flipOp_phaseOp_comm (by rw [dot_loopY]; exact holY_d0 _)).symm
  · exact (flipOp_phaseOp_comm (by rw [dot_loopZ]; exact holZ_d0 _)).symm

theorem wilsonOp_comm_plaqOp (i : Fin 3) (p : P Lx Ly Lz) :
    wilsonOp i * plaqOp p = plaqOp p * wilsonOp i := by
  fin_cases i <;> exact phaseOp_comm _ _

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
theorem thooftOp_comm_starOp (i : Fin 3) (v : V Lx Ly Lz) :
    thooftOp i * starOp v = starOp v * thooftOp i := by
  fin_cases i <;> exact flipOp_comm _ _

theorem thooftOp_comm_plaqOp (i : Fin 3) (p : P Lx Ly Lz) :
    thooftOp i * plaqOp p = plaqOp p * thooftOp i := by
  rcases p with ⟨⟨x, y, z⟩, d⟩
  fin_cases i <;> refine flipOp_phaseOp_comm (by rw [dot_plaqVec_right]; fin_cases d <;>
    simp [flux, plaqDirs, step, memYZVec, memXZVec, memXYVec, zmod2_add_self])

private lemma comm_H_3D_of_stabilizers {T : Op Lx Ly Lz}
    (hA : ∀ v, T * starOp v = starOp v * T) (hB : ∀ p, T * plaqOp p = plaqOp p * T) :
    T * H_3D Lx Ly Lz = H_3D Lx Ly Lz * T := by
  have hmn : ∀ A B : Op Lx Ly Lz, A * (-B) = -(A * B) :=
    fun A B => op_ext fun ψ s => by simp [Module.End.mul_apply]
  have hnm : ∀ A B : Op Lx Ly Lz, (-A) * B = -(A * B) :=
    fun A B => op_ext fun ψ s => by simp [Module.End.mul_apply]
  unfold H_3D
  rw [mul_sub, sub_mul, hmn, hnm, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hA, hB]

theorem wilsonOp_comm_H_3D (i : Fin 3) :
    wilsonOp i * H_3D Lx Ly Lz = H_3D Lx Ly Lz * wilsonOp i :=
  comm_H_3D_of_stabilizers (wilsonOp_comm_starOp i) (wilsonOp_comm_plaqOp i)

theorem thooftOp_comm_H_3D (i : Fin 3) :
    thooftOp i * H_3D Lx Ly Lz = H_3D Lx Ly Lz * thooftOp i :=
  comm_H_3D_of_stabilizers (thooftOp_comm_starOp i) (thooftOp_comm_plaqOp i)

/-- **Exact Mixed 1-Form × 2-Form 't Hooft Anomaly (3-Pair Weyl–Heisenberg Algebra):**
`W_i M_i = -M_i W_i` (transverse intersection at a single edge), while all other 12 pairs
(`W_i W_j`, `M_i M_j`, and `W_i M_j` for `i ≠ j`) commute. -/
theorem wilsonOp_comm (i j : Fin 3) :
    wilsonOp (Lx := Lx) (Ly := Ly) (Lz := Lz) i * wilsonOp j = wilsonOp j * wilsonOp i := by
  fin_cases i <;> fin_cases j <;> exact phaseOp_comm _ _

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
theorem thooftOp_comm (i j : Fin 3) :
    thooftOp (Lx := Lx) (Ly := Ly) (Lz := Lz) i * thooftOp j = thooftOp j * thooftOp i := by
  fin_cases i <;> fin_cases j <;> exact flipOp_comm _ _

theorem wilsonOp_thooftOp_anticomm (i : Fin 3) :
    wilsonOp (Lx := Lx) (Ly := Ly) (Lz := Lz) i * thooftOp i = -(thooftOp i * wilsonOp i) := by
  fin_cases i
  · exact phaseOp_flipOp_anticomm (by rw [dot_loopX]; simp [holX, memYZVec])
  · exact phaseOp_flipOp_anticomm (by rw [dot_loopY]; simp [holY, memXZVec])
  · exact phaseOp_flipOp_anticomm (by rw [dot_loopZ]; simp [holZ, memXYVec])

theorem wilsonX_thooftYZ_anticomm :
    wilsonX (Lx := Lx) (Ly := Ly) (Lz := Lz) * thooftYZ = -(thooftYZ * wilsonX) :=
  wilsonOp_thooftOp_anticomm 0
theorem wilsonY_thooftXZ_anticomm :
    wilsonY (Lx := Lx) (Ly := Ly) (Lz := Lz) * thooftXZ = -(thooftXZ * wilsonY) :=
  wilsonOp_thooftOp_anticomm 1
theorem wilsonZ_thooftXY_anticomm :
    wilsonZ (Lx := Lx) (Ly := Ly) (Lz := Lz) * thooftXY = -(thooftXY * wilsonZ) :=
  wilsonOp_thooftOp_anticomm 2

theorem wilsonOp_thooftOp_comm_of_ne {i j : Fin 3} (hij : i ≠ j) :
    wilsonOp (Lx := Lx) (Ly := Ly) (Lz := Lz) i * thooftOp j = thooftOp j * wilsonOp i := by
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd rfl hij |
    exact (flipOp_phaseOp_comm (by simp [dot_loopX, dot_loopY, dot_loopZ, holX, holY, holZ,
      memYZVec, memXZVec, memXYVec])).symm

/-! ### Purely Algebraic Anomaly-Matching Obstruction (`2^n ∣ dim`, specializing to `8 ∣ dim`) -/

/-- One anticommuting involutive pair `(A, B)` halves the dimension into `ker (A - 1) ⊕ ker (A + 1)`. -/
theorem finrank_eq_two_mul_ker_sub_one {W : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    {A B : Module.End ℂ W} (hA2 : A * A = 1) (hB2 : B * B = 1) (hAB : A * B = -(B * A)) :
    Module.finrank ℂ W = 2 * Module.finrank ℂ (LinearMap.ker (A - 1)) := by
  let Wp := LinearMap.ker (A - 1)
  let Wm := LinearMap.ker (A + 1)
  have hmemP : ∀ v : W, v ∈ Wp ↔ A v = v := fun v => by
    simp [Wp, LinearMap.mem_ker, sub_eq_zero]
  have hmemM : ∀ v : W, v ∈ Wm ↔ A v = -v := fun v => by
    simp [Wm, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have hsup : Wp ⊔ Wm = ⊤ := by
    rw [eq_top_iff]; intro v _
    let v₁ : W := ((2 : ℂ)⁻¹) • (v + A v)
    let v₂ : W := ((2 : ℂ)⁻¹) • (v - A v)
    have hv₁ : v₁ ∈ Wp := (hmemP _).mpr <| by
      simp only [v₁, map_smul, map_add]
      have hAA : A (A v) = v := by change (A * A) v = v; rw [hA2]; rfl
      rw [hAA, add_comm]
    have hv₂ : v₂ ∈ Wm := (hmemM _).mpr <| by
      simp only [v₂, map_smul, map_sub]
      have hAA : A (A v) = v := by change (A * A) v = v; rw [hA2]; rfl
      rw [hAA, ← smul_neg, neg_sub]
    have hadd : v₁ + v₂ = v := by
      simp only [v₁, v₂, ← smul_add, add_add_sub_cancel, ← two_smul ℂ v, smul_smul]
      norm_num
    rw [← hadd]; exact Submodule.add_mem_sup hv₁ hv₂
  have hinf : Wp ⊓ Wm = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hp, hm⟩
    have h1 := (hmemP v).mp hp; have h2 := (hmemM v).mp hm
    have h2v : (2 : ℂ) • v = 0 := by
      have hv : v = -A v := by rw [h2, neg_neg]
      calc (2 : ℂ) • v = v + v := two_smul ℂ v
        _ = A v + (-A v) := congrArg₂ (· + ·) h1.symm hv
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2v).resolve_left (by norm_num)
  have hB_pm : ∀ v : Wp, B v.1 ∈ Wm := fun ⟨v, hv⟩ => (hmemM _).mpr <| by
    have h1 : A (B v) = -(B (A v)) := by
      change (A * B) v = -(B * A) v; rw [hAB]; rfl
    rw [h1, (hmemP v).mp hv]
  have hB_mp : ∀ v : Wm, B v.1 ∈ Wp := fun ⟨v, hv⟩ => (hmemP _).mpr <| by
    have h1 : A (B v) = -(B (A v)) := by
      change (A * B) v = -(B * A) v; rw [hAB]; rfl
    rw [h1, (hmemM v).mp hv, map_neg, neg_neg]
  let e : Wp ≃ₗ[ℂ] Wm :=
    { toFun := fun v => ⟨B v.1, hB_pm v⟩
      map_add' := fun u v => Subtype.ext (map_add B u.1 v.1)
      map_smul' := fun r v => Subtype.ext (map_smul B r v.1)
      invFun := fun w => ⟨B w.1, hB_mp w⟩
      left_inv := fun v => Subtype.ext (by change (B * B) v.1 = v.1; rw [hB2]; rfl)
      right_inv := fun w => Subtype.ext (by change (B * B) w.1 = w.1; rw [hB2]; rfl) }
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq Wp Wm
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero, ← e.finrank_eq, ← two_mul] at hdim
  exact hdim

/-- **General Weyl–Heisenberg Divisibility Theorem:** any finite-dimensional complex vector space
carrying `n` commuting anticommuting involutive pairs satisfies `2^n ∣ finrank ℂ W`. -/
theorem two_pow_dvd_finrank_of_weyl_heisenberg :
    ∀ (n : ℕ) {W : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
      (A B : Fin n → Module.End ℂ W),
      (∀ i, A i * A i = 1) → (∀ i, B i * B i = 1) →
      (∀ i, A i * B i = -(B i * A i)) →
      (∀ i j, A i * A j = A j * A i) → (∀ i j, B i * B j = B j * B i) →
      (∀ i j, i ≠ j → A i * B j = B j * A i) →
      2 ^ n ∣ Module.finrank ℂ W
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => one_dvd _
  | n + 1, W, _, _, _, A, B, hA2, hB2, hAB, hAA, hBB, hABne => by
    let W₁ := LinearMap.ker (A 0 - 1)
    have hstep := finrank_eq_two_mul_ker_sub_one (hA2 0) (hB2 0) (hAB 0)
    have hpres : ∀ (T : Module.End ℂ W), A 0 * T = T * A 0 → ∀ v ∈ W₁, T v ∈ W₁ :=
      fun T hT v hv => by
        simp only [W₁, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
          sub_eq_zero] at hv ⊢
        calc A 0 (T v) = (A 0 * T) v := rfl
          _ = (T * A 0) v := by rw [hT]
          _ = T (A 0 v) := rfl
          _ = T v := by rw [hv]
    let A' : Fin n → Module.End ℂ W₁ :=
      fun i => (A i.succ).restrict (hpres (A i.succ) (hAA 0 i.succ))
    let B' : Fin n → Module.End ℂ W₁ :=
      fun i => (B i.succ).restrict (hpres (B i.succ) (hABne 0 i.succ (Fin.succ_ne_zero i).symm))
    have hih : 2 ^ n ∣ Module.finrank ℂ W₁ :=
      two_pow_dvd_finrank_of_weyl_heisenberg n A' B'
        (fun i => LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by
          change (A i.succ * A i.succ) v = v; rw [hA2]; rfl))
        (fun i => LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by
          change (B i.succ * B i.succ) v = v; rw [hB2]; rfl))
        (fun i => LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by
          change (A i.succ * B i.succ) v = -((B i.succ * A i.succ) v); rw [hAB]; rfl))
        (fun i j => LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by
          change (A i.succ * A j.succ) v = (A j.succ * A i.succ) v; rw [hAA]))
        (fun i j => LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by
          change (B i.succ * B j.succ) v = (B j.succ * B i.succ) v; rw [hBB]))
        (fun i j hij => LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by
          change (A i.succ * B j.succ) v = (B j.succ * A i.succ) v
          exact congrFun (congrArg DFunLike.coe (hABne i.succ j.succ (Fin.succ_inj.ne.mpr hij))) v))
    rw [hstep, pow_succ']
    exact mul_dvd_mul_left 2 hih

/-- **Anomaly-Matching Obstruction (`8 ∣ dim`):** any finite-dimensional complex vector space
carrying 3 commuting anticommuting involutive pairs has dimension divisible by 8. -/
theorem eight_dvd_finrank_of_three_weyl_heisenberg
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (A B : Fin 3 → Module.End ℂ W)
    (hA2 : ∀ i, A i * A i = 1) (hB2 : ∀ i, B i * B i = 1)
    (hAB : ∀ i, A i * B i = -(B i * A i))
    (hAA : ∀ i j, A i * A j = A j * A i) (hBB : ∀ i j, B i * B j = B j * B i)
    (hABne : ∀ i j, i ≠ j → A i * B j = B j * A i) :
    8 ∣ Module.finrank ℂ W :=
  two_pow_dvd_finrank_of_weyl_heisenberg 3 A B hA2 hB2 hAB hAA hBB hABne

/-- Every invariant subspace of the 1-form Wilson loops and 2-form 't Hooft membranes has
dimension divisible by `8`. -/
theorem eight_dvd_finrank_invariant_subspace (U : Submodule ℂ (Hilb Lx Ly Lz))
    (hW : ∀ i, ∀ ψ ∈ U, wilsonOp i ψ ∈ U) (hM : ∀ i, ∀ ψ ∈ U, thooftOp i ψ ∈ U) :
    8 ∣ Module.finrank ℂ U := by
  let Wf : Fin 3 → Op Lx Ly Lz := wilsonOp (Lx := Lx) (Ly := Ly) (Lz := Lz)
  let Mf : Fin 3 → Op Lx Ly Lz := thooftOp (Lx := Lx) (Ly := Ly) (Lz := Lz)
  let A : Fin 3 → Module.End ℂ U := fun i => (Wf i).restrict (hW i)
  let B : Fin 3 → Module.End ℂ U := fun i => (Mf i).restrict (hM i)
  refine eight_dvd_finrank_of_three_weyl_heisenberg A B
    (fun i => LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by
      change (Wf i * Wf i) v = v; rw [wilsonOp_sq]; rfl))
    (fun i => LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by
      change (Mf i * Mf i) v = v; rw [thooftOp_sq]; rfl))
    (fun i => LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by
      change (Wf i * Mf i) v = -((Mf i * Wf i) v)
      rw [wilsonOp_thooftOp_anticomm]; rfl))
    (fun i j => LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by
      change (Wf i * Wf j) v = (Wf j * Wf i) v; rw [wilsonOp_comm]))
    (fun i j => LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by
      change (Mf i * Mf j) v = (Mf j * Mf i) v; rw [thooftOp_comm]))
    (fun i j hij => LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by
      change (Wf i * Mf j) v = (Mf j * Wf i) v
      rw [wilsonOp_thooftOp_comm_of_ne hij]))

/-- Every eigenspace `ker (H_3D - E • 1)` of the 3D Toric Code Hamiltonian has dimension divisible
by `8`, and therefore every nonzero eigenspace has degeneracy `≥ 8`. -/
theorem eight_dvd_finrank_eigenspace_H_3D (E : ℂ) :
    8 ∣ Module.finrank ℂ (LinearMap.ker (H_3D Lx Ly Lz - E • 1)) := by
  have hinv : ∀ (T : Op Lx Ly Lz), T * H_3D Lx Ly Lz = H_3D Lx Ly Lz * T →
      ∀ ψ ∈ LinearMap.ker (H_3D Lx Ly Lz - E • 1),
        T ψ ∈ LinearMap.ker (H_3D Lx Ly Lz - E • 1) := fun T hT ψ hψ => by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero] at hψ ⊢
    calc H_3D Lx Ly Lz (T ψ) = (H_3D Lx Ly Lz * T) ψ := rfl
      _ = (T * H_3D Lx Ly Lz) ψ := by rw [hT]
      _ = T (H_3D Lx Ly Lz ψ) := rfl
      _ = T (E • ψ) := by rw [hψ]
      _ = E • T ψ := map_smul T E ψ
  exact eight_dvd_finrank_invariant_subspace _
    (fun i => hinv _ (wilsonOp_comm_H_3D i))
    (fun i => hinv _ (thooftOp_comm_H_3D i))

theorem eight_le_finrank_eigenspace_H_3D_of_ne_bot (E : ℂ)
    (hne : LinearMap.ker (H_3D Lx Ly Lz - E • 1) ≠ ⊥) :
    8 ≤ Module.finrank ℂ (LinearMap.ker (H_3D Lx Ly Lz - E • 1)) := by
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker (H_3D Lx Ly Lz - E • 1)) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  exact Nat.le_of_dvd hpos (eight_dvd_finrank_eigenspace_H_3D E)

/-! ### Topological Error Protection (Single-Edge Indistinguishability) -/

/-- **Single-Edge Pauli-`Z` Indistinguishability:** `⟨ψ₁, Z_e ψ₂⟩ = 0` for every single edge `e`
and all ground states `ψ₁, ψ₂ ∈ groundSpace3D`. -/
theorem groundSpace_pauliZ_orthog (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (e : E Lx Ly Lz) {ψ₁ ψ₂ : Hilb Lx Ly Lz}
    (h₁ : ψ₁ ∈ groundSpace3D Lx Ly Lz) (h₂ : ψ₂ ∈ groundSpace3D Lx Ly Lz) :
    innerProd ψ₁ (pauliZ e ψ₂) = 0 := by
  rcases e with ⟨v, d⟩
  have hstar : starVec v (v, d) = 1 := by
    unfold starVec d0
    have hne : step d v ≠ v := step_ne_self hLx hLy hLz d v
    simp [Pi.single_eq_of_ne hne]
  have hanti : starOp v * pauliZ (v, d) = -(pauliZ (v, d) * starOp v) :=
    flipOp_phaseOp_anticomm (by rw [dot_basisFlip_right]; exact hstar)
  refine complex_eq_zero_of_eq_neg ?_
  calc innerProd ψ₁ (pauliZ (v, d) ψ₂)
      = innerProd (starOp v ψ₁) (pauliZ (v, d) ψ₂) := by rw [h₁.1 v]
    _ = innerProd ψ₁ ((starOp v * pauliZ (v, d)) ψ₂) := innerProd_flipOp_left _ _ _
    _ = innerProd ψ₁ (-(pauliZ (v, d) (starOp v ψ₂))) := by rw [hanti]; rfl
    _ = -innerProd ψ₁ (pauliZ (v, d) ψ₂) := by rw [h₂.1 v, innerProd_neg_right]

/-- **Single-Edge Pauli-`X` Indistinguishability:** `⟨ψ₁, X_e ψ₂⟩ = 0` for every single edge `e`
and all ground states `ψ₁, ψ₂ ∈ groundSpace3D`. -/
theorem groundSpace_pauliX_orthog (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (e : E Lx Ly Lz) {ψ₁ ψ₂ : Hilb Lx Ly Lz}
    (h₁ : ψ₁ ∈ groundSpace3D Lx Ly Lz) (h₂ : ψ₂ ∈ groundSpace3D Lx Ly Lz) :
    innerProd ψ₁ (pauliX e ψ₂) = 0 := by
  rcases e with ⟨v, d⟩
  let p : P Lx Ly Lz := (v, if d = 0 then 2 else 0)
  have hplaq : dot (basisFlip (v, d)) (plaqVec p) = 1 := by
    rw [dot_plaqVec_right]
    fin_cases d
    · have hs : step (1 : Fin 3) v ≠ v := step_ne_self hLx hLy hLz 1 v
      simp [p, flux, plaqDirs, basisFlip, Pi.single_eq_of_ne, hs]
    · have hs : step (2 : Fin 3) v ≠ v := step_ne_self hLx hLy hLz 2 v
      simp [p, flux, plaqDirs, basisFlip, Pi.single_eq_of_ne, hs]
    · have hs : step (1 : Fin 3) v ≠ v := step_ne_self hLx hLy hLz 1 v
      simp [p, flux, plaqDirs, basisFlip, Pi.single_eq_of_ne, hs]
  have hanti : plaqOp p * pauliX (v, d) = -(pauliX (v, d) * plaqOp p) :=
    phaseOp_flipOp_anticomm hplaq
  refine complex_eq_zero_of_eq_neg ?_
  calc innerProd ψ₁ (pauliX (v, d) ψ₂)
      = innerProd (plaqOp p ψ₁) (pauliX (v, d) ψ₂) := by rw [h₁.2 p]
    _ = innerProd ψ₁ ((plaqOp p * pauliX (v, d)) ψ₂) := innerProd_phaseOp_left _ _ _
    _ = innerProd ψ₁ (-(pauliX (v, d) (plaqOp p ψ₂))) := by rw [hanti]; rfl
    _ = -innerProd ψ₁ (pauliX (v, d) ψ₂) := by rw [h₂.2 p, innerProd_neg_right]

/-! ### Master Summary Theorem -/

/-- **Master Theorem for the 3+1D `ℤ₂` Lattice Gauge Theory / 3D Toric Code on `T³(Lx, Ly, Lz)`:**
bundles stabilizer commutativity, global Gauss and cube Bianchi identities, exact 8-fold
topological ground-state degeneracy, volume-uniform spectral gap `Δ = 4`, mixed 1-form × 2-form
't Hooft anomaly (`8 ∣ dim` on every eigenspace), and single-edge error protection for all
`Lx, Ly, Lz ≥ 2`. -/
theorem toric_code_3d_higher_form_master (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    (∀ v p, starOp (Lx := Lx) (Ly := Ly) (Lz := Lz) v * plaqOp p = plaqOp p * starOp v) ∧
    (Finset.univ.noncommProd (starOp (Lx := Lx) (Ly := Ly) (Lz := Lz))
      (flipOp_pairwise_comm Finset.univ starVec) = 1) ∧
    (∀ c : V Lx Ly Lz, (cubeFaces c).noncommProd plaqOp
      (phaseOp_pairwise_comm (cubeFaces c) plaqVec) = 1) ∧
    (Module.finrank ℂ (groundSpace3D Lx Ly Lz) = 8) ∧
    (∀ {ψ : Hilb Lx Ly Lz}, ψ ≠ 0 → ψ ∉ groundSpace3D Lx Ly Lz →
      ∀ {α : V Lx Ly Lz → ℂ} {β : P Lx Ly Lz → ℂ},
        (∀ v, starOp v ψ = α v • ψ) → (∀ p, plaqOp p ψ = β p • ψ) →
        ∃ E : ℝ, H_3D Lx Ly Lz ψ = (E : ℂ) • ψ ∧ groundEnergy3D Lx Ly Lz + 4 ≤ E) ∧
    (∀ i : Fin 3,
      wilsonOp (Lx := Lx) (Ly := Ly) (Lz := Lz) i * H_3D Lx Ly Lz = H_3D Lx Ly Lz * wilsonOp i ∧
      thooftOp (Lx := Lx) (Ly := Ly) (Lz := Lz) i * H_3D Lx Ly Lz = H_3D Lx Ly Lz * thooftOp i ∧
      wilsonOp (Lx := Lx) (Ly := Ly) (Lz := Lz) i * thooftOp i = -(thooftOp i * wilsonOp i)) ∧
    (∀ i j : Fin 3, i ≠ j →
      wilsonOp (Lx := Lx) (Ly := Ly) (Lz := Lz) i * thooftOp j = thooftOp j * wilsonOp i) ∧
    (∀ E : ℂ, 8 ∣ Module.finrank ℂ (LinearMap.ker (H_3D Lx Ly Lz - E • 1))) ∧
    (∀ (e : E Lx Ly Lz) {ψ₁ ψ₂ : Hilb Lx Ly Lz},
      ψ₁ ∈ groundSpace3D Lx Ly Lz → ψ₂ ∈ groundSpace3D Lx Ly Lz →
      innerProd ψ₁ (pauliX e ψ₂) = 0 ∧ innerProd ψ₁ (pauliZ e ψ₂) = 0) :=
  ⟨starOp_plaqOp_comm, prod_starOp, prod_plaqOp_cube hLx hLy hLz,
    finrank_groundSpace3D hLx hLy hLz,
    fun {_} hψ hnot {_} {_} hA hB => spectral_gap_uniform hLx hLy hLz hψ hnot hA hB,
    fun i => ⟨wilsonOp_comm_H_3D i, thooftOp_comm_H_3D i, wilsonOp_thooftOp_anticomm i⟩,
    fun _ _ hij => wilsonOp_thooftOp_comm_of_ne hij,
    eight_dvd_finrank_eigenspace_H_3D,
    fun e {_} {_} h₁ h₂ => ⟨groundSpace_pauliX_orthog hLx hLy hLz e h₁ h₂,
      groundSpace_pauliZ_orthog hLx hLy hLz e h₁ h₂⟩⟩

end HigherFormAnomaly

end EverythingIsALie.TQFT.ToricCode3D
