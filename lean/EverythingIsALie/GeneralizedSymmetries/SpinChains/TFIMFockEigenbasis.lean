/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.TFIMBogoliubovSpectrum

/-!
# Complete `2^L` Orthonormal Bogoliubov Fock Eigenbasis of the Quantum Ising Chain

Constructs the explicit Bogoliubov vacua `bogVac L sec g`, sector Fock states `fockState L sec g occ`,
and combined physical `2^L` Fock eigenstates `physFockState L g occ` (`occ : Fin L → Bool`) for
`isingHam L g` on `Hilb L = (ℂ²)^⊗L` (`L ≥ 2`, `g : ℝ`):

1. **Bogoliubov Vacuum `bogVac L sec g`:** Even parity (`P |0_η⟩ = +|0_η⟩`), annihilated by every
   Bogoliubov mode (`η_m |0_η⟩ = 0`), and unit-normalized (`⟨0_η | 0_η⟩ = 1`).
2. **Exact Orthonormal Fock Basis `physFockBasis L g`:** Dispatches even-occupation states to
   `NS` (`P = +1`) and odd-occupation states to `R` (`P = -1`), proving mutual orthonormality across
   all `2^L` occupations and constructing a `Module.Basis (Fin L → Bool) ℂ (Hilb L)` of exact
   eigenstates of `isingHam L g`.
3. **Complete Spectrum and Exact Eigenspace Multiplicities:** Every eigenvalue of `isingHam L g`
   equals `physFockEnergy L g occ` for some `occ`, and the eigenspace dimension at any `E : ℝ`
   equals `#{occ | physFockEnergy L g occ = E}` (`isingHam_eigenspace_finrank`).
-/

namespace EverythingIsALie.GeneralizedSymmetries.JordanWigner

open EverythingIsALie.GeneralizedSymmetries.KramersWannier

/-! ### 1. Bogoliubov Vacuum `|0_η⟩` -/

/-- Paired-mode vacuum factor `u_m + i v_m f_m† f_{-m}†`. -/
noncomputable def pairVacOp (L : ℕ) (sec : Sector) (g : ℝ) (m : Fin L) : Op L :=
  (bogU L sec g m : ℂ) • 1 +
    (Complex.I * (bogV L sec g m : ℂ)) • (fDag L sec m * fDag L sec (negMode L sec m))

/-- Representative list of paired modes `{m : Fin L | m < negMode m}`. -/
def posModeList (L : ℕ) (sec : Sector) : List (Fin L) :=
  (List.finRange L).filter fun m => decide (m.val < (negMode L sec m).val)

/-- Explicit Bogoliubov vacuum `|0_η⟩ = ∏_{m < -m} (u_m + i v_m f_m† f_{-m}†) |+⋯+⟩`. -/
noncomputable def bogVac (L : ℕ) (sec : Sector) (g : ℝ) : Hilb L :=
  (posModeList L sec).foldr (fun m v => pairVacOp L sec g m v) (plusState L)

private lemma etaOp_comm_pairVacOp {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m : Fin L) :
    etaOp L * pairVacOp L sec g m = pairVacOp L sec g m * etaOp L := by
  unfold pairVacOp
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, ← mul_assoc, etaOp_mul_fDag, op_neg_mul, mul_assoc, etaOp_mul_fDag,
    op_mul_neg, neg_neg, mul_assoc]

/-- The Bogoliubov vacuum has even fermion parity: `P |0_η⟩ = +|0_η⟩`. -/
theorem etaOp_bogVac {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) :
    etaOp L (bogVac L sec g) = bogVac L sec g := by
  unfold bogVac
  induction (posModeList L sec) with
  | nil => exact etaOp_plusState L
  | cons m tl ih =>
    simp only [List.foldr_cons]
    calc etaOp L (pairVacOp L sec g m _) = (etaOp L * pairVacOp L sec g m) _ := rfl
      _ = (pairVacOp L sec g m * etaOp L) _ := by rw [etaOp_comm_pairVacOp]
      _ = pairVacOp L sec g m (etaOp L _) := rfl
      _ = pairVacOp L sec g m _ := by rw [ih]

private lemma fOp_comm_pairVacOp_of_disj {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ)
    {a m : Fin L} (h1 : a ≠ m) (h2 : a ≠ negMode L sec m) :
    fOp L sec a * pairVacOp L sec g m = pairVacOp L sec g m * fOp L sec a := by
  unfold pairVacOp
  have hc1 : fOp L sec a * fDag L sec m = -(fDag L sec m * fOp L sec a) := by
    have h := fOp_fDag_anticomm sec a m; unfold anticomm at h; rw [if_neg h1] at h
    exact eq_neg_of_add_eq_zero_left h
  have hc2 : fOp L sec a * fDag L sec (negMode L sec m) =
      -(fDag L sec (negMode L sec m) * fOp L sec a) := by
    have h := fOp_fDag_anticomm sec a (negMode L sec m); unfold anticomm at h; rw [if_neg h2] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, ← mul_assoc, hc1, op_neg_mul, mul_assoc, hc2, op_mul_neg, neg_neg, mul_assoc]

private lemma fDag_comm_pairVacOp {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (a m : Fin L) :
    fDag L sec a * pairVacOp L sec g m = pairVacOp L sec g m * fDag L sec a := by
  unfold pairVacOp
  have hc1 : fDag L sec a * fDag L sec m = -(fDag L sec m * fDag L sec a) :=
    eq_neg_of_add_eq_zero_left (fDag_anticomm sec a m)
  have hc2 : fDag L sec a * fDag L sec (negMode L sec m) =
      -(fDag L sec (negMode L sec m) * fDag L sec a) :=
    eq_neg_of_add_eq_zero_left (fDag_anticomm sec a (negMode L sec m))
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, ← mul_assoc, hc1, op_neg_mul, mul_assoc, hc2, op_mul_neg, neg_neg, mul_assoc]

private lemma fDag_sq_zero {L : ℕ} [NeZero L] (sec : Sector) (m : Fin L) :
    fDag L sec m * fDag L sec m = 0 := by
  have h := fDag_anticomm sec m m; unfold anticomm at h
  exact op_ext fun ψ s => by
    have h' := congrFun (congrArg (fun A : Op L => A ψ) h) s
    simp only [LinearMap.add_apply, Pi.add_apply, LinearMap.zero_apply, Pi.zero_apply] at h'
    exact (mul_eq_zero.mp (by linear_combination h' : (2 : ℂ) * _ = 0)).resolve_left (by norm_num)

private lemma etaMode_pairVacOp_apply {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (m : Fin L)
    (hne : m ≠ negMode L sec m) {v : Hilb L} (hv1 : fOp L sec m v = 0)
    (hv2 : fOp L sec (negMode L sec m) v = 0) :
    etaMode L sec g m (pairVacOp L sec g m v) = 0 ∧
      etaMode L sec g (negMode L sec m) (pairVacOp L sec g m v) = 0 := by
  have hcar1 := fOp_fDag_anticomm sec m m; unfold anticomm at hcar1; simp only [ite_true] at hcar1
  have hcar2 := fOp_fDag_anticomm sec (negMode L sec m) (negMode L sec m)
  unfold anticomm at hcar2; simp only [ite_true] at hcar2
  have hcar12 := fOp_fDag_anticomm sec (negMode L sec m) m
  unfold anticomm at hcar12; rw [if_neg hne.symm] at hcar12
  have hf1_pair : fOp L sec m ((fDag L sec m * fDag L sec (negMode L sec m)) v) =
      fDag L sec (negMode L sec m) v := by
    calc _ = ((fOp L sec m * fDag L sec m) * fDag L sec (negMode L sec m)) v := rfl
      _ = ((1 - fDag L sec m * fOp L sec m) * fDag L sec (negMode L sec m)) v := by
          rw [eq_sub_of_add_eq hcar1]
      _ = fDag L sec (negMode L sec m) v -
          fDag L sec m ((fOp L sec m * fDag L sec (negMode L sec m)) v) := by
          simp [sub_mul, Module.End.mul_apply]
      _ = fDag L sec (negMode L sec m) v := by
          have h12 := fOp_fDag_anticomm sec m (negMode L sec m)
          unfold anticomm at h12; rw [if_neg hne] at h12
          rw [eq_neg_of_add_eq_zero_left h12]
          change _ - fDag L sec m (-(fDag L sec (negMode L sec m) (fOp L sec m v))) = _
          rw [hv1, map_zero, neg_zero, map_zero, sub_zero]
  have hf2_pair : fOp L sec (negMode L sec m) ((fDag L sec m * fDag L sec (negMode L sec m)) v) =
      -(fDag L sec m v) := by
    calc _ = ((fOp L sec (negMode L sec m) * fDag L sec m) * fDag L sec (negMode L sec m)) v := rfl
      _ = (-(fDag L sec m * fOp L sec (negMode L sec m)) * fDag L sec (negMode L sec m)) v := by
          rw [eq_neg_of_add_eq_zero_left hcar12]
      _ = -(fDag L sec m ((fOp L sec (negMode L sec m) * fDag L sec (negMode L sec m)) v)) := by
          simp [op_neg_mul, Module.End.mul_apply]
      _ = -(fDag L sec m v) := by
          rw [eq_sub_of_add_eq hcar2]; simp [Module.End.mul_apply, hv2]
  have hdag2_pair : fDag L sec (negMode L sec m) ((fDag L sec m * fDag L sec (negMode L sec m)) v) = 0 := by
    have hsw : fDag L sec (negMode L sec m) * fDag L sec m = -(fDag L sec m * fDag L sec (negMode L sec m)) :=
      eq_neg_of_add_eq_zero_right (fDag_anticomm sec m (negMode L sec m))
    change ((fDag L sec (negMode L sec m) * fDag L sec m) * fDag L sec (negMode L sec m)) v = 0
    rw [hsw, op_neg_mul, mul_assoc, fDag_sq_zero, mul_zero, neg_zero]; rfl
  have hdag1_pair : fDag L sec m ((fDag L sec m * fDag L sec (negMode L sec m)) v) = 0 := by
    change ((fDag L sec m * fDag L sec m) * fDag L sec (negMode L sec m)) v = 0
    rw [fDag_sq_zero, zero_mul]; rfl
  constructor
  · unfold etaMode pairVacOp
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_add, map_smul, hv1, hf1_pair, hdag2_pair, smul_zero]
    exact funext fun s => by simp; ring
  · unfold etaMode pairVacOp
    rw [negMode_involutive, bogU_negMode, bogV_negMode]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_add, map_smul, hv2, hf2_pair, hdag1_pair, smul_zero, Complex.ofReal_neg]
    exact funext fun s => by simp; ring

private lemma foldr_pairVacOp_annih {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ)
    (ls : List (Fin L)) (hsub : ∀ x ∈ ls, x.val < (negMode L sec x).val) (a : Fin L)
    (h1 : a ∉ ls) (h2 : negMode L sec a ∉ ls) :
    fOp L sec a (ls.foldr (fun m v => pairVacOp L sec g m v) (plusState L)) = 0 := by
  induction ls with
  | nil => exact fOp_plusState sec a
  | cons m tl ih =>
    simp only [List.mem_cons, not_or] at h1 h2
    have hne2 : a ≠ negMode L sec m := fun h => h2.1 (by rw [h, negMode_involutive])
    simp only [List.foldr_cons]
    calc fOp L sec a (pairVacOp L sec g m _) = (fOp L sec a * pairVacOp L sec g m) _ := rfl
      _ = (pairVacOp L sec g m * fOp L sec a) _ := by rw [fOp_comm_pairVacOp_of_disj sec g h1.1 hne2]
      _ = pairVacOp L sec g m (fOp L sec a _) := rfl
      _ = 0 := by rw [ih (fun x hx => hsub x (List.mem_cons_of_mem m hx)) h1.2 h2.2, map_zero]

/-- `bogVac L sec g` is annihilated by EVERY Bogoliubov quasiparticle operator `η_m`. -/
theorem etaMode_bogVac {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (a : Fin L) :
    etaMode L sec g a (bogVac L sec g) = 0 := by
  have hsub : ∀ x ∈ posModeList L sec, x.val < (negMode L sec x).val := fun x hx => by
    simp [posModeList] at hx; exact hx
  have hnodup : (posModeList L sec).Nodup := (List.nodup_finRange L).filter _
  have hdisj : ∀ (ls : List (Fin L)), ls.Nodup → (∀ x ∈ ls, x.val < (negMode L sec x).val) →
      (∀ x ∈ ls, (a = x ∨ a = negMode L sec x) →
        etaMode L sec g a (ls.foldr (fun m v => pairVacOp L sec g m v) (plusState L)) = 0) := by
    intro ls hnd hs x hx ha
    induction ls with
    | nil => simp at hx
    | cons m tl ih =>
      simp only [List.nodup_cons, List.mem_cons, List.foldr_cons] at hnd hx ⊢
      have hm_lt := hs m (List.mem_cons_self ..)
      have hm_ne : m ≠ negMode L sec m := fun h => by rw [← h] at hm_lt; exact lt_irrefl _ hm_lt
      have hnegm_not : negMode L sec m ∉ tl := fun hmem => by
        have hlt := hs _ (List.mem_cons_of_mem m hmem); rw [negMode_involutive] at hlt; omega
      rcases hx with rfl | hxtl
      · have hv1 := foldr_pairVacOp_annih sec g tl (fun y hy => hs y (List.mem_cons_of_mem x hy)) x
          hnd.1 hnegm_not
        have hv2 := foldr_pairVacOp_annih sec g tl (fun y hy => hs y (List.mem_cons_of_mem x hy))
          (negMode L sec x) hnegm_not (by rw [negMode_involutive]; exact hnd.1)
        rcases ha with h1 | h1
        · rw [h1]; exact (etaMode_pairVacOp_apply sec g x hm_ne hv1 hv2).1
        · rw [h1]; exact (etaMode_pairVacOp_apply sec g x hm_ne hv1 hv2).2
      · have ha1 : a ≠ m := fun h => by
          rcases ha with hax | hax
          · rw [← hax, h] at hxtl; exact hnd.1 hxtl
          · have : x = negMode L sec m := by
              have := congrArg (negMode L sec) (hax.symm.trans h)
              simpa [negMode_involutive] using this
            rw [this] at hxtl; exact hnegm_not hxtl
        have ha2 : a ≠ negMode L sec m := fun h => by
          rcases ha with hax | hax
          · rw [← hax, h] at hxtl; exact hnegm_not hxtl
          · have : x = m := by
              have := congrArg (negMode L sec) (hax.symm.trans h)
              simpa [negMode_involutive] using this
            rw [this] at hxtl; exact hnd.1 hxtl
        have hcomm : etaMode L sec g a * pairVacOp L sec g m =
            pairVacOp L sec g m * etaMode L sec g a := by
          unfold etaMode
          rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
            fOp_comm_pairVacOp_of_disj sec g ha1 ha2, fDag_comm_pairVacOp]
        calc etaMode L sec g a (pairVacOp L sec g m _) = (etaMode L sec g a * pairVacOp L sec g m) _ := rfl
          _ = (pairVacOp L sec g m * etaMode L sec g a) _ := by rw [hcomm]
          _ = pairVacOp L sec g m (etaMode L sec g a _) := rfl
          _ = 0 := by rw [ih hnd.2 (fun y hy => hs y (List.mem_cons_of_mem m hy)) hxtl, map_zero]
  by_cases hfix : negMode L sec a = a
  · unfold etaMode bogVac; rw [bogU, bogV, if_pos hfix, if_pos hfix]
    simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
    have ha_not : a ∉ posModeList L sec := fun h => by have := hsub a h; rw [hfix] at this; exact lt_irrefl _ this
    exact foldr_pairVacOp_annih sec g (posModeList L sec) hsub a ha_not (by rw [hfix]; exact ha_not)
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Ne.symm hfix)) with hlt | hgt
    · exact hdisj (posModeList L sec) hnodup hsub a (by simp [posModeList]; exact hlt) (Or.inl rfl)
    · exact hdisj (posModeList L sec) hnodup hsub (negMode L sec a)
        (by simp [posModeList, negMode_involutive]; exact hgt) (Or.inr (negMode_involutive sec a).symm)

/-- The Bogoliubov vacuum is normalized: `⟨0_η | 0_η⟩ = 1` (hence `bogVac L sec g ≠ 0`). -/
theorem innerProd_bogVac_self {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) :
    innerProd (bogVac L sec g) (bogVac L sec g) = 1 := by
  have hgen : ∀ (ls : List (Fin L)), ls.Nodup → (∀ x ∈ ls, x.val < (negMode L sec x).val) →
      innerProd (ls.foldr (fun m v => pairVacOp L sec g m v) (plusState L))
        (ls.foldr (fun m v => pairVacOp L sec g m v) (plusState L)) = 1 := by
    intro ls hnd hs
    induction ls with
    | nil => exact innerProd_plusState_self L
    | cons m tl ih =>
      simp only [List.nodup_cons] at hnd
      set v := tl.foldr (fun m v => pairVacOp L sec g m v) (plusState L)
      have hm_lt := hs m (List.mem_cons_self ..)
      have hm_ne : m ≠ negMode L sec m := fun h => by rw [← h] at hm_lt; exact lt_irrefl _ hm_lt
      have hnegm_not : negMode L sec m ∉ tl := fun hmem => by
        have hlt := hs _ (List.mem_cons_of_mem m hmem); rw [negMode_involutive] at hlt; omega
      have hv1 : fOp L sec m v = 0 :=
        foldr_pairVacOp_annih sec g tl (fun y hy => hs y (List.mem_cons_of_mem m hy)) m hnd.1 hnegm_not
      have hv2 : fOp L sec (negMode L sec m) v = 0 :=
        foldr_pairVacOp_annih sec g tl (fun y hy => hs y (List.mem_cons_of_mem m hy))
          (negMode L sec m) hnegm_not (by rw [negMode_involutive]; exact hnd.1)
      have hnorm : innerProd v v = 1 := ih hnd.2 (fun y hy => hs y (List.mem_cons_of_mem m hy))
      have hcross : innerProd v ((fDag L sec m * fDag L sec (negMode L sec m)) v) = 0 := by
        rw [innerProd_adjoint_right, adjoint_mul, adjoint_fDag, adjoint_fDag]
        change innerProd (fOp L sec (negMode L sec m) (fOp L sec m v)) v = 0
        rw [hv1, map_zero, innerProd_zero_left]
      have hcross' : innerProd ((fDag L sec m * fDag L sec (negMode L sec m)) v) v = 0 := by
        rw [← innerProd_conj_symm, hcross, star_zero]
      have hpair_norm : innerProd ((fDag L sec m * fDag L sec (negMode L sec m)) v)
          ((fDag L sec m * fDag L sec (negMode L sec m)) v) = 1 := by
        rw [innerProd_adjoint, adjoint_mul, adjoint_fDag, adjoint_fDag]
        have hcar1 := fOp_fDag_anticomm sec m m; unfold anticomm at hcar1; simp only [ite_true] at hcar1
        have hcar2 := fOp_fDag_anticomm sec (negMode L sec m) (negMode L sec m)
        unfold anticomm at hcar2; simp only [ite_true] at hcar2
        have hcar12 := fOp_fDag_anticomm sec m (negMode L sec m)
        unfold anticomm at hcar12; rw [if_neg hm_ne] at hcar12
        have hact : (fOp L sec (negMode L sec m) * fOp L sec m)
            ((fDag L sec m * fDag L sec (negMode L sec m)) v) = v := by
          calc _ = fOp L sec (negMode L sec m) ((fOp L sec m * fDag L sec m) (fDag L sec (negMode L sec m) v)) := rfl
            _ = fOp L sec (negMode L sec m) (fDag L sec (negMode L sec m) v -
                  fDag L sec m ((fOp L sec m * fDag L sec (negMode L sec m)) v)) := by
                rw [eq_sub_of_add_eq hcar1]; simp [Module.End.mul_apply]
            _ = fOp L sec (negMode L sec m) (fDag L sec (negMode L sec m) v) := by
                rw [eq_neg_of_add_eq_zero_left hcar12]
                change fOp L sec (negMode L sec m) (_ - fDag L sec m (-(fDag L sec (negMode L sec m) (fOp L sec m v)))) = _
                rw [hv1, map_zero, neg_zero, map_zero, sub_zero]
            _ = v := by
                change (fOp L sec (negMode L sec m) * fDag L sec (negMode L sec m)) v = v
                rw [eq_sub_of_add_eq hcar2]; simp [Module.End.mul_apply, hv2]
        rw [hact, hnorm]
      change innerProd (pairVacOp L sec g m v) (pairVacOp L sec g m v) = 1
      rw [pairVacOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        Module.End.one_apply, innerProd_add_left, innerProd_add_right, innerProd_add_right,
        innerProd_smul_left, innerProd_smul_left, innerProd_smul_right, innerProd_smul_right,
        innerProd_smul_left, innerProd_smul_left, innerProd_smul_right, innerProd_smul_right,
        hnorm, hcross, hcross', hpair_norm]
      simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal, mul_zero,
        add_zero, zero_add, mul_one]
      have huv : (bogU L sec g m : ℂ) ^ 2 + (bogV L sec g m : ℂ) ^ 2 = 1 := by
        exact_mod_cast bogU_sq_add_bogV_sq sec g m
      linear_combination huv - (bogV L sec g m : ℂ) ^ 2 * Complex.I_mul_I
  exact hgen (posModeList L sec) ((List.nodup_finRange L).filter _) fun x hx => by
    simp [posModeList] at hx; exact hx

/-! ### 2. Sector Fock States and Complete `2^L` Orthonormal Eigenbasis -/

/-- Quasiparticle occupation count `|occ| = #{m | occ m = true}`. -/
def occCount {L : ℕ} (occ : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun m : Fin L => occ m = true).card

/-- Sector Bogoliubov Fock state `|occ⟩ = (∏_{occ m} η_m†) |0_η⟩`. -/
noncomputable def fockState (L : ℕ) [NeZero L] (sec : Sector) (g : ℝ) (occ : Fin L → Bool) : Hilb L :=
  ((List.finRange L).filter fun m => occ m).foldr (fun m v => etaModeDag L sec g m v) (bogVac L sec g)

/-- Sector Fock energy `E(occ) = ∑_m ε̃_m (occ_m - 1/2)`. -/
noncomputable def fockEnergy (L : ℕ) (sec : Sector) (g : ℝ) (occ : Fin L → Bool) : ℝ :=
  ∑ m : Fin L, signedModeEnergy L sec g m * ((if occ m then (1 : ℝ) else 0) - 1 / 2)

private lemma etaMode_foldr_not_mem {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (a : Fin L)
    (ls : List (Fin L)) (hnot : a ∉ ls) :
    etaMode L sec g a (ls.foldr (fun m v => etaModeDag L sec g m v) (bogVac L sec g)) = 0 := by
  induction ls with
  | nil => exact etaMode_bogVac sec g a
  | cons m tl ih =>
    simp only [List.mem_cons, not_or] at hnot
    have hac : etaMode L sec g a * etaModeDag L sec g m =
        -(etaModeDag L sec g m * etaMode L sec g a) := by
      have h := etaMode_etaModeDag_anticomm sec g a m; unfold anticomm at h
      rw [if_neg hnot.1] at h; exact eq_neg_of_add_eq_zero_left h
    simp only [List.foldr_cons]
    calc _ = (etaMode L sec g a * etaModeDag L sec g m) _ := rfl
      _ = -(etaModeDag L sec g m (etaMode L sec g a _)) := by rw [hac]; rfl
      _ = 0 := by rw [ih hnot.2, map_zero, neg_zero]

private lemma numberOp_foldr {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (a : Fin L)
    (ls : List (Fin L)) (hnd : ls.Nodup) :
    (etaModeDag L sec g a * etaMode L sec g a)
        (ls.foldr (fun m v => etaModeDag L sec g m v) (bogVac L sec g)) =
      (if a ∈ ls then (1 : ℂ) else 0) •
        (ls.foldr (fun m v => etaModeDag L sec g m v) (bogVac L sec g)) := by
  induction ls with
  | nil =>
    simp only [List.foldr_nil, List.not_mem_nil, ite_false, zero_smul]
    change etaModeDag L sec g a (etaMode L sec g a (bogVac L sec g)) = 0
    rw [etaMode_bogVac, map_zero]
  | cons m tl ih =>
    simp only [List.nodup_cons, List.foldr_cons, List.mem_cons] at hnd ⊢
    by_cases ham : a = m
    · subst ham; rw [if_pos (Or.inl rfl), one_smul]
      have hcar := etaMode_etaModeDag_anticomm sec g a a; unfold anticomm at hcar
      simp only [ite_true] at hcar
      have h0 := etaMode_foldr_not_mem sec g a tl hnd.1
      change etaModeDag L sec g a ((etaMode L sec g a * etaModeDag L sec g a) _) = _
      rw [eq_sub_of_add_eq hcar]; simp [Module.End.mul_apply, h0]
    · have hcomm : (etaModeDag L sec g a * etaMode L sec g a) * etaModeDag L sec g m =
          etaModeDag L sec g m * (etaModeDag L sec g a * etaMode L sec g a) := by
        have h1 : etaMode L sec g a * etaModeDag L sec g m =
            -(etaModeDag L sec g m * etaMode L sec g a) := by
          have h := etaMode_etaModeDag_anticomm sec g a m; unfold anticomm at h
          rw [if_neg ham] at h; exact eq_neg_of_add_eq_zero_left h
        have h2 : etaModeDag L sec g a * etaModeDag L sec g m =
            -(etaModeDag L sec g m * etaModeDag L sec g a) :=
          eq_neg_of_add_eq_zero_left (etaModeDag_anticomm sec g a m)
        rw [mul_assoc, h1, op_mul_neg, ← mul_assoc, h2, op_neg_mul, neg_neg, mul_assoc]
      calc _ = ((etaModeDag L sec g a * etaMode L sec g a) * etaModeDag L sec g m) _ := rfl
        _ = etaModeDag L sec g m ((etaModeDag L sec g a * etaMode L sec g a) _) := by rw [hcomm]; rfl
        _ = _ := by rw [ih hnd.2, map_smul]; simp [ham]

theorem numberOp_fockState {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (occ : Fin L → Bool) (a : Fin L) :
    (etaModeDag L sec g a * etaMode L sec g a) (fockState L sec g occ) =
      (if occ a then (1 : ℂ) else 0) • fockState L sec g occ := by
  unfold fockState
  simpa [List.mem_filter, List.mem_finRange] using
    numberOp_foldr sec g a ((List.finRange L).filter fun m => occ m) ((List.nodup_finRange L).filter _)

theorem etaOp_fockState {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ) (occ : Fin L → Bool) :
    etaOp L (fockState L sec g occ) = ((-1 : ℂ) ^ occCount occ) • fockState L sec g occ := by
  have hlen : ((List.finRange L).filter fun m => occ m).length = occCount occ := by
    unfold occCount; rw [← List.toFinset_card_of_nodup ((List.nodup_finRange L).filter _)]
    congr 1; ext m; simp
  rw [← hlen]; unfold fockState
  induction ((List.finRange L).filter fun m => occ m) with
  | nil => simp [etaOp_bogVac]
  | cons m tl ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    calc etaOp L (etaModeDag L sec g m _) = (etaOp L * etaModeDag L sec g m) _ := rfl
      _ = -(etaModeDag L sec g m (etaOp L _)) := by rw [etaOp_mul_etaModeDag]; rfl
      _ = _ := by rw [ih, map_smul, mul_comm, ← neg_one_smul ℂ, smul_smul]

theorem fockState_orthonormal {L : ℕ} [NeZero L] (sec : Sector) (g : ℝ)
    (occ₁ occ₂ : Fin L → Bool) :
    innerProd (fockState L sec g occ₁) (fockState L sec g occ₂) = if occ₁ = occ₂ then 1 else 0 := by
  by_cases heq : occ₁ = occ₂
  · subst heq; rw [if_pos rfl]; unfold fockState
    have hnorm : ∀ (ls : List (Fin L)), ls.Nodup →
        innerProd (ls.foldr (fun m v => etaModeDag L sec g m v) (bogVac L sec g))
          (ls.foldr (fun m v => etaModeDag L sec g m v) (bogVac L sec g)) = 1 := by
      intro ls hnd
      induction ls with
      | nil => exact innerProd_bogVac_self sec g
      | cons m tl ih =>
        simp only [List.nodup_cons, List.foldr_cons] at hnd ⊢
        rw [innerProd_adjoint, adjoint_etaModeDag]
        have hcar := etaMode_etaModeDag_anticomm sec g m m; unfold anticomm at hcar
        simp only [ite_true] at hcar
        have h0 := etaMode_foldr_not_mem sec g m tl hnd.1
        change innerProd _ ((etaMode L sec g m * etaModeDag L sec g m) _) = 1
        rw [eq_sub_of_add_eq hcar]; simp [Module.End.mul_apply, h0, ih hnd.2]
    exact hnorm _ ((List.nodup_finRange L).filter _)
  · rw [if_neg heq]
    have hex : ∃ a : Fin L, occ₁ a ≠ occ₂ a := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    rcases hex with ⟨a, ha⟩
    have h1 := innerProd_adjoint (etaModeDag L sec g a * etaMode L sec g a)
      (fockState L sec g occ₁) (fockState L sec g occ₂)
    rw [adjoint_mul, adjoint_etaMode, adjoint_etaModeDag, numberOp_fockState, numberOp_fockState,
      innerProd_smul_left, innerProd_smul_right] at h1
    cases h1a : occ₁ a <;> cases h2a : occ₂ a <;> simp_all

/-- Physical parity sector of occupation `occ`: `NS` (`P = +1`) for even count, `R` (`P = -1`) for odd. -/
def physSector {L : ℕ} (occ : Fin L → Bool) : Sector := if Even (occCount occ) then .NS else .R

/-- Complete `2^L` physical Bogoliubov Fock eigenstates of `isingHam L g`. -/
noncomputable def physFockState (L : ℕ) [NeZero L] (g : ℝ) (occ : Fin L → Bool) : Hilb L :=
  fockState L (physSector occ) g occ

/-- Exact energy eigenvalue of `physFockState L g occ` under `isingHam L g`. -/
noncomputable def physFockEnergy (L : ℕ) (g : ℝ) (occ : Fin L → Bool) : ℝ :=
  fockEnergy L (physSector occ) g occ

theorem etaOp_physFockState {L : ℕ} [NeZero L] (g : ℝ) (occ : Fin L → Bool) :
    etaOp L (physFockState L g occ) =
      (if Even (occCount occ) then (1 : ℂ) else -1) • physFockState L g occ := by
  unfold physFockState; rw [etaOp_fockState]
  split_ifs with he
  · rw [he.neg_one_pow]
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]

/-- Every physical Bogoliubov Fock state is an exact eigenstate of `isingHam L g`. -/
theorem isingHam_physFockState {L : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ℝ) (occ : Fin L → Bool) :
    isingHam L g (physFockState L g occ) = (physFockEnergy L g occ : ℂ) • physFockState L g occ := by
  have hP := etaOp_physFockState g occ
  have hsec : isingHam L g (physFockState L g occ) =
      sectorHam L hL (sectorSign (physSector occ)) g (physFockState L g occ) := by
    unfold physSector at *; split_ifs at hP ⊢
    · exact isingHam_eq_sectorHam_NS hL g (by simpa using hP)
    · exact isingHam_eq_sectorHam_R hL g (by simpa using hP)
  rw [hsec, sectorHam_diagonal hL (physSector occ) g]
  unfold physFockState physFockEnergy fockEnergy
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply,
    numberOp_fockState, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← sub_smul, smul_smul]; congr 1; cases occ m <;> simp

/-- The `2^L` physical Bogoliubov Fock states are mutually orthonormal on `Hilb L`. -/
theorem physFockState_orthonormal {L : ℕ} [NeZero L] (g : ℝ) (occ₁ occ₂ : Fin L → Bool) :
    innerProd (physFockState L g occ₁) (physFockState L g occ₂) = if occ₁ = occ₂ then 1 else 0 := by
  by_cases hpar : Even (occCount occ₁) ↔ Even (occCount occ₂)
  · have hsec : physSector occ₁ = physSector occ₂ := by unfold physSector; simp [hpar]
    unfold physFockState; rw [hsec]; exact fockState_orthonormal _ g occ₁ occ₂
  · rw [if_neg (fun h => hpar (by subst h; rfl))]
    have hP := innerProd_adjoint (etaOp L) (physFockState L g occ₁) (physFockState L g occ₂)
    rw [adjoint_etaOp, etaOp_physFockState, etaOp_physFockState,
      innerProd_smul_left, innerProd_smul_right] at hP
    by_cases h1 : Even (occCount occ₁)
    · have h2 : ¬Even (occCount occ₂) := by tauto
      simp only [h1, h2, ite_true, ite_false, star_one, one_mul, neg_one_mul] at hP
      exact (mul_eq_zero.mp (by linear_combination hP : (2 : ℂ) * _ = 0)).resolve_left (by norm_num)
    · have h2 : Even (occCount occ₂) := by tauto
      simp only [h1, h2, ite_true, ite_false, star_neg, star_one, neg_one_mul, one_mul] at hP
      exact (mul_eq_zero.mp (by linear_combination -hP : (2 : ℂ) * _ = 0)).resolve_left (by norm_num)

/-- Complete `2^L` orthonormal Bogoliubov eigenbasis of `Hilb L` for `isingHam L g`. -/
noncomputable def physFockBasis (L : ℕ) [NeZero L] (g : ℝ) :
    Module.Basis (Fin L → Bool) ℂ (Hilb L) := by
  have hli : LinearIndependent ℂ (physFockState L g) := by
    rw [Fintype.linearIndependent_iff]; intro c hc occ
    have h0 : innerProd (physFockState L g occ) (∑ i : Fin L → Bool, c i • physFockState L g i) = 0 := by
      rw [hc, innerProd_zero_right]
    rw [innerProd_sum_right] at h0
    simp_rw [innerProd_smul_right, physFockState_orthonormal] at h0
    rw [Finset.sum_eq_single occ (fun i _ hi => by simp [Ne.symm hi]) (by simp)] at h0
    simpa using h0
  have hcard : Fintype.card (Fin L → Bool) = Module.finrank ℂ (Hilb L) := by
    simp [Hilb, Config, ZMod.card]
  exact basisOfLinearIndependentOfCardEqFinrank hli hcard

/-- Every eigenvalue of `isingHam L g` on `Hilb L` equals `physFockEnergy L g occ` for some `occ`. -/
theorem isingHam_eigenvalue_mem_spectrum {L : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ℝ)
    {c : ℂ} {ψ : Hilb L} (hψ : ψ ≠ 0) (heig : isingHam L g ψ = c • ψ) :
    ∃ occ : Fin L → Bool, c = (physFockEnergy L g occ : ℂ) := by
  have hnotall : ∃ occ : Fin L → Bool, innerProd (physFockState L g occ) ψ ≠ 0 := by
    by_contra hall; push Not at hall; apply hψ
    rw [← (physFockBasis L g).sum_repr ψ]
    refine Finset.sum_eq_zero fun occ _ => ?_
    have hcoord : (physFockBasis L g).repr ψ occ = innerProd (physFockState L g occ) ψ := by
      conv_rhs => rw [← (physFockBasis L g).sum_repr ψ]
      rw [innerProd_sum_right]
      simp_rw [innerProd_smul_right, physFockBasis, coe_basisOfLinearIndependentOfCardEqFinrank,
        physFockState_orthonormal]
      rw [Finset.sum_eq_single occ (fun i _ hi => by simp [Ne.symm hi]) (by simp)]; simp
    rw [hcoord, hall occ, zero_smul]
  rcases hnotall with ⟨occ, hne⟩
  have hH_adj : adjoint (isingHam L g) = isingHam L g := by
    unfold isingHam isingZZ isingX
    simp only [adjoint_add, adjoint_smul, adjoint_neg, adjoint_sum, adjoint_mul,
      adjoint_pauliZ, adjoint_pauliX, Complex.star_def, Complex.conj_ofReal]
    congr 2; exact Finset.sum_congr rfl fun j _ => pauliZ_comm L (j + 1) j
  have h1 := innerProd_adjoint (isingHam L g) (physFockState L g occ) ψ
  rw [hH_adj, isingHam_physFockState hL g occ, heig, innerProd_smul_left, innerProd_smul_right,
    Complex.star_def, Complex.conj_ofReal] at h1
  exact ⟨occ, mul_right_cancel₀ hne h1.symm⟩

/-- Exact eigenspace dimension of `isingHam L g` at energy `E : ℝ` equals the number of Fock
occupations `occ : Fin L → Bool` with `physFockEnergy L g occ = E`. -/
theorem isingHam_eigenspace_finrank {L : ℕ} [NeZero L] (hL : 2 ≤ L) (g : ℝ) (E : ℝ) :
    Module.finrank ℂ (LinearMap.ker (isingHam L g - (E : ℂ) • (1 : Op L))) =
      (Finset.univ.filter fun occ : Fin L → Bool => physFockEnergy L g occ = E).card := by
  let B := physFockBasis L g
  let S : Finset (Fin L → Bool) := Finset.univ.filter fun occ => physFockEnergy L g occ = E
  have hB : ∀ occ, B occ = physFockState L g occ := fun occ => by
    simp [B, physFockBasis]
  have hmem : ∀ ψ : Hilb L, ψ ∈ LinearMap.ker (isingHam L g - (E : ℂ) • (1 : Op L)) ↔
      ∀ occ, occ ∉ S → B.repr ψ occ = 0 := fun ψ => by
    have hact : (isingHam L g - (E : ℂ) • (1 : Op L)) ψ =
        ∑ occ : Fin L → Bool, ((physFockEnergy L g occ - E : ℂ) * B.repr ψ occ) • B occ := by
      conv_lhs => rw [← B.sum_repr ψ]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sum,
        map_smul, hB, isingHam_physFockState hL g, smul_smul, ← sub_smul]
      exact Finset.sum_congr rfl fun occ _ => by rw [mul_comm]
    rw [LinearMap.mem_ker, hact]
    constructor
    · intro h0 occ hnot
      have hcoord := congrArg (fun v => B.repr v occ) h0
      simp only [map_sum, map_smul, B.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, map_zero,
        Finsupp.coe_zero, Pi.zero_apply] at hcoord
      rw [Finset.sum_eq_single occ (fun i _ hi => by simp [hi]) (by simp)] at hcoord
      simp only [ite_true, mul_one] at hcoord
      have hne : ((physFockEnergy L g occ : ℂ) - (E : ℂ)) ≠ 0 := fun he => hnot
        (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Complex.ofReal_injective (sub_eq_zero.mp he))
      exact (mul_eq_zero.mp hcoord).resolve_left hne
    · intro hall; refine Finset.sum_eq_zero fun occ _ => ?_
      by_cases h : occ ∈ S
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h; rw [h, sub_self, zero_mul, zero_smul]
      · rw [hall occ h, mul_zero, zero_smul]
  let e : LinearMap.ker (isingHam L g - (E : ℂ) • (1 : Op L)) ≃ₗ[ℂ] ({occ // occ ∈ S} → ℂ) :=
    { toFun := fun ψ occ => B.repr ψ.1 occ.1
      map_add' := fun _ _ => by funext _; simp
      map_smul' := fun _ _ => by funext _; simp
      invFun := fun f => ⟨∑ occ : {occ // occ ∈ S}, f occ • B occ.1, (hmem _).mpr fun occ hnot => by
        simp only [map_sum, map_smul, B.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
        exact Finset.sum_eq_zero fun x _ => by simp [show x.1 ≠ occ from fun h => hnot (h ▸ x.2)]⟩
      left_inv := fun ψ => Subtype.ext (by
        dsimp only
        conv_rhs => rw [← B.sum_repr ψ.1]
        rw [Finset.sum_coe_sort S (fun occ => B.repr ψ.1 occ • B occ)]
        exact Finset.sum_subset (Finset.subset_univ S) fun occ _ hnot => by
          rw [(hmem ψ.1).mp ψ.2 occ hnot, zero_smul])
      right_inv := fun f => funext fun occ => by
        dsimp only
        simp only [map_sum, map_smul, B.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
        rw [Finset.sum_eq_single occ (fun x _ hx => by simp [show x.1 ≠ occ.1 from fun h => hx (Subtype.ext h)]) (by simp)]
        simp }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

end EverythingIsALie.GeneralizedSymmetries.JordanWigner
