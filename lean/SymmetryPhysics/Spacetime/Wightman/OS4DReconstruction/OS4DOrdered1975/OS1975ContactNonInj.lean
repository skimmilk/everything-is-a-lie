/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975ContactDist
import SymmetryPhysics.Spacetime.Wightman.PureWightmanGaussian4D

/-!
# Non-Injectivity of the Forgetful Map `OSSchwingerSystem4D → OS1975SchwingerSystem4D`

Completes the construction of the 4D Euclidean Gaussian white noise system
`ultralocalWhiteNoiseOS4D : OSSchwingerSystem4D` and proves:
- `ultralocalWhiteNoiseOS4D_toOS1975_eq`: `ultralocalWhiteNoiseOS4D.toOS1975 = trivialVacuumOS4D.toOS1975`,
- `ultralocalWhiteNoiseOS4D_ne_trivialVacuum`: `ultralocalWhiteNoiseOS4D ≠ trivialVacuumOS4D`,
- `not_injective_toOS1975`: `¬ Function.Injective OSSchwingerSystem4D.toOS1975`.

The 1975 axioms on `𝒮₀(ℝ^{4n})` determine the reconstructed Minkowski Wightman field, not
Euclidean contact terms supported on coinciding-point diagonals `x_i = x_j`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical NNReal ENNReal

noncomputable section

/-- White-noise word amplitude `Z(w) = ∑_{P : Pairing |w|} ∏_{e ∈ pairsOf P} ∫ w[e](u) w[P e](u) du`. -/
def whiteNoiseWordVal (w : OSWord) : ℂ :=
  ∑ P : Pairing w.length, ∏ e : pairsOf P, ∫ u : Momentum, (w[e.1.1]).1 u * (w[(P.1 e.1).1]).1 u

private lemma integral_theta_mul_theta (f g : TestFn4D) :
    (∫ x : Momentum, thetaTestFn f x * thetaTestFn g x) =
      star (∫ y : Momentum, f y * g y) := by
  have hrew : (fun x : Momentum => thetaTestFn f x * thetaTestFn g x) =
      fun x => star (f (timeReflectCLE x) * g (timeReflectCLE x)) := funext fun x => by
    rw [thetaTestFn_apply, thetaTestFn_apply, star_mul']; rfl
  rw [hrew]
  simp only [Complex.star_def, integral_conj]
  congr 1
  exact measurePreserving_timeReflect4D.integral_comp' (fun y => f y * g y)

private lemma whiteNoise_eval_reflect_append (u v : OSWord) :
    evalSchwingerList ultralocalDist (osWordReflect u ++ v.map Subtype.val) =
      star (whiteNoiseWordVal u) * whiteNoiseWordVal v := by
  let n₁ := u.length; let n₂ := v.length
  let f₁ : Fin n₁ → TestFn4D := fun i => thetaTestFn (u[n₁ - 1 - i.1]'(by omega)).1
  let f₂ : Fin n₂ → TestFn4D := fun j => (v[j.1]).1
  have hlen : (osWordReflect u ++ v.map Subtype.val).length = n₁ + n₂ := by simp [osWordReflect, n₁, n₂]
  have hev : evalSchwingerList ultralocalDist (osWordReflect u ++ v.map Subtype.val) =
      ultralocalDist (n₁ + n₂) (prodSchwartz (Fin.append f₁ f₂)) := by
    unfold evalSchwingerList
    refine evalSchwingerList_eq_of_len_eq ultralocalDist hlen _ _ fun i => ?_
    by_cases hi : i.1 < n₁
    · have hlu : i.1 < (osWordReflect u).length := by simp [osWordReflect]; exact hi
      rw [List.getElem_append_left hlu, show i.cast hlen = Fin.castAdd n₂ ⟨i.1, hi⟩ from Fin.ext rfl, Fin.append_left]
      simp [osWordReflect, f₁, n₁]
    · have hge : (osWordReflect u).length ≤ i.1 := by simp [osWordReflect]; omega
      have hilt : i.1 < n₁ + n₂ := hlen ▸ i.2
      rw [List.getElem_append_right hge,
        show i.cast hlen = Fin.natAdd n₁ ⟨i.1 - n₁, by omega⟩ from Fin.ext (by simp; omega), Fin.append_right]
      have hlr : (osWordReflect u).length = n₁ := by simp [osWordReflect, n₁]
      simp [hlr, f₂]
  rw [hev, ultralocalDist_prod]
  let F : Fin (n₁ + n₂) → Fin (n₁ + n₂) → ℂ := fun a b => ∫ x : Momentum, Fin.append f₁ f₂ a x * Fin.append f₁ f₂ b x
  have hcross_zero (P : Pairing (n₁ + n₂))
      (hnot : ¬ ∃ q : Pairing n₁ × Pairing n₂, blockPairing q.1 q.2 = P) :
      (∏ e : pairsOf P, F e.1 (P.1 e.1)) = 0 := by
    have hex : ∃ a : Fin n₁, ∃ b : Fin n₂, P.1 (Fin.castAdd n₂ a) = Fin.natAdd n₁ b := by
      by_contra hall; push Not at hall
      have hpresL (a : Fin n₁) : (P.1 (Fin.castAdd n₂ a)).1 < n₁ := by
        by_contra hge; push Not at hge
        have hlt := (P.1 (Fin.castAdd n₂ a)).2
        exact hall a ⟨(P.1 (Fin.castAdd n₂ a)).1 - n₁, by omega⟩ (Fin.ext (by simp; omega))
      have hpresR (b : Fin n₂) : n₁ ≤ (P.1 (Fin.natAdd n₁ b)).1 := by
        by_contra hlt; push Not at hlt
        have heq : P.1 (Fin.castAdd n₂ ⟨(P.1 (Fin.natAdd n₁ b)).1, hlt⟩) = Fin.natAdd n₁ b := by
          have : Fin.castAdd n₂ ⟨(P.1 (Fin.natAdd n₁ b)).1, hlt⟩ = P.1 (Fin.natAdd n₁ b) := Fin.ext rfl
          rw [this, P.2.1]
        exact hall ⟨(P.1 (Fin.natAdd n₁ b)).1, hlt⟩ b heq
      let g₁ : Fin n₁ → Fin n₁ := fun a => ⟨(P.1 (Fin.castAdd n₂ a)).1, hpresL a⟩
      have hg1_inv : ∀ a, g₁ (g₁ a) = a := fun a => Fin.ext (by
        have h1 : Fin.castAdd n₂ (g₁ a) = P.1 (Fin.castAdd n₂ a) := Fin.ext rfl
        change (P.1 (Fin.castAdd n₂ (g₁ a))).1 = a.1; rw [h1, P.2.1]; rfl)
      let P₁ : Pairing n₁ :=
        ⟨Equiv.ofBijective g₁ ⟨fun a b h => by have := congrArg g₁ h; rwa [hg1_inv, hg1_inv] at this,
            fun a => ⟨g₁ a, hg1_inv a⟩⟩,
         hg1_inv, fun a h => by
          have hval : (P.1 (Fin.castAdd n₂ a)).1 = a.1 := congrArg Fin.val h
          exact P.2.2 (Fin.castAdd n₂ a) (Fin.ext hval)⟩
      let g₂ : Fin n₂ → Fin n₂ := fun b =>
        ⟨(P.1 (Fin.natAdd n₁ b)).1 - n₁, by have := (P.1 (Fin.natAdd n₁ b)).2; have := hpresR b; omega⟩
      have hg2_inv : ∀ b, g₂ (g₂ b) = b := fun b => Fin.ext (by
        have h1 : Fin.natAdd n₁ (g₂ b) = P.1 (Fin.natAdd n₁ b) := Fin.ext (by simp [g₂]; have := hpresR b; omega)
        change (P.1 (Fin.natAdd n₁ (g₂ b))).1 - n₁ = b.1; rw [h1, P.2.1]; simp)
      let P₂ : Pairing n₂ :=
        ⟨Equiv.ofBijective g₂ ⟨fun a b h => by have := congrArg g₂ h; rwa [hg2_inv, hg2_inv] at this,
            fun a => ⟨g₂ a, hg2_inv a⟩⟩,
         hg2_inv, fun b h => P.2.2 (Fin.natAdd n₁ b) (Fin.ext (by
          have hval : (P.1 (Fin.natAdd n₁ b)).1 - n₁ = b.1 := congrArg Fin.val h
          have := hpresR b; simp; omega))⟩
      apply hnot; refine ⟨(P₁, P₂), Subtype.ext (Equiv.ext fun i => ?_)⟩
      rcases finSumFinEquiv.surjective i with ⟨a | b, rfl⟩
      · have : (blockPairing P₁ P₂).1 (finSumFinEquiv (Sum.inl a)) = Fin.castAdd n₂ (P₁.1 a) := by
          change finSumFinEquiv ((P₁.1.sumCongr P₂.1) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl a)))) = _
          rw [Equiv.symm_apply_apply]; rfl
        rw [this]; exact Fin.ext rfl
      · have : (blockPairing P₁ P₂).1 (finSumFinEquiv (Sum.inr b)) = Fin.natAdd n₁ (P₂.1 b) := by
          change finSumFinEquiv ((P₁.1.sumCongr P₂.1) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr b)))) = _
          rw [Equiv.symm_apply_apply]; rfl
        rw [this]
        refine Fin.ext ?_
        change n₁ + ((P.1 (Fin.natAdd n₁ b)).1 - n₁) = (P.1 (Fin.natAdd n₁ b)).1
        have := hpresR b; omega
    obtain ⟨a, b, hab⟩ := hex
    have hlt : Fin.castAdd n₂ a < P.1 (Fin.castAdd n₂ a) := by
      rw [hab]; exact Fin.mk_lt_mk.mpr (by omega)
    let e₀ : pairsOf P := ⟨Fin.castAdd n₂ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
    change (∫ x : Momentum, Fin.append f₁ f₂ (Fin.castAdd n₂ a) x * Fin.append f₁ f₂ (P.1 (Fin.castAdd n₂ a)) x) = 0
    rw [hab, Fin.append_left, Fin.append_right]
    have h0 (x : Momentum) : f₁ a x * f₂ b x = 0 := by
      by_cases hx : x 0 ≤ 0
      · rw [(v[b.1]).2 x hx, mul_zero]
      · push Not at hx
        have hth : f₁ a x = 0 := by
          dsimp only [f₁]
          rw [thetaTestFn_apply, (u[n₁ - 1 - a.1]'(by omega)).2 (timeReflect4D x)
            (by simp [timeReflect4D]; linarith), star_zero]
        rw [hth, zero_mul]
    simp_rw [h0, integral_zero]
  let img : Finset (Pairing (n₁ + n₂)) := Finset.univ.image fun q : Pairing n₁ × Pairing n₂ => blockPairing q.1 q.2
  have hsum_eq : (∑ P : Pairing (n₁ + n₂), ∏ e : pairsOf P, F e.1 (P.1 e.1)) =
      ∑ q : Pairing n₁ × Pairing n₂, ∏ e : pairsOf (blockPairing q.1 q.2),
        F e.1 ((blockPairing q.1 q.2).1 e.1) := by
    rw [← Finset.sum_subset (Finset.subset_univ img) fun P _ hP =>
      hcross_zero P fun ⟨q, hq⟩ => hP (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩)]
    exact Finset.sum_image fun _ _ _ _ h => blockPairing_injective h
  change (∑ P : Pairing (n₁ + n₂), ∏ e : pairsOf P, F e.1 (P.1 e.1)) = _
  rw [hsum_eq]
  simp_rw [prod_pairsOf_blockPairing, F, Fin.append_left, Fin.append_right]
  let A : Pairing n₁ → ℂ := fun P₁ => ∏ e : pairsOf P₁, ∫ u : Momentum, f₁ e.1 u * f₁ (P₁.1 e.1) u
  let B : Pairing n₂ → ℂ := fun P₂ => ∏ e : pairsOf P₂, ∫ u : Momentum, f₂ e.1 u * f₂ (P₂.1 e.1) u
  change (∑ q : Pairing n₁ × Pairing n₂, A q.1 * B q.2) = _
  rw [Fintype.sum_prod_type]
  have hfac : (∑ x : Pairing n₁, ∑ y : Pairing n₂, A x * B y) =
      (∑ x : Pairing n₁, A x) * (∑ y : Pairing n₂, B y) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [hfac]
  dsimp only [A, B]
  congr 1
  -- Left factor equals `star (whiteNoiseWordVal u)` via `Fin.revPerm` and `integral_theta_mul_theta`.
  unfold whiteNoiseWordVal; rw [star_sum]
  refine Fintype.sum_equiv (conjPairing (Fin.revPerm (n := n₁))) _ _ fun P => ?_
  rw [star_prod]
  let rev : Equiv.Perm (Fin n₁) := Fin.revPerm
  let eMap : Fin n₁ → Fin n₁ := fun i => if rev i < P.1 (rev i) then rev i else P.1 (rev i)
  let gL : Fin n₁ → ℂ := fun i => ∫ x : Momentum, f₁ i x * f₁ (P.1 i) x
  let gR : Fin n₁ → ℂ := fun i => star (∫ x : Momentum, (u[i.1]).1 x * (u[((conjPairing rev P).1 i).1]).1 x)
  change (∏ e : pairsOf P, gL e.1) = ∏ x : pairsOf (conjPairing rev P), gR x.1
  rw [Finset.prod_coe_sort (pairsOf P) gL, Finset.prod_coe_sort (pairsOf (conjPairing rev P)) gR]
  dsimp only [gL, gR]
  refine (Finset.prod_bij (fun i _ => eMap i) (fun i _ => ?_) (fun i₁ hi₁ i₂ hi₂ h => ?_) (fun j hj => ?_)
      (fun i _ => ?_)).symm
  · dsimp only [eMap]; split_ifs with hlt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [P.2.1 (rev i)]; exact (lt_or_gt_of_ne (P.2.2 (rev i)).symm).resolve_left hlt
  · have hc (i : Fin n₁) : eMap i = rev i ∨ eMap i = P.1 (rev i) := by
      dsimp only [eMap]; split_ifs; exact Or.inl rfl; exact Or.inr rfl
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    rcases hc i₁ with h1c | h1c <;> rcases hc i₂ with h2c | h2c
    · rw [h1c, h2c] at h; exact rev.injective h
    · exfalso; rw [h1c, h2c] at h
      have hp : (conjPairing rev P).1 i₂ = i₁ := (Equiv.symm_apply_eq rev).mpr h.symm
      have hp' : (conjPairing rev P).1 i₁ = i₂ := by rw [← hp, (conjPairing rev P).2.1]
      rw [hp'] at h1; rw [hp] at h2; exact lt_asymm h1 h2
    · exfalso; rw [h1c, h2c] at h
      have hp : (conjPairing rev P).1 i₁ = i₂ := (Equiv.symm_apply_eq rev).mpr h
      have hp' : (conjPairing rev P).1 i₂ = i₁ := by rw [← hp, (conjPairing rev P).2.1]
      rw [hp] at h1; rw [hp'] at h2; exact lt_asymm h1 h2
    · rw [h1c, h2c] at h; exact rev.injective (P.1.injective h)
  · have hj_lt : j < P.1 j := (Finset.mem_filter.mp hj).2
    by_cases h : rev.symm j < (conjPairing rev P).1 (rev.symm j)
    · refine ⟨rev.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
      dsimp only [eMap]; rw [Equiv.apply_symm_apply, if_pos hj_lt]
    · refine ⟨rev.symm (P.1 j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hrev : (conjPairing rev P).1 (rev.symm (P.1 j)) = rev.symm j := by
          change rev.symm (P.1 (rev (rev.symm (P.1 j)))) = rev.symm j; rw [Equiv.apply_symm_apply, P.2.1]
        rw [hrev]
        have hne : rev.symm (P.1 j) ≠ rev.symm j := fun heq => P.2.2 j (rev.symm.injective heq)
        have hpe2 : (conjPairing rev P).1 (rev.symm j) = rev.symm (P.1 j) := by
          change rev.symm (P.1 (rev (rev.symm j))) = _; rw [Equiv.apply_symm_apply]
        rw [hpe2] at h; exact (lt_or_gt_of_ne hne).resolve_right h
      · dsimp only [eMap]; rw [Equiv.apply_symm_apply, P.2.1, if_neg (not_lt.mpr hj_lt.le)]
  · have hrev_val (k : Fin n₁) : n₁ - 1 - (rev k).1 = k.1 := by
      change n₁ - 1 - (n₁ - (k.1 + 1)) = k.1; omega
    have hf1 (k : Fin n₁) : f₁ (rev k) = thetaTestFn (u[k.1]).1 := by
      dsimp only [f₁]; simp only [hrev_val k]
    dsimp only [eMap]; split_ifs with hlt
    · have h2 : P.1 (rev i) = rev ((conjPairing rev P).1 i) := by
        change P.1 (rev i) = rev (rev.symm (P.1 (rev i))); rw [Equiv.apply_symm_apply]
      rw [h2, hf1, hf1, integral_theta_mul_theta]
    · have h1 : P.1 (rev i) = rev ((conjPairing rev P).1 i) := by
        change P.1 (rev i) = rev (rev.symm (P.1 (rev i))); rw [Equiv.apply_symm_apply]
      rw [P.2.1, h1, hf1, hf1, integral_theta_mul_theta]
      congr 1; refine integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

private lemma ultralocalDist_trans_inv (n : ℕ) (a : Momentum) (Φ : SchwartzConfig n) :
    ultralocalDist n (transConfigSchwartz n a Φ) = ultralocalDist n Φ := by
  unfold ultralocalDist; simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun P _ => ?_
  change (∫ x : pairsOf P → Momentum, Φ (fun k => pairDiag P x k - a)) =
    ∫ x : pairsOf P → Momentum, Φ (pairDiag P x)
  have hdiag (x : pairsOf P → Momentum) :
      (fun k => pairDiag P x k - a) = pairDiag P (x - fun _ => a) := funext fun k => by
    unfold pairDiag; split_ifs <;> rfl
  simp_rw [hdiag]
  exact MeasureTheory.integral_sub_right_eq_self (fun x : pairsOf P → Momentum => Φ (pairDiag P x)) (fun _ => a)

private lemma ultralocalDist_so4_inv (n : ℕ) (R : SO4) (Φ : SchwartzConfig n) :
    ultralocalDist n (so4ConfigSchwartz n R Φ) = ultralocalDist n Φ := by
  unfold ultralocalDist; simp only [_root_.sum_apply]
  refine Finset.sum_congr rfl fun P _ => ?_
  change (∫ x : pairsOf P → Momentum, Φ (fun k => R.1ᵀ *ᵥ pairDiag P x k)) =
    ∫ x : pairsOf P → Momentum, Φ (pairDiag P x)
  have hdiag (x : pairsOf P → Momentum) :
      (fun k => R.1ᵀ *ᵥ pairDiag P x k) = pairDiag P (fun e => (so4CLE R).symm (x e)) := funext fun k => by
    unfold pairDiag; split_ifs <;> rfl
  simp_rw [hdiag]
  have hmp1 : MeasurePreserving (so4CLE R).symm volume volume := by
    have hdet : LinearMap.det ((so4CLE R).toLinearEquiv.toLinearMap : Momentum →ₗ[ℝ] Momentum) = 1 := by
      have hmat : ((so4CLE R).toLinearEquiv.toLinearMap : Momentum →ₗ[ℝ] Momentum) = Matrix.toLin' R.1 := rfl
      rw [hmat, LinearMap.det_toLin']; exact R.2.2
    refine ⟨(so4CLE R).symm.continuous.measurable, ?_⟩
    ext s hs; rw [Measure.map_apply (so4CLE R).symm.continuous.measurable hs]
    change volume ((so4CLE R).symm.toLinearEquiv ⁻¹' s) = volume s
    have hsym : ((so4CLE R).symm.toLinearEquiv).symm.toLinearMap = (so4CLE R).toLinearEquiv.toLinearMap := rfl
    rw [Measure.addHaar_preimage_linearEquiv, hsym, hdet, abs_one, ENNReal.ofReal_one, one_mul]
  have hmp : MeasurePreserving (fun x : pairsOf P → Momentum => fun e => (so4CLE R).symm (x e)) volume volume := by
    rw [volume_pi]; exact MeasureTheory.measurePreserving_pi _ _ fun _ => hmp1
  exact hmp.integral_comp
    (ContinuousLinearEquiv.toHomeomorph (ContinuousLinearEquiv.piCongrRight fun _ : pairsOf P => (so4CLE R).symm)).measurableEmbedding
    (fun x => Φ (pairDiag P x))

private lemma ultralocalDist_perm_inv (n : ℕ) (σ : Equiv.Perm (Fin n)) (Φ : SchwartzConfig n) :
    ultralocalDist n (permConfigSchwartz n σ Φ) = ultralocalDist n Φ := by
  unfold ultralocalDist; simp only [_root_.sum_apply]
  refine Fintype.sum_equiv (conjPairing σ) _ _ fun P => ?_
  change (∫ x : pairsOf P → Momentum, Φ (fun k => pairDiag P x (σ k))) =
    ∫ y : pairsOf (conjPairing σ P) → Momentum, Φ (pairDiag (conjPairing σ P) y)
  let eMap : pairsOf (conjPairing σ P) → pairsOf P := fun e =>
    if h : σ e.1 ∈ pairsOf P then ⟨σ e.1, h⟩
    else ⟨P.1 (σ e.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hnot : ¬ σ e.1 < P.1 (σ e.1) := fun hlt => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [P.2.1 (σ e.1)]; exact (lt_or_gt_of_ne (P.2.2 (σ e.1)).symm).resolve_left hnot⟩⟩
  have heMap_inj : Function.Injective eMap := fun e₁ e₂ h => by
    have hval := congrArg Subtype.val h
    have hc (e : pairsOf (conjPairing σ P)) : (eMap e).1 = σ e.1 ∨ (eMap e).1 = P.1 (σ e.1) := by
      dsimp only [eMap]; split_ifs; exact Or.inl rfl; exact Or.inr rfl
    have h1 := (Finset.mem_filter.mp e₁.2).2
    have h2 := (Finset.mem_filter.mp e₂.2).2
    rcases hc e₁ with h1c | h1c <;> rcases hc e₂ with h2c | h2c
    · rw [h1c, h2c] at hval; exact Subtype.ext (σ.injective hval)
    · exfalso; rw [h1c, h2c] at hval
      have hp : (conjPairing σ P).1 e₂.1 = e₁.1 := (Equiv.symm_apply_eq σ).mpr hval.symm
      have hp' : (conjPairing σ P).1 e₁.1 = e₂.1 := by rw [← hp, (conjPairing σ P).2.1]
      rw [hp'] at h1; rw [hp] at h2; exact lt_asymm h1 h2
    · exfalso; rw [h1c, h2c] at hval
      have hp : (conjPairing σ P).1 e₁.1 = e₂.1 := (Equiv.symm_apply_eq σ).mpr hval
      have hp' : (conjPairing σ P).1 e₂.1 = e₁.1 := by rw [← hp, (conjPairing σ P).2.1]
      rw [hp] at h1; rw [hp'] at h2; exact lt_asymm h1 h2
    · rw [h1c, h2c] at hval; exact Subtype.ext (σ.injective (P.1.injective hval))
  have hcard : Fintype.card (pairsOf (conjPairing σ P)) = Fintype.card (pairsOf P) := by
    simp only [Fintype.card_coe]; have h1 := card_pairsOf_two_mul (conjPairing σ P); have h2 := card_pairsOf_two_mul P; omega
  let eEquiv : pairsOf (conjPairing σ P) ≃ pairsOf P :=
    Equiv.ofBijective eMap ((Fintype.bijective_iff_injective_and_card eMap).mpr ⟨heMap_inj, hcard⟩)
  let πEquiv : (pairsOf P → Momentum) ≃ᵐ (pairsOf (conjPairing σ P) → Momentum) :=
    MeasurableEquiv.piCongrLeft (fun _ => Momentum) eEquiv.symm
  have hmp : MeasurePreserving πEquiv volume volume := by
    rw [volume_pi]; exact MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure Momentum)) eEquiv.symm
  conv_rhs => rw [← hmp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; congr 1; funext r
  have hpi (e : pairsOf (conjPairing σ P)) : πEquiv x e = x (eEquiv e) := by
    change Equiv.piCongrLeft (fun _ => Momentum) eEquiv.symm x e = _
    rw [Equiv.piCongrLeft_apply_eq_cast]; simp
  have hdiag_e (e : pairsOf (conjPairing σ P)) : pairDiag P x (σ e.1) = x (eEquiv e) := by
    change pairDiag P x (σ e.1) = x (eMap e)
    dsimp only [eMap]; split_ifs with h
    · exact pairDiag_self P x ⟨σ e.1, h⟩
    · rw [← pairDiag_eq_partner P x (σ e.1)]
      exact pairDiag_self P x ⟨P.1 (σ e.1), _⟩
  by_cases hr : r < (conjPairing σ P).1 r
  · let e : pairsOf (conjPairing σ P) := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    rw [pairDiag_self (conjPairing σ P) (πEquiv x) e, hpi e, hdiag_e e]
  · have hlt : (conjPairing σ P).1 r < (conjPairing σ P).1 ((conjPairing σ P).1 r) := by
      rw [(conjPairing σ P).2.1 r]; exact (lt_or_gt_of_ne ((conjPairing σ P).2.2 r).symm).resolve_left hr
    let e : pairsOf (conjPairing σ P) := ⟨(conjPairing σ P).1 r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    have hr_eq : (conjPairing σ P).1 e.1 = r := (conjPairing σ P).2.1 r
    have h1 := pairDiag_partner (conjPairing σ P) (πEquiv x) e
    rw [hr_eq] at h1
    rw [h1, hpi e, ← hdiag_e e]
    have hσe : σ e.1 = P.1 (σ r) := by
      change σ (σ.symm (P.1 (σ r))) = _; rw [Equiv.apply_symm_apply]
    rw [hσe, pairDiag_eq_partner]

private lemma norm_integral_mul_le (g h : TestFn4D) :
    let I1 : ℝ := ∫ u : Momentum, ∏ μ : Fin 4, (1 + |u μ|)⁻¹ ^ 2
    ‖∫ u : Momentum, g u * h u‖ ≤
      (2 : ℝ) ^ 9 * I1 *
        (∑ p ∈ Finset.Iic 8 ×ˢ Finset.Iic 8, SchwartzMap.seminorm ℂ p.1 p.2 g) *
        (∑ p ∈ Finset.Iic 8 ×ˢ Finset.Iic 8, SchwartzMap.seminorm ℂ p.1 p.2 h) := by
  intro I1
  let pFam := schwartzSeminormFamily ℂ Momentum ℂ
  let Sg := ∑ p ∈ Finset.Iic 8 ×ˢ Finset.Iic 8, pFam p g
  let Sh := ∑ p ∈ Finset.Iic 8 ×ˢ Finset.Iic 8, pFam p h
  have hSg_ge (k l : ℕ) (hk : k ≤ 8) (hl : l ≤ 8) : pFam (k, l) g ≤ Sg :=
    Finset.single_le_sum (f := fun p : ℕ × ℕ => pFam p g) (fun _ _ => apply_nonneg _ _)
      (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hk, Finset.mem_Iic.mpr hl⟩)
  have hSh_ge (k l : ℕ) (hk : k ≤ 8) (hl : l ≤ 8) : pFam (k, l) h ≤ Sh :=
    Finset.single_le_sum (f := fun p : ℕ × ℕ => pFam p h) (fun _ _ => apply_nonneg _ _)
      (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hk, Finset.mem_Iic.mpr hl⟩)
  have hdom : Integrable (fun u : Momentum => ∏ μ : Fin 4, (1 + |u μ|)⁻¹ ^ 2) volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun (_ : Fin 4) (t : ℝ) => (1 + |t|)⁻¹ ^ 2)
      fun _ => integrable_inv_one_add_1d
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hdom.const_mul ((2 : ℝ) ^ 9 * Sg * Sh)) (ae_of_all _ fun u => ?_)).trans_eq ?_
  · have hpos : 0 < ∏ μ : Fin 4, (1 + |u μ|) ^ 2 := Finset.prod_pos fun _ _ => by positivity
    have hinv : (∏ μ : Fin 4, (1 + |u μ|)⁻¹ ^ 2) = (∏ μ : Fin 4, (1 + |u μ|) ^ 2)⁻¹ := by
      simp only [inv_pow, Finset.prod_inv_distrib]
    dsimp only
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hpos, norm_mul]
    have hprod_le : (∏ μ : Fin 4, (1 + |u μ|) ^ 2) ≤ (2 : ℝ) ^ 8 * (1 + ‖u‖ ^ 8) := by
      have h1 : (∏ μ : Fin 4, (1 + |u μ|) ^ 2) ≤ (1 + ‖u‖) ^ 8 := by
        calc _ ≤ ∏ _μ : Fin 4, (1 + ‖u‖) ^ 2 :=
              Finset.prod_le_prod (fun _ _ => by positivity) fun μ _ =>
                pow_le_pow_left₀ (by positivity) (by
                  have := norm_le_pi_norm u μ; rw [Real.norm_eq_abs] at this; linarith) 2
          _ = (1 + ‖u‖) ^ 8 := by simp [Finset.prod_const]; ring
      refine h1.trans ?_
      by_cases hle : ‖u‖ ≤ 1
      · have hle2 : (1 + ‖u‖) ^ 8 ≤ (2 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
        have hnn : 0 ≤ (2 : ℝ) ^ 8 * ‖u‖ ^ 8 := by positivity
        linarith
      · push Not at hle
        have hle2 : (1 + ‖u‖) ^ 8 ≤ (2 * ‖u‖) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
        rw [mul_pow] at hle2
        have hnn : 0 ≤ (2 : ℝ) ^ 8 := by positivity
        linarith
    have hg0' : ‖g u‖ ≤ pFam (0, 0) g := by
      simpa [pFam, pow_zero, one_mul, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 g u
    have hg0 : ‖g u‖ ≤ Sg := hg0'.trans (hSg_ge 0 0 (by omega) (by omega))
    have hg8' : ‖u‖ ^ 8 * ‖g u‖ ≤ pFam (8, 0) g := by
      simpa [pFam, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 8 0 g u
    have hg8 : ‖u‖ ^ 8 * ‖g u‖ ≤ Sg := hg8'.trans (hSg_ge 8 0 le_rfl (by omega))
    have hh0' : ‖h u‖ ≤ pFam (0, 0) h := by
      simpa [pFam, pow_zero, one_mul, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 h u
    have hh0 : ‖h u‖ ≤ Sh := hh0'.trans (hSh_ge 0 0 (by omega) (by omega))
    calc ‖g u‖ * ‖h u‖ * ∏ μ : Fin 4, (1 + |u μ|) ^ 2
        ≤ ‖g u‖ * Sh * ((2 : ℝ) ^ 8 * (1 + ‖u‖ ^ 8)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hh0 (norm_nonneg _)) hprod_le hpos.le
            (mul_nonneg (norm_nonneg _) (le_trans (norm_nonneg _) hh0))
      _ = (2 : ℝ) ^ 8 * (‖g u‖ + ‖u‖ ^ 8 * ‖g u‖) * Sh := by ring
      _ ≤ (2 : ℝ) ^ 8 * (Sg + Sg) * Sh := by
          have hSh_nn : 0 ≤ Sh := le_trans (norm_nonneg _) hh0
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hg0 hg8) (by positivity)) hSh_nn
      _ = (2 : ℝ) ^ 9 * Sg * Sh := by ring
  · rw [integral_const_mul]
    change (2 : ℝ) ^ 9 * Sg * Sh * I1 = (2 : ℝ) ^ 9 * I1 * Sg * Sh
    ring

/-- **4D Euclidean Gaussian White Noise System (`OSSchwingerSystem4D`):**
Full-`𝒮(ℝ^{4n})` OS system supported entirely on coinciding-point diagonals `x_i = x_j`. -/
def ultralocalWhiteNoiseOS4D : OSSchwingerSystem4D where
  S := ultralocalDist
  norm_zero := by
    rw [ultralocalDist_prod]
    let P₀ : Pairing 0 := ⟨Equiv.refl _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    have huniv : (Finset.univ : Finset (Pairing 0)) = {P₀} := by
      ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Equiv.ext fun i => Fin.elim0 i)
    rw [huniv, Finset.sum_singleton]
    exact Finset.prod_eq_one fun e _ => Fin.elim0 e.1
  linear_growth := by
    let I1 : ℝ := ∫ u : Momentum, ∏ μ : Fin 4, (1 + |u μ|)⁻¹ ^ 2
    have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
    let C₂ : ℝ := max 1 (2 ^ 9 * (I1 + 1))
    have hC2_ge1 : 1 ≤ C₂ := le_max_left _ _
    refine ⟨1, C₂, 1, 8, zero_le_one, by positivity, zero_le_one, fun n f => ?_⟩
    rw [ultralocalDist_prod]
    let Sf : Fin n → ℝ := fun i => ∑ p ∈ Finset.Iic 8 ×ˢ Finset.Iic 8, SchwartzMap.seminorm ℂ p.1 p.2 (f i)
    have hSf_nn (i : Fin n) : 0 ≤ Sf i := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
    have hP_bd (P : Pairing n) :
        ‖∏ e : pairsOf P, ∫ u : Momentum, f e.1 u * f (P.1 e.1) u‖ ≤ C₂ ^ n * ∏ i : Fin n, Sf i := by
      rw [norm_prod]
      have h1 : (∏ e : pairsOf P, ‖∫ u : Momentum, f e.1 u * f (P.1 e.1) u‖) ≤
          ∏ e : pairsOf P, (C₂ * (Sf e.1 * Sf (P.1 e.1))) := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun e _ => ?_
        have hbd := norm_integral_mul_le (f e.1) (f (P.1 e.1))
        have hC_ge : (2 : ℝ) ^ 9 * I1 ≤ C₂ := le_trans (by nlinarith) (le_max_right 1 _)
        calc ‖∫ u : Momentum, f e.1 u * f (P.1 e.1) u‖
            ≤ ((2 : ℝ) ^ 9 * I1) * (Sf e.1 * Sf (P.1 e.1)) := by dsimp only [Sf, I1] at hbd ⊢; linarith [hbd]
          _ ≤ C₂ * (Sf e.1 * Sf (P.1 e.1)) :=
              mul_le_mul_of_nonneg_right hC_ge (mul_nonneg (hSf_nn _) (hSf_nn _))
      refine h1.trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      have hpow : C₂ ^ (pairsOf P).card ≤ C₂ ^ n :=
        pow_le_pow_right₀ hC2_ge1 (by have := card_pairsOf_two_mul P; omega)
      have hprod_eq : (∏ e : pairsOf P, Sf e.1 * Sf (P.1 e.1)) = ∏ i : Fin n, Sf i := by
        let sL := pairsOf P; let sR := sL.image P.1
        have hdisj : Disjoint sL sR := Finset.disjoint_left.mpr fun r hrL hrR => by
          obtain ⟨j, hjL, rfl⟩ := Finset.mem_image.mp hrR
          have h1 : P.1 j < P.1 (P.1 j) := (Finset.mem_filter.mp hrL).2
          rw [P.2.1 j] at h1; exact lt_asymm (Finset.mem_filter.mp hjL).2 h1
        have hunion : sL ∪ sR = Finset.univ := by
          ext r; simp only [Finset.mem_union, Finset.mem_univ, iff_true, sL, sR, Finset.mem_image, pairsOf, Finset.mem_filter]
          by_cases h : r < P.1 r
          · exact Or.inl ⟨trivial, h⟩
          · refine Or.inr ⟨P.1 r, ⟨trivial, ?_⟩, P.2.1 r⟩
            rw [P.2.1 r]; exact (lt_or_gt_of_ne (P.2.2 r).symm).resolve_left h
        rw [← hunion, Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => P.1.injective h),
          ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort sL]
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_right hpow (Finset.prod_nonneg fun _ _ => hSf_nn _)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun P _ => hP_bd P).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul, Real.rpow_one]
    have hcard : (Fintype.card (Pairing n) : ℝ) ≤ (Nat.factorial n : ℝ) := by
      have hle : Fintype.card (Pairing n) ≤ Fintype.card (Equiv.Perm (Fin n)) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      rw [Fintype.card_perm, Fintype.card_fin] at hle
      exact_mod_cast hle
    have hnn : 0 ≤ C₂ ^ n * ∏ i : Fin n, Sf i := mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => hSf_nn _)
    calc (Fintype.card (Pairing n) : ℝ) * (C₂ ^ n * ∏ i : Fin n, Sf i)
        ≤ (Nat.factorial n : ℝ) * (C₂ ^ n * ∏ i : Fin n, Sf i) := mul_le_mul_of_nonneg_right hcard hnn
      _ = C₂ ^ n * (Nat.factorial n : ℝ) * ∏ i : Fin n, Sf i := by ring
  trans_inv := ultralocalDist_trans_inv
  so4_inv := ultralocalDist_so4_inv
  reflection_positive N w c := by
    let z : ℂ := ∑ i : Fin N, c i * whiteNoiseWordVal (w i)
    have hQ : (∑ i : Fin N, ∑ j : Fin N,
        star (c i) * c j * evalSchwingerList ultralocalDist (osWordReflect (w i) ++ (w j).map Subtype.val)) =
        star z * z := by
      have hz : star z * z = ∑ i : Fin N, ∑ j : Fin N,
          star (c i * whiteNoiseWordVal (w i)) * (c j * whiteNoiseWordVal (w j)) := by
        dsimp only [z]; rw [star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hz]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [whiteNoise_eval_reflect_append, star_mul']; ring
    dsimp only; rw [hQ]
    constructor
    · simp [mul_comm]
    · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  perm_inv := ultralocalDist_perm_inv

/-- Both `ultralocalWhiteNoiseOS4D` and `trivialVacuumOS4D` map to the EXACT same
`OS1975SchwingerSystem4D` under the forgetful map `OSSchwingerSystem4D.toOS1975`. -/
theorem ultralocalWhiteNoiseOS4D_toOS1975_eq :
    ultralocalWhiteNoiseOS4D.toOS1975 = trivialVacuumOS4D.toOS1975 := by
  have hS : ultralocalWhiteNoiseOS4D.toOS1975.S = trivialVacuumOS4D.toOS1975.S := funext fun n => by
    ext Φ
    cases n with
    | zero =>
      change ultralocalDist 0 Φ.1 = evalSchwartzZeroCLM Φ.1
      unfold ultralocalDist; rw [_root_.sum_apply]
      let P₀ : Pairing 0 := ⟨Equiv.refl _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      have huniv : (Finset.univ : Finset (Pairing 0)) = {P₀} := by
        ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subtype.ext (Equiv.ext fun i => Fin.elim0 i)
      rw [huniv, Finset.sum_singleton]
      change (∫ x : pairsOf P₀ → Momentum, Φ.1 (pairDiag P₀ x)) = Φ.1 Fin.elim0
      have hconst : (fun x : pairsOf P₀ → Momentum => Φ.1 (pairDiag P₀ x)) = fun _ => Φ.1 Fin.elim0 :=
        funext fun x => congrArg Φ.1 (funext fun i => Fin.elim0 i)
      have hvol : (volume : Measure (pairsOf P₀ → Momentum)) Set.univ = 1 := by
        rw [volume_pi]; have : IsEmpty (pairsOf P₀) := ⟨fun e => Fin.elim0 e.1⟩; simp
      rw [hconst, MeasureTheory.integral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul]
    | succ n =>
      change ultralocalDist (n + 1) Φ.1 = 0
      exact ultralocalDist_eq_zero_on_S0 (Nat.succ_pos n) Φ
  cases h1 : ultralocalWhiteNoiseOS4D.toOS1975 with
  | mk S1 _ _ _ _ _ _ =>
    cases h2 : trivialVacuumOS4D.toOS1975 with
    | mk S2 _ _ _ _ _ _ =>
      rw [h1, h2] at hS
      dsimp only at hS
      subst hS
      rfl

/-- `ultralocalWhiteNoiseOS4D` and `trivialVacuumOS4D` are distinct full-`𝒮(ℝ^{4n})` systems,
separated at `n = 2` by `prodSchwartz ![gaussChi0, gaussChi0]`. -/
theorem ultralocalWhiteNoiseOS4D_ne_trivialVacuum :
    ultralocalWhiteNoiseOS4D ≠ trivialVacuumOS4D := by
  intro heq
  have h2 : ultralocalDist 2 (prodSchwartz ![gaussChi0, gaussChi0]) = 0 := by
    have h := congrArg (fun E : OSSchwingerSystem4D => E.S 2 (prodSchwartz ![gaussChi0, gaussChi0])) heq
    exact h
  rw [ultralocalDist_prod] at h2
  let P₀ : Pairing 2 := ⟨Equiv.swap (0 : Fin 2) 1,
    fun i => by fin_cases i <;> decide, fun i => by fin_cases i <;> decide⟩
  have huniv : (Finset.univ : Finset (Pairing 2)) = {P₀} := by
    ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    have h0 : P.1 0 = 1 := by rcases hfin2 (P.1 0) with h | h; exact absurd h (P.2.2 0); exact h
    have h1 : P.1 1 = 0 := by rw [← h0, P.2.1]
    exact Subtype.ext (Equiv.ext fun i => by fin_cases i <;> simp [P₀, h0, h1])
  rw [huniv, Finset.sum_singleton] at h2
  have hp0 : pairsOf P₀ = {0} := by ext i; fin_cases i <;> simp [pairsOf, P₀]
  let G : Fin 2 → ℂ := fun i => ∫ u : Momentum, (![gaussChi0, gaussChi0] i) u * (![gaussChi0, gaussChi0] (P₀.1 i)) u
  change (∏ e : pairsOf P₀, G e.1) = 0 at h2
  rw [Finset.prod_coe_sort (pairsOf P₀) G, hp0, Finset.prod_singleton] at h2
  change (∫ u : Momentum, (![gaussChi0, gaussChi0] (0 : Fin 2)) u * (![gaussChi0, gaussChi0] (P₀.1 0)) u) = 0 at h2
  have hrew : (∫ u : Momentum, (![gaussChi0, gaussChi0] (0 : Fin 2)) u * (![gaussChi0, gaussChi0] (P₀.1 0)) u) =
      ((∫ u : Momentum, Real.exp (-eucNormSq u) : ℝ) : ℂ) := by
    have hofR : (∫ u : Momentum, ((Real.exp (-eucNormSq u) : ℝ) : ℂ)) =
        ((∫ u : Momentum, Real.exp (-eucNormSq u) : ℝ) : ℂ) := integral_ofReal
    rw [← hofR]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    change gaussChi0 u * gaussChi0 u = ((Real.exp (-eucNormSq u) : ℝ) : ℂ)
    rw [gaussChi0_apply, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  rw [hrew] at h2
  have hreal0 : (∫ u : Momentum, Real.exp (-eucNormSq u)) = 0 := Complex.ofReal_eq_zero.mp h2
  have hpos : 0 < ∫ u : Momentum, Real.exp (-eucNormSq u) := by
    have hprod : (fun u : Momentum => Real.exp (-eucNormSq u)) = fun u => ∏ μ : Fin 4, Real.exp (-(u μ) ^ 2) :=
      funext fun u => by rw [Fin.prod_univ_four, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; unfold eucNormSq; ring
    rw [hprod, show (volume : Measure Momentum) = Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ)) from rfl,
      MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : Fin 4) (t : ℝ) => Real.exp (-t ^ 2))]
    exact Finset.prod_pos fun _ _ => by
      have hval : (∫ t : ℝ, Real.exp (-t ^ 2)) = Real.sqrt Real.pi := by simpa using integral_gaussian (1 : ℝ)
      rw [hval]; exact Real.sqrt_pos.mpr Real.pi_pos
  exact hpos.ne' hreal0

/-- **Non-Injectivity of the Forgetful Map `OSSchwingerSystem4D → OS1975SchwingerSystem4D`:**
Diagonal contact terms (such as 4D Gaussian white noise) vanish on `𝒮₀(ℝ^{4n})`, so distinct
full-`𝒮(ℝ^{4n})` OS systems induce the exact same 1975 OS system (and reconstructed Wightman field). -/
theorem not_injective_toOS1975 : ¬ Function.Injective OSSchwingerSystem4D.toOS1975 :=
  fun hinj => ultralocalWhiteNoiseOS4D_ne_trivialVacuum (hinj ultralocalWhiteNoiseOS4D_toOS1975_eq)

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
