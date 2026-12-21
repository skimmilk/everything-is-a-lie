/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.SteenrodA1Algebra

/-!
# Concrete `𝒜(1)`-Module `M_{Spin-ℤ₄}` and Exact Minimal Free `𝒜(1)`-Resolution

Constructs the graded `𝒜(1)`-module `M_{Spin-ℤ₄} = H*(M(2γ₁ - 2ℝ); 𝔽₂)` (`spinZ4Mod`) and its
exact minimal free `𝒜(1)`-resolution `spinZ4Res : MinimalA1Resolution spinZ4Mod 6 12` through
homological degree `S = 6` and internal degree `T = 12`:

- `spinZ4Mod`: `carrier t = 𝔽₂`, `Sq¹ e_t = (t + 2) e_{t+1}`, `Sq² e_t = C(t + 2, 2) e_{t+2}`.
- Finite-coordinate reflection engine flattening `(freeA1Sum L).carrier t` onto
  `Fin (coords L t).length → 𝔽₂` and converting `𝒜(1)`-homomorphisms into explicit `𝔽₂`-linear
  tables for kernel verification of surjectivity, exactness, and minimality.
- `spinZ4Res : MinimalA1Resolution spinZ4Mod 6 12`: explicit minimal generator lists `gens 0..6`
  and sparse 1-or-2-term differentials `d 0..5`.
-/

namespace EverythingIsALie.Topology.AdamsExtSpinZ4

open scoped BigOperators
open EverythingIsALie.Topology.SteenrodA1Algebra

/-! ### Part 1: The `𝒜(1)`-Module `M_{Spin-ℤ₄} = H*(M(2γ₁ - 2ℝ); 𝔽₂)` -/

private lemma two_mul_cast_zmod2 (n : ℕ) : ((2 * n : ℕ) : ZMod 2) = 0 := by
  rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]

private lemma choose_add_two_mod_two (t : ℕ) :
    ((Nat.choose (t + 2) 2 : ℕ) : ZMod 2) = if t % 4 < 2 then 1 else 0 := by
  have hch : Nat.choose (t + 2) 2 = (t + 2) * (t + 1) / 2 := by
    rw [Nat.choose_two_right]; simp
  rw [hch]
  have hmod : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
  have hlt : t % 4 < 4 := Nat.mod_lt t (by omega)
  generalize t / 4 = q at hmod
  generalize t % 4 = r at hmod hlt
  subst hmod
  interval_cases r
  · have h1 : (4 * q + 0 + 2) * (4 * q + 0 + 1) = 2 * (2 * (4 * q ^ 2 + 3 * q) + 1) := by ring
    rw [h1, Nat.mul_div_cancel_left _ (by omega), Nat.cast_add, two_mul_cast_zmod2, zero_add]; rfl
  · have h1 : (4 * q + 1 + 2) * (4 * q + 1 + 1) = 2 * (2 * (4 * q ^ 2 + 5 * q + 1) + 1) := by ring
    rw [h1, Nat.mul_div_cancel_left _ (by omega), Nat.cast_add, two_mul_cast_zmod2, zero_add]; rfl
  · have h1 : (4 * q + 2 + 2) * (4 * q + 2 + 1) = 2 * (2 * (4 * q ^ 2 + 7 * q + 3)) := by ring
    rw [h1, Nat.mul_div_cancel_left _ (by omega), two_mul_cast_zmod2]; rfl
  · have h1 : (4 * q + 3 + 2) * (4 * q + 3 + 1) = 2 * (2 * (4 * q ^ 2 + 9 * q + 5)) := by ring
    rw [h1, Nat.mul_div_cancel_left _ (by omega), two_mul_cast_zmod2]; rfl

private lemma nat_add_two_zmod2 (t : ℕ) :
    ((t + 2 : ℕ) : ZMod 2) = if t % 2 = 1 then 1 else 0 := by
  have hmod : t = 2 * (t / 2) + t % 2 := (Nat.div_add_mod t 2).symm
  have hlt : t % 2 < 2 := Nat.mod_lt t (by omega)
  generalize t / 2 = q at hmod
  generalize t % 2 = r at hmod hlt
  subst hmod
  interval_cases r
  · have h1 : 2 * q + 0 + 2 = 2 * (q + 1) := by omega
    rw [h1, two_mul_cast_zmod2]; rfl
  · have h1 : 2 * q + 1 + 2 = 2 * (q + 1) + 1 := by omega
    rw [h1, Nat.cast_add, two_mul_cast_zmod2, zero_add]; rfl

/-- Concrete `𝒜(1)`-module `M_{Spin-ℤ₄} = H*(M(2γ₁ - 2ℝ); 𝔽₂)`:
`carrier t = 𝔽₂`, `Sq¹ e_t = (t + 2) e_{t+1}`, `Sq² e_t = C(t + 2, 2) e_{t+2}`. -/
def spinZ4Mod : GradedA1Module where
  carrier _ := ZMod 2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 t := ((t + 2 : ℕ) : ZMod 2) • LinearMap.id
  actSq2 t := ((Nat.choose (t + 2) 2 : ℕ) : ZMod 2) • LinearMap.id
  sq1_sq1 t x := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, nat_add_two_zmod2]
    have hlt : t % 2 < 2 := Nat.mod_lt t (by omega)
    have h1 : (t + 1) % 2 = (t % 2 + 1) % 2 := by omega
    rw [h1]; generalize t % 2 = r at hlt; interval_cases r <;> simp
  sq2_sq2 t x := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      choose_add_two_mod_two, nat_add_two_zmod2]
    have hlt : t % 4 < 4 := Nat.mod_lt t (by omega)
    have hm2 : t % 2 = (t % 4) % 2 := by omega
    have hm14 : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
    have hm24 : (t + 2) % 4 = (t % 4 + 2) % 4 := by omega
    have hm32 : (t + 3) % 2 = (t % 4 + 3) % 2 := by omega
    rw [hm2, hm14, hm24, hm32]
    generalize t % 4 = r at hlt; interval_cases r <;> simp

/-- Low-degree `Sq¹` and `Sq²` actions on `spinZ4Mod` (`t = 0, 1, 2, 3`). -/
theorem spinZ4Mod_low_action :
    spinZ4Mod.actSq1 0 (1 : ZMod 2) = (0 : ZMod 2) ∧
    spinZ4Mod.actSq2 0 (1 : ZMod 2) = (1 : ZMod 2) ∧
    spinZ4Mod.actSq1 1 (1 : ZMod 2) = (1 : ZMod 2) ∧
    spinZ4Mod.actSq2 1 (1 : ZMod 2) = (1 : ZMod 2) ∧
    spinZ4Mod.actSq1 2 (1 : ZMod 2) = (0 : ZMod 2) ∧
    spinZ4Mod.actSq2 2 (1 : ZMod 2) = (0 : ZMod 2) ∧
    spinZ4Mod.actSq1 3 (1 : ZMod 2) = (1 : ZMod 2) ∧
    spinZ4Mod.actSq2 3 (1 : ZMod 2) = (0 : ZMod 2) := by
  simp only [spinZ4Mod]
  decide

/-- Periodic scalar coefficient of `𝒜(1)` basis element `b` acting on `e_t ∈ spinZ4Mod`. -/
def spinZ4ActVal (b : Fin 8) (t : ℕ) : ZMod 2 :=
  let s1 (n : ℕ) : ZMod 2 := if n % 2 = 1 then 1 else 0
  let s2 (n : ℕ) : ZMod 2 := if n % 4 < 2 then 1 else 0
  match b with
  | 0 => 1
  | 1 => s1 t
  | 2 => s2 t
  | 3 => s1 (t + 2) * s2 t
  | 4 => s2 (t + 1) * s1 t
  | 5 => s1 (t + 3) * (s2 (t + 1) * s1 t)
  | 6 => s2 (t + 3) * (s1 (t + 2) * s2 t)
  | 7 => s1 (t + 5) * (s2 (t + 3) * (s1 (t + 2) * s2 t))

private lemma spinZ4Mod_actBasis_eq (b : Fin 8) (t : ℕ) (x : ZMod 2) :
    (spinZ4Mod.actBasis b t x : ZMod 2) = spinZ4ActVal b t * x := by
  fin_cases b
  · change x = 1 * x; rw [one_mul]
  · change ((t + 2 : ℕ) : ZMod 2) * x = _; rw [nat_add_two_zmod2]; rfl
  · change ((Nat.choose (t + 2) 2 : ℕ) : ZMod 2) * x = _; rw [choose_add_two_mod_two]; rfl
  · change ((t + 2 + 2 : ℕ) : ZMod 2) * (((Nat.choose (t + 2) 2 : ℕ) : ZMod 2) * x) = _
    rw [nat_add_two_zmod2, choose_add_two_mod_two]; unfold spinZ4ActVal; ring
  · change ((Nat.choose (t + 1 + 2) 2 : ℕ) : ZMod 2) * (((t + 2 : ℕ) : ZMod 2) * x) = _
    rw [choose_add_two_mod_two, nat_add_two_zmod2]; unfold spinZ4ActVal; ring
  · change ((t + 3 + 2 : ℕ) : ZMod 2) *
      (((Nat.choose (t + 1 + 2) 2 : ℕ) : ZMod 2) * (((t + 2 : ℕ) : ZMod 2) * x)) = _
    rw [nat_add_two_zmod2, choose_add_two_mod_two, nat_add_two_zmod2]; unfold spinZ4ActVal; ring
  · change ((Nat.choose (t + 3 + 2) 2 : ℕ) : ZMod 2) *
      (((t + 2 + 2 : ℕ) : ZMod 2) * (((Nat.choose (t + 2) 2 : ℕ) : ZMod 2) * x)) = _
    rw [choose_add_two_mod_two, nat_add_two_zmod2, choose_add_two_mod_two]; unfold spinZ4ActVal; ring
  · change ((t + 5 + 2 : ℕ) : ZMod 2) * (((Nat.choose (t + 3 + 2) 2 : ℕ) : ZMod 2) *
      (((t + 2 + 2 : ℕ) : ZMod 2) * (((Nat.choose (t + 2) 2 : ℕ) : ZMod 2) * x))) = _
    rw [nat_add_two_zmod2, choose_add_two_mod_two, nat_add_two_zmod2, choose_add_two_mod_two]
    unfold spinZ4ActVal; ring

/-! ### Part 2: Finite-Coordinate Reflection Engine for Free `𝒜(1)`-Complexes -/

/-- Ordered list of basis coordinates `(i, b)` of `(freeA1Sum L).carrier t`. -/
def coords (L : List ℕ) (t : ℕ) : List (Fin L.length × Fin 8) :=
  ((List.finRange L.length).flatMap fun i =>
    (List.finRange 8).map fun b => (i, b)).filter (fun p => L.get p.1 + basisDeg p.2 == t)

private lemma coords_nodup (L : List ℕ) (t : ℕ) : (coords L t).Nodup := by
  unfold coords
  refine List.Nodup.filter _ ?_
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_finRange 8).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
  refine (List.nodup_finRange L.length).pairwise_of_forall_ne fun i _ j _ hij => ?_
  intro p hp1 hp2
  simp only [List.mem_map] at hp1 hp2
  rcases hp1 with ⟨_, _, rfl⟩
  rcases hp2 with ⟨_, _, h2⟩
  exact hij (Prod.mk.inj h2).1.symm

private lemma mem_coords_iff (L : List ℕ) (t : ℕ) (p : Fin L.length × Fin 8) :
    p ∈ coords L t ↔ L.get p.1 + basisDeg p.2 = t := by
  simp [coords, List.mem_flatMap, List.mem_finRange]

private lemma coords_get_deg (L : List ℕ) (t : ℕ) (k : Fin (coords L t).length) :
    L.get ((coords L t).get k).1 + basisDeg ((coords L t).get k).2 = t :=
  (mem_coords_iff L t _).mp (List.get_mem _ _)

/-- Linear equivalence flattening `(freeA1Sum L).carrier t` onto `Fin (coords L t).length → ZMod 2`. -/
def carrierEquiv (L : List ℕ) (t : ℕ) :
    (freeA1Sum L).carrier t ≃ₗ[ZMod 2] (Fin (coords L t).length → ZMod 2) where
  toFun v k := v ((coords L t).get k).1 ⟨((coords L t).get k).2, coords_get_deg L t k⟩
  invFun w i b := ∑ k : Fin (coords L t).length, if (coords L t).get k = (i, b.1) then w k else 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    funext i b; dsimp only
    have hmem : (i, b.1) ∈ coords L t := (mem_coords_iff L t (i, b.1)).mpr b.2
    rcases List.mem_iff_get.mp hmem with ⟨k0, hk0⟩
    rw [Finset.sum_eq_single k0]
    · simp only [hk0, ↓reduceIte]
      rcases b with ⟨b, hb⟩
      have hi : ((coords L t).get k0).1 = i := congrArg Prod.fst hk0
      have hb' : ((coords L t).get k0).2 = b := congrArg Prod.snd hk0
      subst hi; subst hb'; rfl
    · intro k _ hk
      have hne : (coords L t).get k ≠ (i, b.1) := by
        rw [← hk0]; exact fun h => hk ((List.nodup_iff_injective_get.mp (coords_nodup L t)) h)
      exact if_neg hne
    · intro h; exact absurd (Finset.mem_univ k0) h
  right_inv w := by
    funext k; dsimp only
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      have hne : (coords L t).get k' ≠ (coords L t).get k :=
        fun h => hk' ((List.nodup_iff_injective_get.mp (coords_nodup L t)) h)
      exact if_neg hne
    · intro h; exact absurd (Finset.mem_univ k) h

/-- Construct generator images in `freeA1Sum L₂` from a table `entry i j a`. -/
def mkFreeImgs {L₁ L₂ : List ℕ} (entry : Fin L₁.length → Fin L₂.length → Fin 8 → ZMod 2) :
    ∀ i : Fin L₁.length, (freeA1Sum L₂).carrier (L₁.get i) :=
  fun i j a => entry i j a.1

/-- `A1Hom (freeA1Sum L₁) (freeA1Sum L₂)` determined by generator image table `entry`. -/
def mkFreeHom {L₁ L₂ : List ℕ} (entry : Fin L₁.length → Fin L₂.length → Fin 8 → ZMod 2) :
    A1Hom (freeA1Sum L₁) (freeA1Sum L₂) :=
  (freeA1SumHomEquiv L₁ (freeA1Sum L₂)).symm (mkFreeImgs entry)

private lemma isMinimalDiff_mkFreeHom {L₁ L₂ : List ℕ}
    (entry : Fin L₁.length → Fin L₂.length → Fin 8 → ZMod 2)
    (h0 : ∀ i j, entry i j 0 = 0) : IsMinimalDiff (mkFreeHom entry) := by
  intro i j hb
  have hgen : (mkFreeHom entry).toFun (L₁.get i) (freeA1SumGen L₁ i) = mkFreeImgs entry i :=
    congrFun ((freeA1SumHomEquiv L₁ (freeA1Sum L₂)).apply_symm_apply (mkFreeImgs entry)) i
  rw [hgen]; exact h0 i j

/-- Matrix coefficient of `mkFreeHom entry` sending basis `(i, b)` to `(j, c)`. -/
def diffCoeff {L₁ L₂ : List ℕ} (entry : Fin L₁.length → Fin L₂.length → Fin 8 → ZMod 2)
    (i : Fin L₁.length) (b : Fin 8) (j : Fin L₂.length) (c : Fin 8) : ZMod 2 :=
  ∑ a : Fin 8, if L₂.get j + basisDeg a = L₁.get i ∧ basisMul b a = some c then entry i j a else 0

/-- Degree-`t` matrix table of `mkFreeHom entry` in the `coords` bases. -/
def diffMat {L₁ L₂ : List ℕ} (entry : Fin L₁.length → Fin L₂.length → Fin 8 → ZMod 2) (t : ℕ)
    (r : Fin (coords L₂ t).length) (c : Fin (coords L₁ t).length) : ZMod 2 :=
  diffCoeff entry ((coords L₁ t).get c).1 ((coords L₁ t).get c).2
    ((coords L₂ t).get r).1 ((coords L₂ t).get r).2

private lemma castDeg_freeA1Sum_eval (L : List ℕ) {t₁ t₂ : ℕ} (h : t₁ = t₂)
    (v : (freeA1Sum L).carrier t₁) (j : Fin L.length) (c : Fin 8)
    (hc : L.get j + basisDeg c = t₂) :
    ((freeA1Sum L).castDeg h v) j ⟨c, hc⟩ = v j ⟨c, hc.trans h.symm⟩ := by
  subst h; rfl

private lemma sum_coords_eq {L : List ℕ} {t : ℕ}
    (F : Fin L.length → Fin 8 → ZMod 2) :
    (∑ k : Fin (coords L t).length, F ((coords L t).get k).1 ((coords L t).get k).2) =
    ∑ i : Fin L.length, ∑ b : { b : Fin 8 // L.get i + basisDeg b = t }, F i b.1 := by
  classical
  rw [show (∑ i : Fin L.length, ∑ b : { b : Fin 8 // L.get i + basisDeg b = t }, F i b.1) =
      ∑ x : (Σ i : Fin L.length, { b : Fin 8 // L.get i + basisDeg b = t }), F x.1 x.2.1 from
    (Fintype.sum_sigma (fun x : Σ i : Fin L.length, { b : Fin 8 // L.get i + basisDeg b = t } =>
      F x.1 x.2.1)).symm]
  refine Finset.sum_bij (fun k _ => ⟨((coords L t).get k).1, ⟨((coords L t).get k).2, coords_get_deg L t k⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun k1 _ k2 _ h => by
      have h1 : ((coords L t).get k1).1 = ((coords L t).get k2).1 := congrArg Sigma.fst h
      have h2 : ((coords L t).get k1).2 = ((coords L t).get k2).2 :=
        congrArg (fun x : Σ i : Fin L.length, { b : Fin 8 // L.get i + basisDeg b = t } => x.2.1) h
      exact (List.nodup_iff_injective_get.mp (coords_nodup L t)) (Prod.ext h1 h2))
    (fun ⟨i, ⟨b, hb⟩⟩ _ => by
      rcases List.mem_iff_get.mp ((mem_coords_iff L t (i, b)).mpr hb) with ⟨k, hk⟩
      refine ⟨k, Finset.mem_univ _, ?_⟩
      have hi : ((coords L t).get k).1 = i := congrArg Prod.fst hk
      have hb' : ((coords L t).get k).2 = b := congrArg Prod.snd hk
      cases hi; cases hb'; rfl)
    (fun _ _ => rfl)

private lemma mkFreeHom_eq_matApply {L₁ L₂ : List ℕ}
    (entry : Fin L₁.length → Fin L₂.length → Fin 8 → ZMod 2)
    (t : ℕ) (v : (freeA1Sum L₁).carrier t) (r : Fin (coords L₂ t).length) :
    carrierEquiv L₂ t ((mkFreeHom entry).toFun t v) r =
      ∑ c : Fin (coords L₁ t).length, diffMat entry t r c * carrierEquiv L₁ t v c := by
  set j := ((coords L₂ t).get r).1
  set c := ((coords L₂ t).get r).2
  have hc : L₂.get j + basisDeg c = t := coords_get_deg L₂ t r
  change ((mkFreeHom entry).toFun t v) j ⟨c, hc⟩ = _
  have heval : ∀ (S : Finset (Fin L₁.length)) (G : Fin L₁.length → (freeA1Sum L₂).carrier t),
      (∑ i ∈ S, G i) j ⟨c, hc⟩ = ∑ i ∈ S, G i j ⟨c, hc⟩ := by
    intro S G; classical
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg (G a j ⟨c, hc⟩ + ·) ih
  have heval2 : ∀ (i : Fin L₁.length) (S : Finset { b : Fin 8 // L₁.get i + basisDeg b = t })
      (G : { b : Fin 8 // L₁.get i + basisDeg b = t } → (freeA1Sum L₂).carrier t),
      (∑ b ∈ S, G b) j ⟨c, hc⟩ = ∑ b ∈ S, G b j ⟨c, hc⟩ := by
    intro i S G; classical
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg (G a j ⟨c, hc⟩ + ·) ih
  change (∑ i : Fin L₁.length, ∑ b : { b : Fin 8 // L₁.get i + basisDeg b = t },
    v i b • (freeA1Sum L₂).castDeg b.2 ((freeA1Sum L₂).actBasis b.1 (L₁.get i) (mkFreeImgs entry i))) j ⟨c, hc⟩ = _
  rw [heval]
  simp_rw [heval2]
  have hterm : ∀ (i : Fin L₁.length) (b : { b : Fin 8 // L₁.get i + basisDeg b = t }),
      (v i b • (freeA1Sum L₂).castDeg b.2
        ((freeA1Sum L₂).actBasis b.1 (L₁.get i) (mkFreeImgs entry i))) j ⟨c, hc⟩ =
      v i b * diffCoeff entry i b.1 j c := by
    intro i b
    change v i b * ((freeA1Sum L₂).castDeg b.2
      ((freeA1Sum L₂).actBasis b.1 (L₁.get i) (mkFreeImgs entry i))) j ⟨c, hc⟩ = _
    congr 1
    rw [castDeg_freeA1Sum_eval, freeA1Sum_actBasis, freeA1Gen_actBasis]
    simp only [freeA1ActFun, mkFreeImgs, diffCoeff]
    classical
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun a _ => a.1)
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun a ha => by
        rcases (Finset.mem_filter.mp ha).2 with ⟨hd, hm⟩
        exact ⟨⟨a, hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩)
      (fun _ _ => rfl)
  simp_rw [hterm]
  have hcongr :
      (∑ i : Fin L₁.length, ∑ b : { b : Fin 8 // L₁.get i + basisDeg b = t },
        v i b * diffCoeff entry i b.1 j c) =
      ∑ i : Fin L₁.length, ∑ b : { b : Fin 8 // L₁.get i + basisDeg b = t },
        (if h : L₁.get i + basisDeg b.1 = t then v i ⟨b.1, h⟩ * diffCoeff entry i b.1 j c else 0) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ⟨b, hb⟩ _ => by
      dsimp only; rw [dif_pos hb]
  rw [hcongr, ← sum_coords_eq (L := L₁) (t := t) (fun i b =>
    if h : L₁.get i + basisDeg b = t then v i ⟨b, h⟩ * diffCoeff entry i b j c else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dif_pos (coords_get_deg L₁ t k)]
  change v ((coords L₁ t).get k).1 ⟨((coords L₁ t).get k).2, _⟩ * diffCoeff entry _ _ j c =
    diffCoeff entry _ _ j c * v ((coords L₁ t).get k).1 ⟨((coords L₁ t).get k).2, _⟩
  exact mul_comm _ _

/-- Row vector of `(freeA1SumHomEquiv L₀ spinZ4Mod).symm imgs0` in degree `t`. -/
def modRow {L₀ : List ℕ} (imgs0 : Fin L₀.length → ZMod 2) (t : ℕ) :
    Fin (coords L₀ t).length → ZMod 2 :=
  fun k => imgs0 ((coords L₀ t).get k).1 * spinZ4ActVal ((coords L₀ t).get k).2 (L₀.get ((coords L₀ t).get k).1)

private lemma mkModHom_eq_sum {L₀ : List ℕ} (imgs0 : Fin L₀.length → ZMod 2)
    (t : ℕ) (v : (freeA1Sum L₀).carrier t) :
    ((freeA1SumHomEquiv L₀ spinZ4Mod).symm imgs0).toFun t v =
      ∑ k : Fin (coords L₀ t).length, modRow imgs0 t k * carrierEquiv L₀ t v k := by
  change (∑ i : Fin L₀.length, ∑ b : { b : Fin 8 // L₀.get i + basisDeg b = t },
    v i b • spinZ4Mod.castDeg b.2 (spinZ4Mod.actBasis b.1 (L₀.get i) (imgs0 i))) = _
  have hcast : ∀ {t₁ t₂ : ℕ} (h : t₁ = t₂) (x : ZMod 2), spinZ4Mod.castDeg h x = x := by
    rintro t₁ _ rfl x; rfl
  have hcongr :
      (∑ i : Fin L₀.length, ∑ b : { b : Fin 8 // L₀.get i + basisDeg b = t },
        v i b • spinZ4Mod.castDeg b.2 (spinZ4Mod.actBasis b.1 (L₀.get i) (imgs0 i))) =
      ∑ i : Fin L₀.length, ∑ b : { b : Fin 8 // L₀.get i + basisDeg b = t },
        (if h : L₀.get i + basisDeg b.1 = t then v i ⟨b.1, h⟩ * (spinZ4ActVal b.1 (L₀.get i) * imgs0 i) else 0) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ⟨b, hb⟩ _ => by
      dsimp only
      rw [dif_pos hb]
      let y : ZMod 2 := spinZ4Mod.castDeg hb (spinZ4Mod.actBasis b (L₀.get i) (imgs0 i))
      have hy : y = spinZ4ActVal b (L₀.get i) * imgs0 i :=
        (hcast hb (spinZ4Mod.actBasis b (L₀.get i) (imgs0 i))).trans
          (spinZ4Mod_actBasis_eq b (L₀.get i) (imgs0 i))
      change v i ⟨b, hb⟩ * y = _
      rw [hy]
  rw [hcongr, ← sum_coords_eq (L := L₀) (t := t) (fun i b =>
    if h : L₀.get i + basisDeg b = t then v i ⟨b, h⟩ * (spinZ4ActVal b (L₀.get i) * imgs0 i) else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dif_pos (coords_get_deg L₀ t k)]
  change v ((coords L₀ t).get k).1 ⟨((coords L₀ t).get k).2, _⟩ *
      (spinZ4ActVal ((coords L₀ t).get k).2 (L₀.get ((coords L₀ t).get k).1) * imgs0 ((coords L₀ t).get k).1) =
    (imgs0 ((coords L₀ t).get k).1 * spinZ4ActVal ((coords L₀ t).get k).2 (L₀.get ((coords L₀ t).get k).1)) *
      v ((coords L₀ t).get k).1 ⟨((coords L₀ t).get k).2, _⟩
  ring

/-- Binary decoding of `y < 2 ^ m` to a vector in `Fin m → ZMod 2`. -/
def bitVec (m : ℕ) (y : ℕ) (j : Fin m) : ZMod 2 :=
  (((y / 2 ^ j.1) % 2 : ℕ) : ZMod 2)

private lemma bitVec_surj (m : ℕ) (v : Fin m → ZMod 2) :
    ∃ y : Fin (2 ^ m), bitVec m y.1 = v := by
  induction m with
  | zero => exact ⟨⟨0, by decide⟩, funext fun j => Fin.elim0 j⟩
  | succ m ih =>
    rcases ih (fun j : Fin m => v j.succ) with ⟨⟨y, hy⟩, hvy⟩
    have hv0 : (v 0).val < 2 := ZMod.val_lt (v 0)
    refine ⟨⟨(v 0).val + 2 * y, by rw [pow_succ']; omega⟩, funext fun j => ?_⟩
    refine Fin.cases ?_ ?_ j
    · simp only [bitVec, Fin.val_zero, pow_zero, Nat.div_one]
      have hmod : ((v 0).val + 2 * y) % 2 = (v 0).val := by omega
      rw [hmod, ZMod.natCast_zmod_val]
    · intro k
      have hk := congrFun hvy k
      simp only [bitVec, Fin.val_succ, pow_succ'] at hk ⊢
      have hdiv : ((v 0).val + 2 * y) / (2 * 2 ^ k.1) = y / 2 ^ k.1 := by
        rw [← Nat.div_div_eq_div_mul]; congr 1; omega
      rw [hdiv]; exact hk

private lemma surj_of_row_check {L₀ : List ℕ} (imgs0 : Fin L₀.length → ZMod 2) (T : ℕ)
    (hcheck : ∀ t : Fin (T + 1), ∃ k : Fin (coords L₀ t.1).length, modRow imgs0 t.1 k = 1) :
    ∀ t ≤ T, Function.Surjective (((freeA1SumHomEquiv L₀ spinZ4Mod).symm imgs0).toFun t) := by
  intro t ht (c : ZMod 2)
  rcases hcheck ⟨t, by omega⟩ with ⟨k, hk⟩
  refine ⟨(carrierEquiv L₀ t).symm (fun j => if j = k then c else 0), ?_⟩
  rw [mkModHom_eq_sum, LinearEquiv.apply_symm_apply]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte, hk, one_mul]; rfl
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma exact_zero_of_check {L₀ L₁ : List ℕ}
    (imgs0 : Fin L₀.length → ZMod 2)
    (entry : Fin L₁.length → Fin L₀.length → Fin 8 → ZMod 2) (T : ℕ)
    (hcheck : ∀ t : Fin (T + 1), ∀ y : Fin (2 ^ (coords L₀ t.1).length),
      (∑ j : Fin (coords L₀ t.1).length, modRow imgs0 t.1 j * bitVec _ y.1 j = 0) ↔
      (∃ x : Fin (2 ^ (coords L₁ t.1).length), ∀ j : Fin (coords L₀ t.1).length,
        ∑ c : Fin (coords L₁ t.1).length, diffMat entry t.1 j c * bitVec _ x.1 c = bitVec _ y.1 j)) :
    ExactA1Step (mkFreeHom entry) ((freeA1SumHomEquiv L₀ spinZ4Mod).symm imgs0) T := by
  intro t ht
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, mkModHom_eq_sum]
  rcases bitVec_surj (coords L₀ t).length (carrierEquiv L₀ t v) with ⟨y, hy⟩
  have hiff := hcheck ⟨t, by omega⟩ y
  rw [← hy]
  constructor
  · rintro ⟨u, rfl⟩
    rcases bitVec_surj (coords L₁ t).length (carrierEquiv L₁ t u) with ⟨x, hx⟩
    exact hiff.mpr ⟨x, fun j => by
      have hj := mkFreeHom_eq_matApply entry t u j
      rw [← hx, ← hy] at hj; exact hj.symm⟩
  · intro hker
    rcases hiff.mp hker with ⟨x, hx⟩
    refine ⟨(carrierEquiv L₁ t).symm (bitVec _ x.1), (carrierEquiv L₀ t).injective ?_⟩
    funext j
    rw [mkFreeHom_eq_matApply, LinearEquiv.apply_symm_apply, ← hy]
    exact hx j

private lemma exact_step_of_check {L₁ L₂ L₃ : List ℕ}
    (e1 : Fin L₁.length → Fin L₂.length → Fin 8 → ZMod 2)
    (e2 : Fin L₂.length → Fin L₃.length → Fin 8 → ZMod 2) (T : ℕ)
    (hcheck : ∀ t : Fin (T + 1), ∀ y : Fin (2 ^ (coords L₂ t.1).length),
      (∀ r : Fin (coords L₃ t.1).length,
        ∑ j : Fin (coords L₂ t.1).length, diffMat e2 t.1 r j * bitVec _ y.1 j = 0) ↔
      (∃ x : Fin (2 ^ (coords L₁ t.1).length), ∀ j : Fin (coords L₂ t.1).length,
        ∑ c : Fin (coords L₁ t.1).length, diffMat e1 t.1 j c * bitVec _ x.1 c = bitVec _ y.1 j)) :
    ExactA1Step (mkFreeHom e1) (mkFreeHom e2) T := by
  intro t ht
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  rcases bitVec_surj (coords L₂ t).length (carrierEquiv L₂ t v) with ⟨y, hy⟩
  have hiff := hcheck ⟨t, by omega⟩ y
  have hker_iff : (mkFreeHom e2).toFun t v = 0 ↔
      ∀ r : Fin (coords L₃ t).length,
        ∑ j : Fin (coords L₂ t).length, diffMat e2 t r j * bitVec _ y.1 j = 0 := by
    rw [← (carrierEquiv L₃ t).map_eq_zero_iff, funext_iff]
    refine forall_congr' fun r => ?_
    rw [mkFreeHom_eq_matApply, ← hy]; rfl
  rw [hker_iff]
  constructor
  · rintro ⟨u, rfl⟩
    rcases bitVec_surj (coords L₁ t).length (carrierEquiv L₁ t u) with ⟨x, hx⟩
    exact hiff.mpr ⟨x, fun j => by
      have hj := mkFreeHom_eq_matApply e1 t u j
      rw [← hx, ← hy] at hj; exact hj.symm⟩
  · intro hker
    rcases hiff.mp hker with ⟨x, hx⟩
    refine ⟨(carrierEquiv L₁ t).symm (bitVec _ x.1), (carrierEquiv L₂ t).injective ?_⟩
    funext j
    rw [mkFreeHom_eq_matApply, LinearEquiv.apply_symm_apply, ← hy]
    exact hx j

/-! ### Part 3: Concrete Minimal Free `𝒜(1)`-Resolution of `spinZ4Mod` (`S = 6, T = 12`) -/

/-- Minimal free generator degrees of `spinZ4Res` through homological degree `s = 6` (`t ≤ 12`). -/
def spinZ4Gens : ℕ → List ℕ
  | 0 => [0, 1, 5, 9]
  | 1 => [1, 2, 6, 10]
  | 2 => [2, 6, 7, 11]
  | 3 => [3, 7, 8, 12]
  | 4 => [4, 8, 12]
  | 5 => [5, 9]
  | 6 => [6, 10]
  | _ => []

/-- Generator image tables for `d s : F_{s+1} → F_s` (`s = 0..5`). -/
def spinZ4Entry (s : ℕ) :
    Fin (spinZ4Gens (s + 1)).length → Fin (spinZ4Gens s).length → Fin 8 → ZMod 2 :=
  match s with
  | 0 => fun i j b =>
      if (i.1 = 0 ∧ j.1 = 0 ∧ b = 1) ∨
         (i.1 = 1 ∧ ((j.1 = 0 ∧ b = 2) ∨ (j.1 = 1 ∧ b = 1))) ∨
         (i.1 = 2 ∧ ((j.1 = 1 ∧ b = 6) ∨ (j.1 = 2 ∧ b = 1))) ∨
         (i.1 = 3 ∧ ((j.1 = 2 ∧ b = 6) ∨ (j.1 = 3 ∧ b = 1)))
      then 1 else 0
  | 1 => fun i j b =>
      if (i.1 = 0 ∧ j.1 = 0 ∧ b = 1) ∨
         (i.1 = 1 ∧ ((j.1 = 0 ∧ b = 6) ∨ (j.1 = 1 ∧ b = 5))) ∨
         (i.1 = 2 ∧ ((j.1 = 1 ∧ b = 6) ∨ (j.1 = 2 ∧ b = 1))) ∨
         (i.1 = 3 ∧ ((j.1 = 2 ∧ b = 6) ∨ (j.1 = 3 ∧ b = 1)))
      then 1 else 0
  | 2 => fun i j b =>
      if (i.1 = 0 ∧ j.1 = 0 ∧ b = 1) ∨
         (i.1 = 1 ∧ ((j.1 = 0 ∧ b = 6) ∨ (j.1 = 1 ∧ b = 1))) ∨
         (i.1 = 2 ∧ ((j.1 = 1 ∧ b = 2) ∨ (j.1 = 2 ∧ b = 1))) ∨
         (i.1 = 3 ∧ ((j.1 = 2 ∧ b = 6) ∨ (j.1 = 3 ∧ b = 1)))
      then 1 else 0
  | 3 => fun i j b =>
      if (i.1 = 0 ∧ j.1 = 0 ∧ b = 1) ∨
         (i.1 = 1 ∧ ((j.1 = 0 ∧ b = 6) ∨ (j.1 = 1 ∧ b = 1))) ∨
         (i.1 = 2 ∧ ((j.1 = 1 ∧ b = 6) ∨ (j.1 = 2 ∧ b = 5)))
      then 1 else 0
  | 4 => fun i j b =>
      if (i.1 = 0 ∧ j.1 = 0 ∧ b = 1) ∨
         (i.1 = 1 ∧ ((j.1 = 0 ∧ b = 6) ∨ (j.1 = 1 ∧ b = 1)))
      then 1 else 0
  | 5 => fun i j b =>
      if (i.1 = 0 ∧ j.1 = 0 ∧ b = 1) ∨
         (i.1 = 1 ∧ ((j.1 = 0 ∧ b = 6) ∨ (j.1 = 1 ∧ b = 1)))
      then 1 else 0
  | _ => fun _ _ _ => 0

/-- Augmentation `d₀ : F_0 → M_{Spin-ℤ₄}` sending each of the 4 generators to `1`. -/
def spinZ4D0 : A1Hom (freeA1Sum (spinZ4Gens 0)) spinZ4Mod :=
  (freeA1SumHomEquiv (spinZ4Gens 0) spinZ4Mod).symm (fun _ => (1 : ZMod 2))

/-- Differential `d_s : F_{s+1} → F_s` of the minimal free `𝒜(1)`-resolution. -/
def spinZ4Diff (s : ℕ) :
    A1Hom (freeA1Sum (spinZ4Gens (s + 1))) (freeA1Sum (spinZ4Gens s)) :=
  mkFreeHom (spinZ4Entry s)

private theorem spinZ4_d0_surj : ∀ t ≤ 12, Function.Surjective (spinZ4D0.toFun t) :=
  surj_of_row_check (L₀ := spinZ4Gens 0) (fun _ => (1 : ZMod 2)) 12 (by decide)

private theorem spinZ4_exact_zero : ExactA1Step (spinZ4Diff 0) spinZ4D0 12 :=
  exact_zero_of_check (L₀ := spinZ4Gens 0) (L₁ := spinZ4Gens 1) (fun _ => (1 : ZMod 2))
    (spinZ4Entry 0) 12 (by decide)

private theorem spinZ4_exact_step_0 : ExactA1Step (spinZ4Diff 1) (spinZ4Diff 0) 12 :=
  exact_step_of_check (spinZ4Entry 1) (spinZ4Entry 0) 12 (by decide)

private theorem spinZ4_exact_step_1 : ExactA1Step (spinZ4Diff 2) (spinZ4Diff 1) 12 :=
  exact_step_of_check (spinZ4Entry 2) (spinZ4Entry 1) 12 (by decide)

private theorem spinZ4_exact_step_2 : ExactA1Step (spinZ4Diff 3) (spinZ4Diff 2) 12 :=
  exact_step_of_check (spinZ4Entry 3) (spinZ4Entry 2) 12 (by decide)

private theorem spinZ4_exact_step_3 : ExactA1Step (spinZ4Diff 4) (spinZ4Diff 3) 12 :=
  exact_step_of_check (spinZ4Entry 4) (spinZ4Entry 3) 12 (by decide)

private theorem spinZ4_exact_step_4 : ExactA1Step (spinZ4Diff 5) (spinZ4Diff 4) 12 :=
  exact_step_of_check (spinZ4Entry 5) (spinZ4Entry 4) 12 (by decide)

/-- **Exact Minimal Free `𝒜(1)`-Resolution of `M_{Spin-ℤ₄}` through `(S = 6, T = 12)`.** -/
def spinZ4Res : MinimalA1Resolution spinZ4Mod 6 12 where
  gens := spinZ4Gens
  d0 := spinZ4D0
  d := spinZ4Diff
  d0_surj := spinZ4_d0_surj
  exact_zero _ := spinZ4_exact_zero
  exact_succ s hs := by
    match s with
    | 0 => exact spinZ4_exact_step_0
    | 1 => exact spinZ4_exact_step_1
    | 2 => exact spinZ4_exact_step_2
    | 3 => exact spinZ4_exact_step_3
    | 4 => exact spinZ4_exact_step_4
    | _ + 5 => omega
  minimal s hs := by
    refine isMinimalDiff_mkFreeHom (spinZ4Entry s) ?_
    match s with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | _ + 6 => omega

end EverythingIsALie.Topology.AdamsExtSpinZ4
