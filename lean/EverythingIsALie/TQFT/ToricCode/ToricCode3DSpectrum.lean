/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.TQFT.ToricCode.ToricCode3DLattice

/-!
# 3D Toric Code Spectrum: Volume-Uniform Gap (`Δ = 4`) and Exact 8-Fold Degeneracy

Proves on every periodic cubic 3-torus `T³(Lx, Ly, Lz)` with `Lx, Ly, Lz ≥ 2`:
1. **Volume-uniform spectral gap `Δ ≥ 4`** (`spectral_gap_uniform`): every nonzero simultaneous
   stabilizer eigenstate outside `groundSpace3D` has energy `E ≥ E₀ + 4`, independently of
   `Lx, Ly, Lz`, using the global Gauss law `∏_v A_v = 1` and the local cube Bianchi identity
   `∏_{p ∈ ∂c} B_p = 1`.
2. **Exactness of the gap `Δ = 4`** (`spectral_gap_attained`): a single Pauli `Z_e` on a ground
   state produces an excited simultaneous eigenstate with energy `E₀ + 4`.
3. **3D spanning-tree gauge fixing** (`flat_eq_canonFlat_add_d0`): every flat `ℤ₂` gauge field
   `s` on `T³` is star-gauge equivalent to the canonical representative determined by its three
   cycle holonomies `(holX s, holY s, holZ s) ∈ (ℤ₂)³`.
4. **Exact 8-fold topological ground-state degeneracy** (`finrank_groundSpace3D`):
   `Module.finrank ℂ (groundSpace3D Lx Ly Lz) = 8`, spanned by the 8 explicit homological ground
   states `gsVec3D a b c`.
-/

namespace EverythingIsALie.TQFT.ToricCode3D

section GapAndDegeneracy
variable {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

private lemma eigenval_sq_one {T : Op Lx Ly Lz} {ψ : Hilb Lx Ly Lz} {c : ℂ}
    (hT2 : T * T = 1) (hψ : ψ ≠ 0) (heig : T ψ = c • ψ) : c = 1 ∨ c = -1 := by
  have h1 : (c * c) • ψ = ψ := by
    calc (c * c) • ψ = c • (T ψ) := by rw [mul_smul, ← heig]
      _ = T (c • ψ) := (map_smul T c ψ).symm
      _ = T (T ψ) := by rw [heig]
      _ = (T * T) ψ := rfl
      _ = ψ := by rw [hT2]; rfl
  obtain ⟨s, hs⟩ : ∃ s, ψ s ≠ 0 := by
    by_contra h; push Not at h; exact hψ (funext h)
  have hcc : c * c = 1 := mul_right_cancel₀ hs (by simpa using congrFun h1 s)
  exact mul_eq_zero.mp (by linear_combination hcc : (c - 1) * (c + 1) = 0) |>.imp
    (fun h => sub_eq_zero.mp h) (fun h => eq_neg_of_add_eq_zero_left h)

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma noncommProd_eigenvec {ι : Type*} (S : Finset ι) (T : ι → Op Lx Ly Lz)
    (hcomm : (S : Set ι).Pairwise (Function.onFun Commute T))
    (c : ι → ℂ) (ψ : Hilb Lx Ly Lz) (heig : ∀ i ∈ S, T i ψ = c i • ψ) :
    S.noncommProd T hcomm ψ = (∏ i ∈ S, c i) • ψ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Finset.noncommProd_empty]
  | insert a S ha ih =>
    have hcomm' : (S : Set ι).Pairwise (Function.onFun Commute T) :=
      fun i hi j hj hij => hcomm (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
    rw [Finset.noncommProd_insert_of_notMem S a T hcomm ha, Finset.prod_insert ha,
      Module.End.mul_apply, ih hcomm' (fun i hi => heig i (Finset.mem_insert_of_mem hi)),
      map_smul, heig a (Finset.mem_insert_self a S), smul_smul, mul_comm]

private lemma prod_pm_one_eq_one_imp_two_neg {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (hpm : ∀ i ∈ S, c i = 1 ∨ c i = -1) (hprod : ∏ i ∈ S, c i = 1)
    {i₀ : ι} (hi₀ : i₀ ∈ S) (hneg : c i₀ = -1) :
    ∃ i₁ ∈ S, i₁ ≠ i₀ ∧ c i₁ = -1 := by
  classical
  by_contra hall; push Not at hall
  have hrest : ∀ i ∈ S.erase i₀, c i = 1 := fun i hi => by
    have hmem := Finset.mem_of_mem_erase hi
    exact (hpm i hmem).resolve_right (hall i hmem (Finset.ne_of_mem_erase hi))
  have hp : ∏ i ∈ S, c i = -1 := by
    rw [← Finset.mul_prod_erase S c hi₀, hneg, Finset.prod_eq_one hrest, mul_one]
  rw [hp] at hprod; norm_num at hprod

private lemma sum_pm_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℂ)
    (hpm : ∀ i, c i = 1 ∨ c i = -1) :
    (∑ i : ι, c i) = (Fintype.card ι : ℂ) -
      2 * ((Finset.univ.filter fun i => c i = -1).card : ℂ) := by
  have hterm : ∀ i : ι, c i = 1 - 2 * (if c i = -1 then (1 : ℂ) else 0) := fun i => by
    rcases hpm i with h | h <;> rw [h] <;> norm_num
  have hsum : (∑ i : ι, c i) =
      ∑ i : ι, (1 - 2 * (if c i = -1 then (1 : ℂ) else 0)) :=
    Finset.sum_congr rfl fun i _ => hterm i
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, Finset.sum_boole]

/-- **Volume-Uniform Spectral Gap (`Δ ≥ 4`):** every nonzero simultaneous eigenstate of all
stars `A_v` and plaquettes `B_p` outside `groundSpace3D` has real energy `E ≥ E₀ + 4`,
independent of torus dimensions `Lx, Ly, Lz ≥ 2`. -/
theorem spectral_gap_uniform (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {ψ : Hilb Lx Ly Lz} (hψ : ψ ≠ 0) (hnot : ψ ∉ groundSpace3D Lx Ly Lz)
    {α : V Lx Ly Lz → ℂ} {β : P Lx Ly Lz → ℂ}
    (hA : ∀ v, starOp v ψ = α v • ψ) (hB : ∀ p, plaqOp p ψ = β p • ψ) :
    ∃ E : ℝ, H_3D Lx Ly Lz ψ = (E : ℂ) • ψ ∧ groundEnergy3D Lx Ly Lz + 4 ≤ E := by
  classical
  have hα : ∀ v, α v = 1 ∨ α v = -1 := fun v => eigenval_sq_one (starOp_sq v) hψ (hA v)
  have hβ : ∀ p, β p = 1 ∨ β p = -1 := fun p => eigenval_sq_one (plaqOp_sq p) hψ (hB p)
  let nA := (Finset.univ.filter fun v : V Lx Ly Lz => α v = -1).card
  let nB := (Finset.univ.filter fun p : P Lx Ly Lz => β p = -1).card
  refine ⟨groundEnergy3D Lx Ly Lz + 2 * ((nA : ℝ) + (nB : ℝ)), ?_, ?_⟩
  · unfold H_3D groundEnergy3D
    funext s
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, Pi.sub_apply,
      Pi.neg_apply, Finset.sum_apply, hA, hB, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul,
      sum_pm_one_eq α hα, sum_pm_one_eq β hβ, card_V_eq, card_P_eq]
    push_cast; ring
  · have hge2 : 2 ≤ nA + nB := by
      have hviol : (∃ v₀, α v₀ = -1) ∨ (∃ p₀, β p₀ = -1) := by
        by_contra h; push Not at h
        apply hnot; refine ⟨fun v => ?_, fun p => ?_⟩
        · rw [hA v, (hα v).resolve_right (h.1 v), one_smul]
        · rw [hB p, (hβ p).resolve_right (h.2 p), one_smul]
      obtain ⟨s, hs⟩ : ∃ s, ψ s ≠ 0 := by by_contra h; push Not at h; exact hψ (funext h)
      rcases hviol with ⟨v₀, hv₀⟩ | ⟨p₀, hp₀⟩
      · have hprod1 : (∏ v : V Lx Ly Lz, α v) = 1 := by
          have h1 := noncommProd_eigenvec Finset.univ starOp
            (flipOp_pairwise_comm Finset.univ starVec) α ψ fun v _ => hA v
          rw [prod_starOp] at h1
          exact mul_right_cancel₀ hs (by simpa using (congrFun h1 s).symm)
        obtain ⟨v₁, _, hne, hv₁⟩ := prod_pm_one_eq_one_imp_two_neg Finset.univ α
          (fun v _ => hα v) hprod1 (Finset.mem_univ v₀) hv₀
        have hsub : ({v₀, v₁} : Finset (V Lx Ly Lz)) ⊆
            Finset.univ.filter fun v => α v = -1 := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> simp [hv₀, hv₁]
        have hc : 2 ≤ nA := by
          have := Finset.card_le_card hsub; rw [Finset.card_pair hne.symm] at this; exact this
        omega
      · rcases p₀ with ⟨c, d⟩
        have hprod1 : (∏ p ∈ cubeFaces c, β p) = 1 := by
          have h1 := noncommProd_eigenvec (cubeFaces c) plaqOp
            (phaseOp_pairwise_comm (cubeFaces c) plaqVec) β ψ fun p _ => hB p
          rw [prod_plaqOp_cube hLx hLy hLz c] at h1
          exact mul_right_cancel₀ hs (by simpa using (congrFun h1 s).symm)
        obtain ⟨p₁, _, hne, hp₁⟩ := prod_pm_one_eq_one_imp_two_neg (cubeFaces c) β
          (fun p _ => hβ p) hprod1 (mem_cubeFaces_base c d) hp₀
        have hsub : ({(c, d), p₁} : Finset (P Lx Ly Lz)) ⊆
            Finset.univ.filter fun p => β p = -1 := by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> simp [hp₀, hp₁]
        have hc : 2 ≤ nB := by
          have := Finset.card_le_card hsub; rw [Finset.card_pair hne.symm] at this; exact this
        omega
    have hge2R : (2 : ℝ) ≤ (nA : ℝ) + (nB : ℝ) := by exact_mod_cast hge2
    linarith

/-- Holonomies around the 3 non-contractible cycles of `T³(Lx, Ly, Lz)`. -/
def holX (s : Config Lx Ly Lz) : ZMod 2 := ∑ x : ZMod Lx, s ((x, 0, 0), 0)
def holY (s : Config Lx Ly Lz) : ZMod 2 := ∑ y : ZMod Ly, s ((0, y, 0), 1)
def holZ (s : Config Lx Ly Lz) : ZMod 2 := ∑ z : ZMod Lz, s ((0, 0, z), 2)

/-- Canonical flat connection with holonomies `(a, b, c) ∈ (ℤ₂)³`. -/
def canonFlat (a b c : ZMod 2) : Config Lx Ly Lz
  | ((x, _, _), 0) => if x = -1 then a else 0
  | ((_, y, _), 1) => if y = -1 then b else 0
  | ((_, _, z), 2) => if z = -1 then c else 0

omit [NeZero Ly] [NeZero Lz] in
lemma holX_add (s t : Config Lx Ly Lz) : holX (s + t) = holX s + holX t := by
  simp [holX, Finset.sum_add_distrib]
omit [NeZero Lx] [NeZero Lz] in
lemma holY_add (s t : Config Lx Ly Lz) : holY (s + t) = holY s + holY t := by
  simp [holY, Finset.sum_add_distrib]
omit [NeZero Lx] [NeZero Ly] in
lemma holZ_add (s t : Config Lx Ly Lz) : holZ (s + t) = holZ s + holZ t := by
  simp [holZ, Finset.sum_add_distrib]
omit [NeZero Ly] [NeZero Lz] in
lemma holX_d0 (f : V Lx Ly Lz → ZMod 2) : holX (d0 f) = 0 := by
  unfold holX d0; simp only [step, Finset.sum_add_distrib]
  exact sum_zmod_cancel fun x => f (x, 0, 0)
omit [NeZero Lx] [NeZero Lz] in
lemma holY_d0 (f : V Lx Ly Lz → ZMod 2) : holY (d0 f) = 0 := by
  unfold holY d0; simp only [step, Finset.sum_add_distrib]
  exact sum_zmod_cancel fun y => f (0, y, 0)
omit [NeZero Lx] [NeZero Ly] in
lemma holZ_d0 (f : V Lx Ly Lz → ZMod 2) : holZ (d0 f) = 0 := by
  unfold holZ d0; simp only [step, Finset.sum_add_distrib]
  exact sum_zmod_cancel fun z => f (0, 0, z)

private lemma zmod2_quad_zero (u v : ZMod 2) : u + v + u + v = 0 := by
  calc u + v + u + v = 2 * (u + v) := by ring
    _ = 0 := by simp [zmod2_two]

private lemma zmod2_eq_of_quad {a b c : ZMod 2} (h : a + c + b + c = 0) : b = a := by
  apply zmod2_eq_of_add_eq_zero
  calc b + a = (a + c + b + c) - 2 * c := by ring
    _ = 0 := by rw [h]; simp [zmod2_two]

private lemma zmod2_sum_eq_of_curl {L : ℕ} [NeZero L]
    (a b c : ZMod L → ZMod 2) (h : ∀ t, a t + b t + a (t + 1) + c t = 0) :
    (∑ t : ZMod L, b t) = ∑ t : ZMod L, c t := by
  apply zmod2_eq_of_add_eq_zero
  have hsum : ∑ t : ZMod L, (a t + b t + a (t + 1) + c t) = 0 :=
    Finset.sum_eq_zero fun t _ => h t
  simp only [Finset.sum_add_distrib] at hsum
  have hc := sum_zmod_cancel a
  calc (∑ t, b t) + ∑ t, c t
      = ((∑ t, a t) + (∑ t, b t) + (∑ t, a (t + 1)) + ∑ t, c t) +
          ((∑ t, a t) + ∑ t, a (t + 1)) -
          2 * ((∑ t, a t) + ∑ t, a (t + 1)) := by ring
    _ = 0 := by rw [hsum, hc]; simp [zmod2_two]

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
lemma flux_canonFlat (a b c : ZMod 2) (p : P Lx Ly Lz) : flux (canonFlat a b c) p = 0 := by
  rcases p with ⟨⟨x, y, z⟩, d⟩; fin_cases d <;> simp only [flux, plaqDirs, step, canonFlat] <;>
    exact zmod2_quad_zero _ _
omit [NeZero Ly] [NeZero Lz] in
lemma holX_canonFlat (a b c : ZMod 2) :
    holX (canonFlat (Lx := Lx) (Ly := Ly) (Lz := Lz) a b c) = a := by simp [holX, canonFlat]
omit [NeZero Lx] [NeZero Lz] in
lemma holY_canonFlat (a b c : ZMod 2) :
    holY (canonFlat (Lx := Lx) (Ly := Ly) (Lz := Lz) a b c) = b := by simp [holY, canonFlat]
omit [NeZero Lx] [NeZero Ly] in
lemma holZ_canonFlat (a b c : ZMod 2) :
    holZ (canonFlat (Lx := Lx) (Ly := Ly) (Lz := Lz) a b c) = c := by simp [holZ, canonFlat]

private def prefixSum {L : ℕ} (g : ZMod L → ZMod 2) (t : ZMod L) : ZMod 2 :=
  ∑ i ∈ Finset.range t.val, g (i : ZMod L)

private lemma zmod_prefixSum_step {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (g : ZMod L → ZMod 2) (t : ZMod L) :
    g t + (prefixSum g t + prefixSum g (t + 1)) = if t = -1 then ∑ u : ZMod L, g u else 0 := by
  have h1val : (1 : ZMod L).val = 1 := by rw [ZMod.val_one'']; omega
  by_cases hlt : t.val + 1 < L
  · have hval : (t + 1).val = t.val + 1 := by rw [ZMod.val_add, h1val, Nat.mod_eq_of_lt hlt]
    have hne : t ≠ -1 := fun h => by
      have h0 : (t + 1).val = 0 := by simp [h]
      omega
    rw [if_neg hne]; unfold prefixSum
    rw [hval, Finset.sum_range_succ, ZMod.natCast_zmod_val]
    calc g t + (∑ i ∈ Finset.range t.val, g (i : ZMod L) +
          (∑ i ∈ Finset.range t.val, g (i : ZMod L) + g t))
        = 2 * (g t + ∑ i ∈ Finset.range t.val, g (i : ZMod L)) := by ring
      _ = 0 := by simp [zmod2_two]
  · have hlt' := ZMod.val_lt t
    have heq : t.val + 1 = L := by omega
    have ht1 : t + 1 = 0 := by
      have hcast : ((t.val + 1 : ℕ) : ZMod L) = 0 := by rw [heq, ZMod.natCast_self]
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using hcast
    have htneg : t = -1 := eq_neg_of_add_eq_zero_left ht1
    rw [if_pos htneg, ht1]; unfold prefixSum
    have h0 : (0 : ZMod L).val = 0 := ZMod.val_zero
    rw [h0, Finset.range_zero, Finset.sum_empty, add_zero, add_comm]
    conv_lhs => rhs; rw [← ZMod.natCast_zmod_val t]
    rw [← Finset.sum_range_succ, heq]
    cases L with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n =>
      have hfin : (∑ u : ZMod (n + 1), g (u.val : ZMod (n + 1))) = ∑ u : ZMod (n + 1), g u :=
        Finset.sum_congr rfl fun u _ => by rw [ZMod.natCast_zmod_val]
      rw [← hfin]; exact (Fin.sum_univ_eq_sum_range (fun i => g (i : ZMod (n + 1))) (n + 1)).symm

/-- Explicit 3D spanning-tree gauge potential integrating `s` along `x`, then `y`, then `z`. -/
def gaugePot (s : Config Lx Ly Lz) : V Lx Ly Lz → ZMod 2
  | (x, y, z) =>
    prefixSum (fun x' => s ((x', 0, 0), 0)) x +
    prefixSum (fun y' => s ((x, y', 0), 1)) y +
    prefixSum (fun z' => s ((x, y, z'), 2)) z

/-- **3D Spanning-Tree Gauge Fixing:** every flat `ℤ₂` connection on `T³` is star-gauge
equivalent to the canonical representative determined by its 3 holonomies `(holX, holY, holZ)`. -/
theorem flat_eq_canonFlat_add_d0 (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {s : Config Lx Ly Lz} (hs : ∀ p, flux s p = 0) :
    s = canonFlat (holX s) (holY s) (holZ s) + d0 (gaugePot s) := by
  let s' : Config Lx Ly Lz := s + d0 (gaugePot s)
  have hs' : ∀ p, flux s' p = 0 := fun p => by simp [s', flux_add, hs p, flux_d0]
  have hz_hol : ∀ x y, (∑ z' : ZMod Lz, s ((x, y, z'), 2)) = holZ s := fun x y => by
    rw [zmod_const_of_step (fun y' => ∑ z', s ((x, y', z'), 2))
      (fun y' => zmod2_sum_eq_of_curl (fun z' => s ((x, y', z'), 1))
        (fun z' => s ((x, y' + 1, z'), 2)) (fun z' => s ((x, y', z'), 2))
        (fun z' => hs ((x, y', z'), 0))) y,
      zmod_const_of_step (fun x' => ∑ z', s ((x', 0, z'), 2))
      (fun x' => zmod2_sum_eq_of_curl (fun z' => s ((x', 0, z'), 0))
        (fun z' => s ((x' + 1, 0, z'), 2)) (fun z' => s ((x', 0, z'), 2))
        (fun z' => hs ((x', 0, z'), 1))) x]; rfl
  have hy_hol : ∀ x, (∑ y' : ZMod Ly, s ((x, y', 0), 1)) = holY s := fun x =>
    zmod_const_of_step (fun x' => ∑ y', s ((x', y', 0), 1))
      (fun x' => zmod2_sum_eq_of_curl (fun y' => s ((x', y', 0), 0))
        (fun y' => s ((x' + 1, y', 0), 1)) (fun y' => s ((x', y', 0), 1))
        (fun y' => hs ((x', y', 0), 2))) x
  have hs'2 : ∀ x y z, s' ((x, y, z), 2) = if z = -1 then holZ s else 0 := fun x y z => by
    have hred : s' ((x, y, z), 2) =
        s ((x, y, z), 2) + (prefixSum (fun z' => s ((x, y, z'), 2)) z +
          prefixSum (fun z' => s ((x, y, z'), 2)) (z + 1)) := by
      simp only [s', Pi.add_apply, d0, step, gaugePot]
      set ax := prefixSum (fun x' => s ((x', 0, 0), 0)) x
      set ay := prefixSum (fun y' => s ((x, y', 0), 1)) y
      set az := prefixSum (fun z' => s ((x, y, z'), 2)) z
      set az1 := prefixSum (fun z' => s ((x, y, z'), 2)) (z + 1)
      calc s ((x, y, z), 2) + ((ax + ay + az) + (ax + ay + az1))
          = s ((x, y, z), 2) + (az + az1) + 2 * (ax + ay) := by ring
        _ = _ := by simp [zmod2_two]
    rw [hred, zmod_prefixSum_step hLz (fun z' => s ((x, y, z'), 2)) z, hz_hol]
  have hs'1 : ∀ x y z, s' ((x, y, z), 1) = if y = -1 then holY s else 0 := fun x y z => by
    rw [zmod_const_of_step (fun z' => s' ((x, y, z'), 1)) (fun z' => by
      have hf := hs' ((x, y, z'), 0); simp only [flux, plaqDirs, step, hs'2] at hf
      exact zmod2_eq_of_quad hf) z]
    have hred : s' ((x, y, 0), 1) =
        s ((x, y, 0), 1) + (prefixSum (fun y' => s ((x, y', 0), 1)) y +
          prefixSum (fun y' => s ((x, y', 0), 1)) (y + 1)) := by
      have hp0 : ∀ g : ZMod Lz → ZMod 2, prefixSum g 0 = 0 := fun g => by
        simp [prefixSum, ZMod.val_zero]
      simp only [s', Pi.add_apply, d0, step, gaugePot, hp0, add_zero]
      set ax := prefixSum (fun x' => s ((x', 0, 0), 0)) x
      set ay := prefixSum (fun y' => s ((x, y', 0), 1)) y
      set ay1 := prefixSum (fun y' => s ((x, y', 0), 1)) (y + 1)
      calc s ((x, y, 0), 1) + ((ax + ay) + (ax + ay1))
          = s ((x, y, 0), 1) + (ay + ay1) + 2 * ax := by ring
        _ = _ := by simp [zmod2_two]
    rw [hred, zmod_prefixSum_step hLy (fun y' => s ((x, y', 0), 1)) y, hy_hol]
  have hs'0 : ∀ x y z, s' ((x, y, z), 0) = if x = -1 then holX s else 0 := fun x y z => by
    rw [zmod_const_of_step (fun z' => s' ((x, y, z'), 0)) (fun z' => by
      have hf := hs' ((x, y, z'), 1); simp only [flux, plaqDirs, step, hs'2] at hf
      exact zmod2_eq_of_quad hf) z,
      zmod_const_of_step (fun y' => s' ((x, y', 0), 0)) (fun y' => by
      have hf := hs' ((x, y', 0), 2); simp only [flux, plaqDirs, step, hs'1] at hf
      exact zmod2_eq_of_quad hf) y]
    have hp0Y : ∀ g : ZMod Ly → ZMod 2, prefixSum g 0 = 0 := fun g => by
      simp [prefixSum, ZMod.val_zero]
    have hp0Z : ∀ g : ZMod Lz → ZMod 2, prefixSum g 0 = 0 := fun g => by
      simp [prefixSum, ZMod.val_zero]
    have hred : s' ((x, 0, 0), 0) =
        s ((x, 0, 0), 0) + (prefixSum (fun x' => s ((x', 0, 0), 0)) x +
          prefixSum (fun x' => s ((x', 0, 0), 0)) (x + 1)) := by
      simp [s', d0, step, gaugePot, hp0Y, hp0Z]
    rw [hred, zmod_prefixSum_step hLx (fun x' => s ((x', 0, 0), 0)) x]; rfl
  have hs'eq : s' = canonFlat (holX s) (holY s) (holZ s) := by
    funext ⟨⟨x, y, z⟩, d⟩; fin_cases d
    · exact hs'0 x y z
    · exact hs'1 x y z
    · exact hs'2 x y z
  calc s = s + d0 (gaugePot s) + d0 (gaugePot s) := (config_add_cancel_right _ _).symm
    _ = canonFlat (holX s) (holY s) (holZ s) + d0 (gaugePot s) := by rw [← hs'eq]

/-- The 8 explicit homological ground states `|a, b, c⟩`, uniform superpositions over flat
connections with holonomies `(a, b, c) ∈ (ℤ₂)³`. -/
def gsVec3D (a b c : ZMod 2) : Hilb Lx Ly Lz :=
  fun s => if (∀ p, flux s p = 0) ∧ holX s = a ∧ holY s = b ∧ holZ s = c then 1 else 0

lemma gsVec3D_mem_groundSpace (a b c : ZMod 2) :
    gsVec3D (Lx := Lx) (Ly := Ly) (Lz := Lz) a b c ∈ groundSpace3D Lx Ly Lz := by
  refine ⟨fun v => funext fun s => ?_, fun p => funext fun s => ?_⟩
  · simp only [starOp, flipOp, LinearMap.coe_mk, AddHom.coe_mk, gsVec3D, starVec]
    have hiff : ((∀ p, flux (s + d0 (Pi.single v 1)) p = 0) ∧
          holX (s + d0 (Pi.single v 1)) = a ∧ holY (s + d0 (Pi.single v 1)) = b ∧
          holZ (s + d0 (Pi.single v 1)) = c) ↔
        ((∀ p, flux s p = 0) ∧ holX s = a ∧ holY s = b ∧ holZ s = c) := by
      simp [flux_add, flux_d0, holX_add, holX_d0, holY_add, holY_d0, holZ_add, holZ_d0]
    simp only [hiff]
  · simp only [plaqOp_apply, gsVec3D]
    split_ifs with h
    · rw [h.1 p, signZ2_zero, one_mul]
    · ring

private lemma gauge_invariance_of_star {ψ : Hilb Lx Ly Lz}
    (hA : ∀ v, starOp v ψ = ψ) (f : V Lx Ly Lz → ZMod 2) (s : Config Lx Ly Lz) :
    ψ (s + d0 f) = ψ s := by
  classical
  have hfd : d0 f = ∑ v ∈ Finset.univ.filter (fun v => f v = 1), starVec v := by
    funext ⟨u, d⟩
    have hf : f = ∑ v ∈ Finset.univ.filter (fun v => f v = 1), Pi.single v (1 : ZMod 2) := by
      funext w; rw [Finset.sum_apply]
      rcases zmod2_eq_zero_or_one (f w) with h0 | h1
      · rw [h0, Finset.sum_eq_zero]; intro v hv
        have hne : w ≠ v := fun h => by rw [h] at h0; simp [h0] at hv
        exact Pi.single_eq_of_ne hne _
      · rw [h1, Finset.sum_eq_single w
          (fun v _ hne => Pi.single_eq_of_ne (Ne.symm hne) _) (by simp [h1])]; simp
    conv_lhs => rw [hf]
    simp [d0, starVec, Finset.sum_add_distrib]
  rw [hfd]
  induction (Finset.univ.filter fun v => f v = 1) using Finset.induction_on generalizing s with
  | empty => simp
  | insert v S hv ih =>
    rw [Finset.sum_insert hv, ← add_assoc, ih (s + starVec v)]
    exact congrFun (hA v) s

/-- **Exact 8-Fold Topological Ground-State Degeneracy:**
`Module.finrank ℂ (groundSpace3D Lx Ly Lz) = 8` for every 3-torus `Lx, Ly, Lz ≥ 2`. -/
theorem finrank_groundSpace3D (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Module.finrank ℂ (groundSpace3D Lx Ly Lz) = 8 := by
  let bVec : ZMod 2 × ZMod 2 × ZMod 2 → groundSpace3D Lx Ly Lz :=
    fun t => ⟨gsVec3D t.1 t.2.1 t.2.2, gsVec3D_mem_groundSpace t.1 t.2.1 t.2.2⟩
  have heval : ∀ t t' : ZMod 2 × ZMod 2 × ZMod 2,
      (bVec t : Hilb Lx Ly Lz) (canonFlat t'.1 t'.2.1 t'.2.2) = if t' = t then 1 else 0 := by
    intro ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [bVec, gsVec3D, flux_canonFlat, forall_const, holX_canonFlat, holY_canonFlat,
      holZ_canonFlat, true_and, Prod.mk.injEq]
  have hli : LinearIndependent ℂ bVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    have hpt := congrFun (congrArg Subtype.val hg) (canonFlat t.1 t.2.1 t.2.2)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, heval] at hpt
    simpa using hpt
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range bVec) := by
    intro ⟨ψ, hψ⟩ _
    have hexp : (⟨ψ, hψ⟩ : groundSpace3D Lx Ly Lz) =
        ∑ t : ZMod 2 × ZMod 2 × ZMod 2, ψ (canonFlat t.1 t.2.1 t.2.2) • bVec t := by
      apply Subtype.ext; funext s
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, bVec, gsVec3D]
      by_cases hflat : ∀ p, flux s p = 0
      · have hgs : ψ s = ψ (canonFlat (holX s) (holY s) (holZ s)) := by
          conv_lhs => rw [flat_eq_canonFlat_add_d0 hLx hLy hLz hflat]
          exact gauge_invariance_of_star hψ.1 (gaugePot s) _
        rw [hgs, Finset.sum_eq_single (holX s, holY s, holZ s)]
        · simp [hflat]
        · intro ⟨a, b, c⟩ _ hne; simp only [hflat, forall_const, true_and]
          rw [if_neg (fun h => hne (Prod.ext h.1.symm (Prod.ext h.2.1.symm h.2.2.symm))), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hflat; rcases hflat with ⟨p, hp⟩
        have hp1 : flux s p = 1 := (zmod2_eq_zero_or_one _).resolve_left hp
        have hzero : ψ s = 0 := complex_eq_zero_of_eq_neg (by
          have hB := congrFun (hψ.2 p) s
          rw [plaqOp_apply, hp1, signZ2_one, neg_one_mul] at hB; exact hB.symm)
        rw [hzero, Eq.comm, Finset.sum_eq_zero]
        intro t _; rw [if_neg (fun h => hp (h.1 p)), mul_zero]
    rw [hexp]; exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  let bas : Module.Basis (ZMod 2 × ZMod 2 × ZMod 2) ℂ (groundSpace3D Lx Ly Lz) :=
    Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis bas]
  simp [ZMod.card]

/-- Exactness witness for the spectral gap (`Δ = 4`): applying a single `Z_e` to the ground state
`gsVec3D 0 0 0` produces a nonzero simultaneous eigenstate with energy `E₀ + 4`. -/
theorem spectral_gap_attained (hLx : 2 ≤ Lx) :
    ∃ ψ : Hilb Lx Ly Lz, ψ ≠ 0 ∧ ψ ∉ groundSpace3D Lx Ly Lz ∧
      H_3D Lx Ly Lz ψ = ((groundEnergy3D Lx Ly Lz + 4 : ℝ) : ℂ) • ψ := by
  let e₀ : E Lx Ly Lz := ((0, 0, 0), 0)
  let ψ₀ : Hilb Lx Ly Lz := gsVec3D 0 0 0
  have hmem := gsVec3D_mem_groundSpace (Lx := Lx) (Ly := Ly) (Lz := Lz) 0 0 0
  let ψ : Hilb Lx Ly Lz := pauliZ e₀ ψ₀
  have hcf0 : canonFlat (Lx := Lx) (Ly := Ly) (Lz := Lz) 0 0 0 e₀ = 0 := by
    simp [canonFlat, e₀]
  have hψne : ψ ≠ 0 := fun h => by
    have hpt := congrFun h (canonFlat 0 0 0)
    simp [ψ, ψ₀, pauliZ_apply, hcf0, gsVec3D, flux_canonFlat, holX_canonFlat, holY_canonFlat,
      holZ_canonFlat, signZ2_zero] at hpt
  have hA : ∀ v, starOp v ψ = signZ2 (starVec v e₀) • ψ := fun v => by
    change (starOp v * pauliZ e₀) ψ₀ = _
    rw [starOp, pauliZ, flipOp_mul_phaseOp, dot_basisFlip_right]
    change signZ2 (starVec v e₀) • pauliZ e₀ (starOp v ψ₀) = _
    rw [hmem.1 v]
  have hB : ∀ p, plaqOp p ψ = ψ := fun p => by
    change (plaqOp p * pauliZ e₀) ψ₀ = _
    rw [plaqOp, pauliZ, phaseOp_comm]; change pauliZ e₀ (plaqOp p ψ₀) = _; rw [hmem.2 p]
  have h01 : ((0 : ZMod Lx), (0 : ZMod Ly), (0 : ZMod Lz)) ≠ (1, 0, 0) := fun h =>
    zmod_one_ne_zero hLx (congrArg Prod.fst h).symm
  have hstar_val : ∀ v : V Lx Ly Lz,
      starVec v e₀ = if v = (0, 0, 0) ∨ v = (1, 0, 0) then 1 else 0 := fun v => by
    unfold starVec d0 e₀; simp only [step, zero_add]
    by_cases hv0 : v = (0, 0, 0)
    · subst hv0; simp [Pi.single_eq_of_ne h01.symm]
    · by_cases hv1 : v = (1, 0, 0)
      · subst hv1; simp [Pi.single_eq_of_ne h01]
      · simp [hv0, hv1]
  have hnot : ψ ∉ groundSpace3D Lx Ly Lz := fun h => by
    have h0 := h.1 (0, 0, 0)
    rw [hA (0, 0, 0), hstar_val (0, 0, 0), if_pos (Or.inl rfl), signZ2_one, neg_one_smul] at h0
    exact hψne (funext fun s => complex_eq_zero_of_eq_neg (congrFun h0.symm s))
  refine ⟨ψ, hψne, hnot, ?_⟩
  have hsumA : (∑ v : V Lx Ly Lz, signZ2 (starVec v e₀)) = (Fintype.card (V Lx Ly Lz) : ℂ) - 4 := by
    have hterm : ∀ v : V Lx Ly Lz,
        signZ2 (starVec v e₀) = 1 - 2 * (if v = (0, 0, 0) ∨ v = (1, 0, 0) then (1 : ℂ) else 0) :=
      fun v => by rw [hstar_val v]; split_ifs <;> norm_num [signZ2_zero, signZ2_one]
    have hsum : (∑ v : V Lx Ly Lz, signZ2 (starVec v e₀)) =
        ∑ v : V Lx Ly Lz, (1 - 2 * (if v = (0, 0, 0) ∨ v = (1, 0, 0) then (1 : ℂ) else 0)) :=
      Finset.sum_congr rfl fun v _ => hterm v
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum]
    have hfilt : (∑ v : V Lx Ly Lz, if v = (0, 0, 0) ∨ v = (1, 0, 0) then (1 : ℂ) else 0) = 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({(0, 0, 0), (1, 0, 0)} : Finset (V Lx Ly Lz)))
        (fun v _ hv => by simp at hv; simp [hv.1, hv.2]), Finset.sum_pair h01]
      simp; ring
    rw [hfilt]; ring
  unfold H_3D groundEnergy3D
  funext s
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, Pi.sub_apply,
    Pi.neg_apply, Finset.sum_apply, hA, hB, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul,
    hsumA, Finset.sum_const, Finset.card_univ, card_V_eq, card_P_eq]
  simp only [nsmul_eq_mul]; push_cast; ring

end GapAndDegeneracy

end EverythingIsALie.TQFT.ToricCode3D
