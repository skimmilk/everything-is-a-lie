/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Gauge.StandardModel.BoundedWeightEnumerator
import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator
import EverythingIsALie.Lie.Representations.WeylDimensionFormula

/-!
# Bounded Dominant-Weight Enumeration for Classical and Exceptional Simple Lie Algebras

Extends automatic dimension-bounded dominant-weight enumeration from `SU(N)` (`A_r`) to `B_r`,
`C_r`, `D_r`, and `G₂, F₄, E₆, E₇, E₈`: universal Dynkin-label cutoff `a_k + 1 ≤ weylDim a`,
general sound/complete/duplicate-free branch-and-bound enumerator `enumerateWeightsUpToDim`,
exact Euclidean-to-coroot bridges, and kernel-checked discovery / anomaly / Witten classifications.
-/
namespace EverythingIsALie.Gauge.ClassicalBoundedEnumerator
open scoped BigOperators
open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Gauge.BoundedWeightEnumerator EverythingIsALie.Lie.WeylDimension

/-! ### 1. Coroot-Space Weyl Dimension, Monotonicity, and Universal Cutoff Bound -/
def natDot (u v : List ℕ) : ℕ := (u.zipWith (· * ·) v).sum
def unitVec (r k : ℕ) : List ℕ := (List.range r).map fun j => if j = k then 1 else 0
def corootDimNum (C : List (List ℕ)) (ds : List ℕ) : ℕ := (C.map fun c => natDot c ds + c.sum).prod
def corootDimDen (C : List (List ℕ)) : ℕ := (C.map List.sum).prod
def corootWeylDim (C : List (List ℕ)) (ds : List ℕ) : ℚ := (corootDimNum C ds : ℚ) / (corootDimDen C : ℚ)
def IsValidCorootMatrix (r : ℕ) (C : List (List ℕ)) : Prop := (∀ c ∈ C, 0 < c.sum) ∧ (∀ k : Fin r, unitVec r k.1 ∈ C)

private lemma natDot_mono : ∀ (c ds₁ ds₂ : List ℕ), (∀ i, ds₁.getD i 0 ≤ ds₂.getD i 0) → natDot c ds₁ ≤ natDot c ds₂
  | [], _, _, _ => le_rfl | _, [], [], _ => le_rfl
  | _ :: _, [], _ :: _, _ => by simp only [natDot, List.zipWith_nil_right, List.sum_nil]; exact Nat.zero_le _
  | a :: cs, x :: xs, [], h => by have ih := natDot_mono cs xs [] (fun i => by simpa using h (i + 1)); simp only [natDot, List.zipWith_cons_cons, List.sum_cons, List.zipWith_nil_right, List.sum_nil, Nat.eq_zero_of_le_zero (by simpa using h 0 : x ≤ 0), mul_zero, zero_add] at ih ⊢; exact ih
  | a :: cs, _ :: xs, _ :: ys, h => by have ih := natDot_mono cs xs ys (fun i => by simpa using h (i + 1)); simp only [natDot, List.zipWith_cons_cons, List.sum_cons] at ih ⊢; exact Nat.add_le_add (Nat.mul_le_mul_left a (by simpa using h 0)) ih
private lemma list_prod_div_nat {α : Type*} (f g : α → ℕ) : ∀ l : List α, (l.map fun x => (f x : ℚ) / (g x : ℚ)).prod = ((l.map f).prod : ℚ) / ((l.map g).prod : ℚ)
  | [] => by simp | _ :: t => by simp [list_prod_div_nat f g t, div_mul_div_comm]
private lemma list_one_le_prod_rat : ∀ l : List ℚ, (∀ q ∈ l, (1 : ℚ) ≤ q) → (1 : ℚ) ≤ l.prod
  | [], _ => le_rfl | q :: qs, h => by have hq := h q (by simp); have hqs := list_one_le_prod_rat qs fun x hx => h x (by simp [hx]); simpa using mul_le_mul hq hqs (by linarith) (by linarith)
private lemma natDot_ofFn {r : ℕ} (u v : Fin r → ℕ) : natDot (List.ofFn u) (List.ofFn v) = ∑ i : Fin r, u i * v i := by unfold natDot; rw [show List.zipWith (· * ·) (List.ofFn u) (List.ofFn v) = List.ofFn (fun i => u i * v i) from List.ext_getElem (by simp) fun _ _ _ => by simp, List.sum_ofFn]
lemma corootDimDen_pos {C : List (List ℕ)} (hpos : ∀ c ∈ C, 0 < c.sum) : 0 < corootDimDen C := by induction C with | nil => simp [corootDimDen] | cons c cs ih => simp only [corootDimDen, List.map_cons, List.prod_cons]; exact Nat.mul_pos (hpos c (by simp)) (ih fun x hx => hpos x (by simp [hx]))
/-- Componentwise monotonicity and pure-`ℕ` cutoff criterion for `corootWeylDim`. -/
theorem corootDimNum_mono (C : List (List ℕ)) {ds₁ ds₂ : List ℕ} (hle : ∀ i, ds₁.getD i 0 ≤ ds₂.getD i 0) : corootDimNum C ds₁ ≤ corootDimNum C ds₂ := by induction C with | nil => exact le_rfl | cons c cs ih => simp only [corootDimNum, List.map_cons, List.prod_cons] at ih ⊢; exact Nat.mul_le_mul (Nat.add_le_add_right (natDot_mono c ds₁ ds₂ hle) _) ih
theorem corootWeylDim_mono (C : List (List ℕ)) {ds₁ ds₂ : List ℕ} (hle : ∀ i, ds₁.getD i 0 ≤ ds₂.getD i 0) : corootWeylDim C ds₁ ≤ corootWeylDim C ds₂ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (corootDimNum_mono C hle)) (Nat.cast_nonneg _)
theorem corootWeylDim_le_iff_num_le {C : List (List ℕ)} (hpos : ∀ c ∈ C, 0 < c.sum) (ds : List ℕ) (D : ℕ) : corootWeylDim C ds ≤ (D : ℚ) ↔ corootDimNum C ds ≤ D * corootDimDen C := by rw [corootWeylDim, div_le_iff₀ (Nat.cast_pos.mpr (corootDimDen_pos hpos))]; exact_mod_cast Iff.rfl

/-- Universal linear Dynkin-label cutoff `a_k + 1 ≤ corootWeylDim C a` for any valid coroot matrix. -/
theorem coroot_dynkin_add_one_le_weylDim {r : ℕ} {C : List (List ℕ)} (hC : IsValidCorootMatrix r C)
    {ds : List ℕ} (hlen : ds.length = r) (k : Fin r) : (ds.getD k.1 0 : ℚ) + 1 ≤ corootWeylDim C ds := by
  have hfac : ∀ c ∈ C, (1 : ℚ) ≤ ((natDot c ds + c.sum : ℕ) : ℚ) / (c.sum : ℚ) := fun c hc => by
    rw [one_le_div (Nat.cast_pos.mpr (hC.1 c hc))]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) (natDot c ds)]
  have hu : unitVec r k.1 = List.ofFn (fun j : Fin r => if j.1 = k.1 then 1 else 0) := List.ext_getElem (by simp [unitVec]) fun _ _ _ => by simp [unitVec]
  have hsum : (unitVec r k.1).sum = 1 := by
    rw [hu, List.sum_ofFn]; simp_rw [show ∀ j : Fin r, (if j.1 = k.1 then (1 : ℕ) else 0) = if j = k then 1 else 0 from fun _ => by simp [Fin.ext_iff]]; simp
  have hdot : natDot (unitVec r k.1) ds = ds.getD k.1 0 := by
    rw [hu, show ds = List.ofFn (fun j : Fin r => ds.getD j.1 0) from List.ext_getElem (by simp [hlen]) fun i hi _ => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < ds.length)], natDot_ofFn]
    simp_rw [show ∀ j : Fin r, (if j.1 = k.1 then 1 else 0) * ds.getD j.1 0 = if j = k then ds.getD j.1 0 else 0 from fun j => by by_cases he : j.1 = k.1 <;> simp [Fin.ext_iff, he]]
    simp [List.getD_eq_getElem?_getD, k.isLt]
  rw [corootWeylDim, corootDimNum, corootDimDen, ← list_prod_div_nat]; rcases List.mem_iff_append.mp (hC.2 k) with ⟨l₁, l₂, rfl⟩
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  have h1 := list_one_le_prod_rat (l₁.map fun c => ((natDot c ds + c.sum : ℕ) : ℚ) / (c.sum : ℚ)) fun _ hq => by rcases List.mem_map.mp hq with ⟨c, hc, rfl⟩; exact hfac c (by simp [hc])
  have h2 := list_one_le_prod_rat (l₂.map fun c => ((natDot c ds + c.sum : ℕ) : ℚ) / (c.sum : ℚ)) fun _ hq => by rcases List.mem_map.mp hq with ⟨c, hc, rfl⟩; exact hfac c (by simp [hc])
  rw [show ((natDot (unitVec r k.1) ds + (unitVec r k.1).sum : ℕ) : ℚ) / ((unitVec r k.1).sum : ℚ) = (ds.getD k.1 0 : ℚ) + 1 by rw [hdot, hsum]; push_cast; ring]
  have hnn : (0 : ℚ) ≤ (ds.getD k.1 0 : ℚ) + 1 := by positivity
  simpa using mul_le_mul h1 (by simpa using mul_le_mul_of_nonneg_left h2 hnn) hnn (by linarith)
theorem coroot_dynkin_ofFn_add_one_le_weylDim {r : ℕ} {C : List (List ℕ)} (hC : IsValidCorootMatrix r C) (a : Fin r → ℕ) (k : Fin r) :
    (a k : ℚ) + 1 ≤ corootWeylDim C (List.ofFn a) := by simpa [List.getD_eq_getElem?_getD] using coroot_dynkin_add_one_le_weylDim hC (List.length_ofFn (f := a)) k
theorem coroot_dynkin_lt_of_dim_le {r D : ℕ} {C : List (List ℕ)} (hC : IsValidCorootMatrix r C) {ds : List ℕ} (hlen : ds.length = r) (hdim : corootWeylDim C ds ≤ (D : ℚ)) :
    (∀ x ∈ ds, x < D) ∧ (1 ≤ D → ∀ x ∈ ds, x ≤ D - 1) := by
  have hlt : ∀ x ∈ ds, x < D := fun x hx => by
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hle := le_trans (coroot_dynkin_add_one_le_weylDim hC hlen ⟨i, hlen ▸ hi⟩) hdim
    rw [show ds.getD i 0 = ds[i] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]] at hle
    exact Nat.cast_le.mp (by push_cast; exact hle : ((ds[i] + 1 : ℕ) : ℚ) ≤ (D : ℚ))
  exact ⟨hlt, fun _ x hx => by have := hlt x hx; omega⟩

/-! ### 2. General Sound, Complete, Duplicate-Free Branch-and-Bound Enumerator -/
def enumCoord (p : ℕ → Bool) (start : ℕ) : ℕ → List ℕ
  | 0 => [] | fuel + 1 => if p start then start :: enumCoord p (start + 1) fuel else []
def enumWeightsAux (r : ℕ) (leBound : List ℕ → Bool) (D : ℕ) : ℕ → List (List ℕ)
  | 0 => if leBound (List.replicate r 0) then [[]] else []
  | k + 1 => (enumWeightsAux r leBound D k).flatMap fun tail => (enumCoord (fun a => leBound (List.replicate (r - (k + 1)) 0 ++ a :: tail)) 0 D).map (· :: tail)
def enumerateWeightsUpToDim (r : ℕ) (leBound : List ℕ → Bool) (D : ℕ) : List (List ℕ) := enumWeightsAux r leBound D r
def enumerateCorootWeightsUpToDim (r : ℕ) (C : List (List ℕ)) (D : ℕ) : List (List ℕ) :=
  let bound := D * corootDimDen C; enumerateWeightsUpToDim r (fun ds => decide (corootDimNum C ds ≤ bound)) D
private lemma mem_enumCoord_iff (p : ℕ → Bool) (hanti : ∀ x y, x ≤ y → p y = true → p x = true) :
    ∀ fuel start x, x ∈ enumCoord p start fuel ↔ start ≤ x ∧ x < start + fuel ∧ p x = true
  | 0, _, _ => by simp [enumCoord]; omega
  | fuel + 1, start, x => by
      simp only [enumCoord]; split_ifs with h0
      · simp only [List.mem_cons, mem_enumCoord_iff p hanti fuel (start + 1) x]
        exact ⟨fun h => h.elim (fun he => by subst he; exact ⟨le_rfl, by omega, h0⟩) (fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩),
          fun ⟨h1, h2, h3⟩ => (eq_or_lt_of_le h1).elim (fun he => by subst he; exact Or.inl rfl) (fun hlt => Or.inr ⟨hlt, by omega, h3⟩)⟩
      · simp only [List.not_mem_nil, false_iff, not_and]; intro h1 _ h3; exact absurd (hanti start x h1 h3) (by simp [h0])
private lemma enumCoord_nodup (p : ℕ → Bool) : ∀ fuel start, (enumCoord p start fuel).Nodup
  | 0, _ => by simp [enumCoord]
  | fuel + 1, start => by
      have hge : ∀ (f s x : ℕ), x ∈ enumCoord p s f → s ≤ x := fun f => by
        induction f with | zero => intro _ _ hx; simp [enumCoord] at hx | succ _ ih =>
          intro s x hx; simp only [enumCoord] at hx; split_ifs at hx
          · exact (List.mem_cons.mp hx).elim (· ▸ le_rfl) fun h => le_trans (Nat.le_succ _) (ih (s + 1) x h)
          · simp at hx
      simp only [enumCoord]; split_ifs
      · exact List.nodup_cons.mpr ⟨fun h => by have := hge fuel (start + 1) start h; omega, enumCoord_nodup p fuel (start + 1)⟩
      · exact List.nodup_nil
private lemma mem_enumWeightsAux_iff (r : ℕ) (leBound : List ℕ → Bool) (D : ℕ)
    (hanti : ∀ ds₁ ds₂ : List ℕ, ds₁.length = r → ds₂.length = r → (∀ i, ds₁.getD i 0 ≤ ds₂.getD i 0) → leBound ds₂ = true → leBound ds₁ = true) :
    ∀ k ≤ r, ∀ ds : List ℕ, ds ∈ enumWeightsAux r leBound D k ↔ ds.length = k ∧ (∀ x ∈ ds, x < D) ∧ leBound (List.replicate (r - k) 0 ++ ds) = true
  | 0, _, ds => by
      simp only [enumWeightsAux, List.length_eq_zero_iff, Nat.sub_zero]; split_ifs with h
      · exact ⟨fun hm => by rcases List.mem_singleton.mp hm with rfl; exact ⟨rfl, by simp, by simpa using h⟩, fun ⟨hl, _, _⟩ => by simp [hl]⟩
      · exact ⟨fun hm => (List.not_mem_nil hm).elim, fun ⟨hl, _, hle⟩ => by subst hl; exact absurd (by simpa using hle) h⟩
  | k + 1, hk, ds => by
      have ih := mem_enumWeightsAux_iff r leBound D hanti k (by omega)
      have hc : ∀ tail : List ℕ, tail.length = k → ∀ x y, x ≤ y →
          leBound (List.replicate (r - (k + 1)) 0 ++ y :: tail) = true → leBound (List.replicate (r - (k + 1)) 0 ++ x :: tail) = true :=
        fun tail htlen x y hxy => hanti _ _ (by simp [htlen]; omega) (by simp [htlen]; omega) fun i => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split_ifs
          · exact le_rfl
          · cases hm : i - (r - (k + 1)) with | zero => simpa [hm] using hxy | succ m => simp [hm]
      simp only [enumWeightsAux, List.mem_flatMap, List.mem_map]
      refine ⟨fun ⟨tail, htail, a, ha, hcons⟩ => by
          subst hcons; obtain ⟨htlen, htlt, _⟩ := (ih tail).mp htail; obtain ⟨_, haD, hle⟩ := (mem_enumCoord_iff _ (hc tail htlen) D 0 a).mp ha
          exact ⟨by simp [htlen], fun x hx => (List.mem_cons.mp hx).elim (· ▸ (by omega)) (htlt x), hle⟩,
        fun ⟨hlen, hlt, hle⟩ => by
          cases ds with | nil => simp at hlen | cons a tail =>
            have htlen : tail.length = k := by simpa using hlen
            have hzero : leBound (List.replicate (r - k) 0 ++ tail) = true := by
              rw [show List.replicate (r - k) 0 ++ tail = List.replicate (r - (k + 1)) 0 ++ (0 :: tail) by
                rw [show r - k = (r - (k + 1)) + 1 by omega, List.replicate_succ', List.append_assoc]; rfl]; exact hc tail htlen 0 a (Nat.zero_le a) hle
            exact ⟨tail, (ih tail).mpr ⟨htlen, fun x hx => hlt x (by simp [hx]), hzero⟩, a, (mem_enumCoord_iff _ (hc tail htlen) D 0 a).mpr ⟨Nat.zero_le a, by simpa using hlt a (by simp), hle⟩, rfl⟩⟩
private lemma enumWeightsAux_nodup (r : ℕ) (leBound : List ℕ → Bool) (D : ℕ) : ∀ k, (enumWeightsAux r leBound D k).Nodup
  | 0 => by unfold enumWeightsAux; split_ifs <;> simp
  | k + 1 => by
      rw [enumWeightsAux, List.nodup_flatMap]
      refine ⟨fun _ _ => (enumCoord_nodup _ D 0).map fun _ _ h => (List.cons.inj h).1,
        (enumWeightsAux_nodup r leBound D k).imp fun {t₁ t₂} hne => List.disjoint_left.mpr fun _ h₁ h₂ => ?_⟩
      rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩; rcases List.mem_map.mp h₂ with ⟨_, _, hEq⟩; exact hne (List.cons.inj hEq).2.symm

/-- Soundness, completeness, and duplicate-freeness of `enumerateWeightsUpToDim` and `enumerateCorootWeightsUpToDim`. -/
theorem mem_enumerateWeightsUpToDim_iff (r : ℕ) (leBound : List ℕ → Bool) (D : ℕ)
    (hanti : ∀ ds₁ ds₂ : List ℕ, ds₁.length = r → ds₂.length = r → (∀ i, ds₁.getD i 0 ≤ ds₂.getD i 0) → leBound ds₂ = true → leBound ds₁ = true)
    (hcut : ∀ ds : List ℕ, ds.length = r → leBound ds = true → ∀ x ∈ ds, x < D) (ds : List ℕ) :
    ds ∈ enumerateWeightsUpToDim r leBound D ↔ ds.length = r ∧ leBound ds = true := by
  rw [enumerateWeightsUpToDim, mem_enumWeightsAux_iff r leBound D hanti r le_rfl]; simp only [Nat.sub_self, List.replicate_zero, List.nil_append]
  exact ⟨fun ⟨hl, _, hb⟩ => ⟨hl, hb⟩, fun ⟨hl, hb⟩ => ⟨hl, hcut ds hl hb, hb⟩⟩
theorem enumerateWeightsUpToDim_nodup (r : ℕ) (leBound : List ℕ → Bool) (D : ℕ) : (enumerateWeightsUpToDim r leBound D).Nodup := enumWeightsAux_nodup r leBound D r
theorem mem_enumerateCorootWeightsUpToDim_iff {r : ℕ} {C : List (List ℕ)} (hC : IsValidCorootMatrix r C) (D : ℕ) (ds : List ℕ) :
    ds ∈ enumerateCorootWeightsUpToDim r C D ↔ ds.length = r ∧ corootWeylDim C ds ≤ (D : ℚ) := by
  unfold enumerateCorootWeightsUpToDim
  rw [mem_enumerateWeightsUpToDim_iff r _ D (fun _ _ _ _ hle h2 => decide_eq_true (le_trans (corootDimNum_mono C hle) (of_decide_eq_true h2)))
    (fun ds hlen hb => (coroot_dynkin_lt_of_dim_le hC hlen ((corootWeylDim_le_iff_num_le hC.1 ds D).mpr (of_decide_eq_true hb))).1)]
  simp [corootWeylDim_le_iff_num_le hC.1 ds D]
theorem mem_enumerateCorootWeightsUpToDim_ofFn_iff {r : ℕ} {C : List (List ℕ)} (hC : IsValidCorootMatrix r C) (D : ℕ) (a : Fin r → ℕ) :
    List.ofFn a ∈ enumerateCorootWeightsUpToDim r C D ↔ corootWeylDim C (List.ofFn a) ≤ (D : ℚ) := by simpa using mem_enumerateCorootWeightsUpToDim_iff hC D (List.ofFn a)
theorem enumerateCorootWeightsUpToDim_nodup (r : ℕ) (C : List (List ℕ)) (D : ℕ) : (enumerateCorootWeightsUpToDim r C D).Nodup := enumerateWeightsUpToDim_nodup r _ D

/-! ### 3. Generic Integer-Scaled Euclidean-to-Coroot Bridge -/
def weightFromFund (d : ℕ) (fund : List (List ℚ)) (ds : List ℕ) : HighestWeight := (ds.zipWith (fun (n : ℕ) (ω : List ℚ) => vecScale (n : ℚ) ω) fund).foldl vecAdd (List.replicate d 0)
def corootCoeffsZ (posZ : List (List ℤ)) (s : ℤ) (fundZ : List (List ℤ)) : List (List ℕ) := posZ.map fun α => let d := s * vecDot α α; fundZ.map fun ω => (4 * vecDot ω α / d).toNat
def checkRootSystemZ (posZ : List (List ℤ)) (s : ℤ) (fundZ : List (List ℤ)) : Bool :=
  let d := posZ.head?.map List.length |>.getD 0; let r := fundZ.length; let rho2 := twoRhoZ posZ; let C := corootCoeffsZ posZ s fundZ
  !posZ.isEmpty && decide (0 < s) && posZ.all (fun α => α.length == d && vecDot α α != 0) && fundZ.all (fun ω => ω.length == d) &&
    posZ.all (fun α => let den := s * vecDot α α; let c := fundZ.map fun ω => (4 * vecDot ω α / den).toNat
      decide (0 < c.sum) && fundZ.all (fun ω => 4 * vecDot ω α == ((4 * vecDot ω α / den).toNat : ℤ) * den) &&
      vecDot rho2 α == (c.sum : ℤ) * vecDot α α) && (List.range r).all (fun k => C.contains (unitVec r k))
private lemma vecDot_vecAdd {u v α : List ℚ} (huv : u.length = v.length) : vecDot (vecAdd u v) α = vecDot u α + vecDot v α := by
  induction u generalizing v α with
  | nil => cases v with | nil => simp [vecDot, vecAdd] | cons _ _ => simp at huv
  | cons _ us ih => cases v with | nil => simp at huv | cons _ vs => cases α with | nil => simp [vecDot, vecAdd] | cons _ cs => have h := ih (v := vs) (α := cs) (by simpa using huv); simp only [vecAdd, List.zipWith_cons_cons, vecDot, List.sum_cons] at h ⊢; linarith
private lemma vecDot_vecScale (c : ℚ) : ∀ u α : List ℚ, vecDot (vecScale c u) α = c * vecDot u α
  | [], _ => by simp [vecDot, vecScale] | _ :: _, [] => by simp [vecDot, vecScale]
  | _ :: u, _ :: α => by have ih := vecDot_vecScale c u α; simp only [vecScale, List.map_cons, vecDot, List.zipWith_cons_cons, List.sum_cons] at ih ⊢; rw [ih]; ring
private lemma vecDot_rep0 (d : ℕ) : ∀ α : List ℚ, vecDot (List.replicate d (0 : ℚ)) α = 0 := by
  induction d with | zero => intro _; simp [vecDot] | succ _ ih => intro α; cases α with | nil => simp [vecDot] | cons _ t => have h := ih t; simp only [vecDot, List.replicate_succ, List.zipWith_cons_cons, List.sum_cons] at h ⊢; linarith
private lemma corootPair_vecAdd {u v α : List ℚ} (huv : u.length = v.length) : corootPair (vecAdd u v) α = corootPair u α + corootPair v α := by simp only [corootPair, vecDot_vecAdd huv]; ring
private lemma foldl_vecAdd_len {R : Type*} [Add R] (d : ℕ) : ∀ (xs : List (List R)) (acc : List R), acc.length = d → (∀ v ∈ xs, v.length = d) → (xs.foldl vecAdd acc).length = d
  | [], _, h, _ => h | v :: vs, acc, ha, hxs => foldl_vecAdd_len d vs (vecAdd acc v) (by simp [vecAdd, ha, hxs v (by simp)]) (fun w hw => hxs w (by simp [hw]))
private lemma corootPair_foldl (d : ℕ) (α : List ℚ) : ∀ (xs : List (List ℚ)) (acc : List ℚ), acc.length = d → (∀ v ∈ xs, v.length = d) → corootPair (xs.foldl vecAdd acc) α = corootPair acc α + (xs.map fun v => corootPair v α).sum
  | [], _, _, _ => by simp | v :: vs, acc, ha, hxs => by have hv := hxs v (by simp); rw [List.foldl_cons, corootPair_foldl d α vs (vecAdd acc v) (by simp [vecAdd, ha, hv]) (fun w hw => hxs w (by simp [hw])), corootPair_vecAdd (ha.trans hv.symm), List.map_cons, List.sum_cons]; ring
private lemma vecDot_toRatVec_loc (s₁ s₂ : ℚ) : ∀ u v : List ℤ, vecDot (toRatVec s₁ u) (toRatVec s₂ v) = ((vecDot (R := ℤ) u v : ℤ) : ℚ) / (s₁ * s₂)
  | [], _ => by simp [vecDot, toRatVec] | _ :: _, [] => by simp [vecDot, toRatVec]
  | _ :: u, _ :: v => by have ih := vecDot_toRatVec_loc s₁ s₂ u v; simp only [toRatVec, List.map_cons, vecDot, List.zipWith_cons_cons, List.sum_cons] at ih ⊢; rw [ih, Int.cast_add, Int.cast_mul, add_div, div_mul_div_comm]
private lemma rhoFromPos_toRatVec_loc {posZ : List (List ℤ)} (hne : posZ ≠ []) : rhoFromPos (posZ.map (toRatVec 2)) = toRatVec 4 (twoRhoZ posZ) := by
  have hadd : ∀ u w : List ℤ, vecAdd (toRatVec 2 u) (toRatVec 2 w) = toRatVec 2 (vecAdd u w) := fun u => by
    induction u with | nil => intro _; rfl | cons _ _ ih => intro w; cases w with | nil => rfl | cons _ _ => simp [vecAdd, toRatVec, ← add_div]
  have hf : ∀ (xs : List (List ℤ)) (acc : List ℤ), (xs.map (toRatVec 2)).foldl vecAdd (toRatVec 2 acc) = toRatVec 2 (xs.foldl vecAdd acc) := fun xs => by
    induction xs with | nil => intro _; rfl | cons _ _ ih => intro acc; rw [List.map_cons, List.foldl_cons, List.foldl_cons, hadd, ih]
  cases posZ with | nil => exact absurd rfl hne | cons v t =>
    simp only [List.map_cons, rhoFromPos, twoRhoZ, vecSum]; change vecScale (2 : ℚ)⁻¹ (((v :: t).map (toRatVec 2)).foldl vecAdd (List.replicate (toRatVec 2 v).length 0)) = _
    rw [show (toRatVec 2 v).length = v.length from List.length_map _, show List.replicate v.length (0 : ℚ) = toRatVec 2 (List.replicate v.length 0) by simp [toRatVec], hf]
    simp only [vecScale, toRatVec, List.map_map]; exact List.map_congr_left fun _ _ => by simp; ring
private lemma zipWith_sum_eq_natDot (s : ℤ) (hs : (s : ℚ) ≠ 0) (αZ : List ℤ) (hαnz : vecDot (R := ℤ) αZ αZ ≠ 0) :
    ∀ (ds : List ℕ) (fundZ : List (List ℤ)),
      (∀ ω ∈ fundZ, 4 * vecDot (R := ℤ) ω αZ = ((4 * vecDot (R := ℤ) ω αZ / (s * vecDot (R := ℤ) αZ αZ)).toNat : ℤ) * (s * vecDot (R := ℤ) αZ αZ)) →
      ((ds.zipWith (fun (n : ℕ) (ω : List ℚ) => vecScale (n : ℚ) ω) (fundZ.map (toRatVec (s : ℚ)))).map fun v => corootPair v (toRatVec 2 αZ)).sum =
        (natDot (fundZ.map fun ω => (4 * vecDot (R := ℤ) ω αZ / (s * vecDot (R := ℤ) αZ αZ)).toNat) ds : ℚ)
  | [], _, _ => by simp [natDot] | _ :: _, [], _ => by simp [natDot]
  | n :: ds, ω :: fundZ, hpair => by
      have hcp : corootPair (toRatVec (s : ℚ) ω) (toRatVec 2 αZ) = ((4 * vecDot (R := ℤ) ω αZ / (s * vecDot (R := ℤ) αZ αZ)).toNat : ℚ) := by
        rw [corootPair, vecDot_toRatVec_loc, vecDot_toRatVec_loc]
        have hαQ : ((vecDot (R := ℤ) αZ αZ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hαnz
        have hq : (4 : ℚ) * ((vecDot (R := ℤ) ω αZ : ℤ) : ℚ) = ((4 * vecDot (R := ℤ) ω αZ / (s * vecDot (R := ℤ) αZ αZ)).toNat : ℚ) * ((s : ℚ) * ((vecDot (R := ℤ) αZ αZ : ℤ) : ℚ)) := by exact_mod_cast hpair ω (by simp)
        field_simp [hs, hαQ]; linarith
      have ih := zipWith_sum_eq_natDot s hs αZ hαnz ds fundZ (fun w hw => hpair w (by simp [hw]))
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, corootPair, vecDot_vecScale, natDot, Nat.cast_add, Nat.cast_mul] at ih ⊢
      rw [show 2 * ((n : ℚ) * vecDot (toRatVec (↑s) ω) (toRatVec 2 αZ)) / vecDot (toRatVec 2 αZ) (toRatVec 2 αZ) = (n : ℚ) * (2 * vecDot (toRatVec (↑s) ω) (toRatVec 2 αZ) / vecDot (toRatVec 2 αZ) (toRatVec 2 αZ)) by ring, ← corootPair, hcp, ih]; ring

/-- Master bridge theorem for any integer-scaled root system passing `checkRootSystemZ`. -/
theorem bridge_of_checkRootSystemZ {posZ : List (List ℤ)} {s : ℤ} {fundZ : List (List ℤ)} (hcheck : checkRootSystemZ posZ s fundZ = true) :
    let pos := posZ.map (toRatVec 2); let fund := fundZ.map (toRatVec (s : ℚ)); let C := corootCoeffsZ posZ s fundZ
    IsValidCorootMatrix fundZ.length C ∧ (∀ ds : List ℕ, (weightFromFund (ambientDim pos) fund ds).length = ambientDim pos) ∧
    (∀ ds : List ℕ, weylDimFromPosRoots pos (weightFromFund (ambientDim pos) fund ds) = corootWeylDim C ds) := by
  dsimp only; simp only [checkRootSystemZ, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, bne_iff_ne, List.mem_range, List.contains_eq_mem] at hcheck
  obtain ⟨⟨⟨⟨⟨hne, hs⟩, hαall⟩, hωall⟩, hpairall⟩, hunit⟩ := hcheck
  have hsQ : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega); let d := posZ.head?.map List.length |>.getD 0
  have hd_eq : ambientDim (posZ.map (toRatVec 2)) = d := by cases posZ with | nil => exact absurd rfl hne | cons _ _ => simp [ambientDim, d, toRatVec]
  have hmem_len : ∀ (ds : List ℕ) (v : List ℚ), v ∈ ds.zipWith (fun (n : ℕ) (ω : List ℚ) => vecScale (n : ℚ) ω) (fundZ.map (toRatVec (s : ℚ))) → v.length = d := fun ds v hv => by
    rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩; have hi2 : i < fundZ.length := by simp at hi; omega
    simp only [List.getElem_zipWith, vecScale, List.length_map, List.getElem_map, toRatVec]; exact hωall _ (List.getElem_mem hi2)
  have hlen : ∀ ds : List ℕ, (weightFromFund (ambientDim (posZ.map (toRatVec 2))) (fundZ.map (toRatVec (s : ℚ))) ds).length = ambientDim (posZ.map (toRatVec 2)) :=
    fun ds => by rw [hd_eq]; exact foldl_vecAdd_len d _ _ (by simp) (hmem_len ds)
  refine ⟨⟨fun c hc => by rcases List.mem_map.mp hc with ⟨α, hαm, rfl⟩; exact (hpairall α hαm).1.1, fun k => hunit k.1 k.isLt⟩, hlen, fun ds => ?_⟩
  rw [weylDimFromPosRoots, rhoFromPos_toRatVec_loc hne, corootWeylDim, corootDimNum, corootDimDen, ← list_prod_div_nat, List.map_map, corootCoeffsZ, List.map_map]
  congr 1; refine List.map_congr_left fun α hαm => ?_
  have hαnz : vecDot (R := ℤ) α α ≠ 0 := (hαall α hαm).2
  have hrho_len : (toRatVec 4 (twoRhoZ posZ)).length = d := by rw [toRatVec, List.length_map, twoRhoZ, vecSum]; exact foldl_vecAdd_len d posZ _ (by simp [d]) (fun v hv => (hαall v hv).1)
  have hcp_rho : corootPair (toRatVec 4 (twoRhoZ posZ)) (toRatVec 2 α) = (((fundZ.map fun ω => (4 * vecDot (R := ℤ) ω α / (s * vecDot (R := ℤ) α α)).toNat).sum : ℕ) : ℚ) := by
    rw [corootPair, vecDot_toRatVec_loc, vecDot_toRatVec_loc]; have hαQ : ((vecDot (R := ℤ) α α : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hαnz
    have hrQ := congrArg (Int.cast (R := ℚ)) (hpairall α hαm).2; rw [Int.cast_mul, Int.cast_natCast] at hrQ; field_simp [hαQ]; linarith
  have hcp_w : corootPair (weightFromFund (ambientDim (posZ.map (toRatVec 2))) (fundZ.map (toRatVec (s : ℚ))) ds) (toRatVec 2 α) =
      (natDot (fundZ.map fun ω => (4 * vecDot (R := ℤ) ω α / (s * vecDot (R := ℤ) α α)).toNat) ds : ℚ) := by
    rw [weightFromFund, hd_eq, corootPair_foldl d _ _ _ (by simp) (hmem_len ds), show corootPair (List.replicate d 0) (toRatVec 2 α) = 0 by simp [corootPair, vecDot_rep0], zero_add]
    exact zipWith_sum_eq_natDot s hsQ α hαnz ds fundZ (hpairall α hαm).1.2
  simp only [Function.comp_apply]; rw [corootPair_vecAdd ((hlen ds).trans (hd_eq.trans hrho_len.symm)), hcp_w, hcp_rho]; push_cast; rfl

/-! ### 4. All-Rank Classical Bridges (`B_r`, `C_r`, `D_r`) -/
def diffCoroot (r i j : ℕ) : List ℕ := (List.range r).map fun k => if i ≤ k ∧ k < j then 1 else 0
def dBlock (r : ℕ) (fSum : ℕ → ℕ → List ℕ) : List (List ℕ) := (List.range r).flatMap fun i => ((List.range r).filter (i < ·)).flatMap fun j => [diffCoroot r i j, fSum i j]
def corootsB (r : ℕ) : List (List ℕ) := dBlock r (fun i j => (List.range r).map fun k => if k = r - 1 then 1 else if j ≤ k then 2 else if i ≤ k then 1 else 0) ++ (List.range r).map fun i => (List.range r).map fun k => if k = r - 1 then 1 else if i ≤ k then 2 else 0
def corootsC (r : ℕ) : List (List ℕ) := dBlock r (fun i j => (List.range r).map fun k => if j ≤ k then 2 else if i ≤ k then 1 else 0) ++ (List.range r).map fun i => (List.range r).map fun k => if i ≤ k then 1 else 0
def corootsD (r : ℕ) : List (List ℕ) := dBlock r fun i j => (List.range r).map fun k => if j = r - 1 then (if k = r - 1 then 1 else if i ≤ k ∧ k + 2 < r then 1 else 0) else (if k + 2 ≥ r then 1 else if j ≤ k then 2 else if i ≤ k then 1 else 0)
def weightB (r : ℕ) (hr : 1 ≤ r) (a : Fin r → ℕ) : Fin r → ℚ := fun i => (∑ k : Fin r, if i.1 ≤ k.1 ∧ k.1 + 1 < r then (a k : ℚ) else 0) + (a ⟨r - 1, by omega⟩ : ℚ) / 2
def weightC (r : ℕ) (a : Fin r → ℕ) : Fin r → ℚ := fun i => ∑ k : Fin r, if i.1 ≤ k.1 then (a k : ℚ) else 0
def weightD (r : ℕ) (hr : 2 ≤ r) (a : Fin r → ℕ) : Fin r → ℚ := fun i =>
  if i.1 < r - 1 then (∑ k : Fin r, if i.1 ≤ k.1 ∧ k.1 + 2 < r then (a k : ℚ) else 0) + ((a ⟨r - 2, by omega⟩ : ℚ) + (a ⟨r - 1, by omega⟩ : ℚ)) / 2 else ((a ⟨r - 1, by omega⟩ : ℚ) - (a ⟨r - 2, by omega⟩ : ℚ)) / 2
private lemma vecDot_ofFn_rat {r : ℕ} (u v : Fin r → ℚ) : vecDot (List.ofFn u) (List.ofFn v) = ∑ m : Fin r, u m * v m := by unfold vecDot; rw [show List.zipWith (· * ·) (List.ofFn u) (List.ofFn v) = List.ofFn (fun i => u i * v i) from List.ext_getElem (by simp) fun _ _ _ => by simp, List.sum_ofFn]
private lemma foldl_vecAdd_ofFn_rat {r : ℕ} : ∀ (l : List (Fin r → ℚ)) (acc : Fin r → ℚ), (l.map List.ofFn).foldl vecAdd (List.ofFn acc) = List.ofFn (acc + l.sum)
  | [], _ => by simp | v :: vs, acc => by simp only [List.map_cons, List.foldl_cons, List.sum_cons, show vecAdd (List.ofFn acc) (List.ofFn v) = List.ofFn (acc + v) from List.ext_getElem (by simp [vecAdd]) fun _ _ _ => by simp [vecAdd], foldl_vecAdd_ofFn_rat vs, add_assoc]
private lemma list_sum_flatMap {α : Type*} (f : α → List ℚ) : ∀ l : List α, (l.flatMap f).sum = (l.map fun x => (f x).sum).sum
  | [] => by simp | _ :: t => by simp [list_sum_flatMap f t]
private lemma fin_sing {r : ℕ} (idx : ℕ) (hidx : idx < r) (f : Fin r → ℚ) : (∑ k : Fin r, if k.1 = idx then f k else 0) = f ⟨idx, hidx⟩ := by simpa [Fin.ext_iff] using Finset.sum_ite_eq' (Finset.univ : Finset (Fin r)) ⟨idx, hidx⟩ f
private lemma fin_sum_Ico_rat (r a b : ℕ) (hb : b ≤ r) : (∑ k : Fin r, if a ≤ k.1 ∧ k.1 < b then (1 : ℚ) else 0) = ((b - a : ℕ) : ℚ) := by
  have h1 : (∑ k : Fin r, if a ≤ k.1 ∧ k.1 < b then (1 : ℕ) else 0) = b - a := by
    rw [Finset.sum_boole]; simp only [Nat.cast_id]
    rw [show (Finset.univ.filter fun k : Fin r => a ≤ k.1 ∧ k.1 < b).card = (Finset.Ico a b).card from Finset.card_bij (fun k _ => k.1) (fun k hk => Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h => Fin.ext h) (fun x hx => ⟨⟨x, by have := (Finset.mem_Ico.mp hx).2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hx⟩, rfl⟩), Nat.card_Ico]
  rw [← h1, Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp

private def eRootPair (r i j : ℕ) (s : ℚ) : Fin r → ℚ := fun m => (if m.1 = i then 1 else 0) + s * (if m.1 = j then 1 else 0)
private def eRootSingle (r i : ℕ) (c : ℚ) : Fin r → ℚ := fun m => if m.1 = i then c else 0
private lemma posRootsD_eq_ofFn (r : ℕ) : posRootsD r = ((List.range r).flatMap fun i => ((List.range r).filter (i < ·)).flatMap fun j => [eRootPair r i j (-1), eRootPair r i j 1]).map List.ofFn := by
  have hDZ : posRootsDZ r = (List.range r).flatMap fun i => ((List.range r).filter (i < ·)).flatMap fun j =>
    [vecSub ((List.range r).map fun m => if m = i then (2 : ℤ) else 0) ((List.range r).map fun m => if m = j then (2 : ℤ) else 0),
     vecAdd ((List.range r).map fun m => if m = i then (2 : ℤ) else 0) ((List.range r).map fun m => if m = j then (2 : ℤ) else 0)] := rfl
  simp only [posRootsD, hDZ, List.map_flatMap, List.map_cons, List.map_nil]
  refine List.flatMap_congr fun i _ => List.flatMap_congr fun j _ =>
    congrArg₂ List.cons (List.ext_getElem (by simp [toRatVec, vecSub]) fun _ _ _ => by simp [toRatVec, vecSub, eRootPair]; split_ifs <;> norm_num)
      (congrArg (· :: []) (List.ext_getElem (by simp [toRatVec, vecAdd]) fun _ _ _ => by simp [toRatVec, vecAdd, eRootPair]; split_ifs <;> norm_num))
private lemma basisVecQ_eq_ofFn (r i : ℕ) (c : ℚ) : basisVecQ r i c = List.ofFn (eRootSingle r i c) := List.ext_getElem (by simp [basisVecQ]) fun _ _ _ => by simp [basisVecQ, eRootSingle]

private lemma vecSum_posRootsD (r : ℕ) : vecSum r (posRootsD r) = List.ofFn (fun m : Fin r => 2 * ((r - 1 - m.1 : ℕ) : ℚ)) := by
  rw [vecSum, posRootsD_eq_ofFn, show List.replicate r (0 : ℚ) = List.ofFn (0 : Fin r → ℚ) from List.ext_getElem (by simp) fun _ _ _ => by simp, foldl_vecAdd_ofFn_rat, zero_add]; congr 1; ext m
  have happly : ∀ l : List (Fin r → ℚ), l.sum m = (l.map (· m)).sum := fun l => by induction l with | nil => simp | cons _ _ ih => simp [ih]
  have hmc : ∀ (c : ℚ) (l : List ℕ), (l.map fun _ => c).sum = (l.length : ℚ) * c := fun c l => by induction l with | nil => simp | cons _ _ ih => simp; ring
  have hcard : ∀ i < r, ((List.range r).filter (i < ·)).length = r - 1 - i := fun i hi => by
    have h1 : ∀ n, (List.range (n + (i + 1))).filter (i < ·) = (List.range n).map (· + (i + 1)) := fun n => by
      induction n with
      | zero => simp only [zero_add, List.range_zero, List.map_nil, List.filter_eq_nil_iff, List.mem_range, decide_eq_true_eq]; intro _ hx; omega
      | succ k ih => rw [show k + 1 + (i + 1) = (k + (i + 1)) + 1 by omega, List.range_succ, List.filter_append, ih, List.range_succ, List.map_append]; simp [show i < k + (i + 1) by omega]
    rw [show (List.range r).filter (i < ·) = (List.range (r - 1 - i)).map (· + (i + 1)) by simpa [show r - 1 - i + (i + 1) = r by omega] using h1 (r - 1 - i), List.length_map, List.length_range]
  rw [happly, List.map_flatMap, list_sum_flatMap, congrArg List.sum (List.map_congr_left fun i hi => show
      (((List.range r).filter (i < ·)).flatMap (fun j => [eRootPair r i j (-1), eRootPair r i j 1]) |>.map (· m)).sum = if m.1 = i then 2 * ((r - 1 - i : ℕ) : ℚ) else 0 by
    rw [List.mem_range] at hi; rw [List.map_flatMap, list_sum_flatMap, congrArg List.sum (List.map_congr_left fun j _ => show ([eRootPair r i j (-1), eRootPair r i j 1].map (· m)).sum = if m.1 = i then 2 else 0 by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eRootPair]; split_ifs <;> ring), hmc, hcard i hi]; split_ifs <;> ring)]
  rw [show ((List.range r).map fun i => if m.1 = i then 2 * ((r - 1 - i : ℕ) : ℚ) else 0).sum = ∑ i : Fin r, if m = i then 2 * ((r - 1 - i.1 : ℕ) : ℚ) else 0 by
    rw [← List.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ => by simp [Fin.ext_iff]]; simp

private lemma ambientDim_posRootsD {r : ℕ} (hr : 2 ≤ r) : ambientDim (posRootsD r) = r := by
  have hmem : List.ofFn (eRootPair r 0 1 (-1)) ∈ posRootsD r := by rw [posRootsD_eq_ofFn]; exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ⟨1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by decide⟩, by simp⟩⟩, rfl⟩
  cases hp : posRootsD r with | nil => simp [hp] at hmem | cons v _ => have hv : v ∈ posRootsD r := by rw [hp]; simp
                                                                       rw [posRootsD_eq_ofFn] at hv; rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; simp [ambientDim]
private lemma ambientDim_append_basis {r : ℕ} (hr : 1 ≤ r) (c : ℚ) : ambientDim (posRootsD r ++ (List.range r).map fun i => basisVecQ r i c) = r := by
  have hne : posRootsD r ++ (List.range r).map (fun i => basisVecQ r i c) ≠ [] := fun h => by have := congrArg List.length h; simp at this; omega
  cases hp : posRootsD r ++ (List.range r).map fun i => basisVecQ r i c with | nil => exact absurd hp hne | cons v _ =>
    have hv : v ∈ posRootsD r ++ (List.range r).map fun i => basisVecQ r i c := by rw [hp]; simp
    rcases List.mem_append.mp hv with h1 | h2
    · rw [posRootsD_eq_ofFn] at h1; rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; simp [ambientDim]
    · rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; simp [ambientDim, basisVecQ]
private lemma rhoFromPos_D {r : ℕ} (hr : 2 ≤ r) : rhoFromPos (posRootsD r) = List.ofFn (weightD r hr fun _ => 1) := by
  have hlen := ambientDim_posRootsD hr
  cases hp : posRootsD r with | nil => rw [hp] at hlen; simp [ambientDim] at hlen; omega | cons _ _ =>
    rw [hp, ambientDim] at hlen; rw [rhoFromPos, hlen, ← hp, vecSum_posRootsD, vecScale, List.map_ofFn]; congr 1; ext m; have hm := m.isLt; simp only [Function.comp_apply, weightD]; push_cast
    split_ifs with hlt
    · rw [show (∑ k : Fin r, if m.1 ≤ k.1 ∧ k.1 + 2 < r then (1 : ℚ) else 0) = ((r - 2 - m.1 : ℕ) : ℚ) by
        rw [← fin_sum_Ico_rat r m.1 (r - 2) (by omega)]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> first | omega | rfl,
        Nat.cast_sub (by omega : m.1 ≤ r - 2), Nat.cast_sub hr, Nat.cast_sub (by omega : m.1 ≤ r - 1), Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
    · simp [show m.1 = r - 1 by omega]
private lemma rhoFromPos_BC {r : ℕ} (hr : 1 ≤ r) (c : ℚ) : rhoFromPos (posRootsD r ++ (List.range r).map fun i => basisVecQ r i c) = List.ofFn (fun m : Fin r => (r : ℚ) - 1 - (m.1 : ℚ) + c / 2) := by
  have hlen := ambientDim_append_basis hr c
  cases hp : posRootsD r ++ (List.range r).map fun i => basisVecQ r i c with | nil => rw [hp] at hlen; simp [ambientDim] at hlen; omega | cons _ _ =>
    rw [hp, ambientDim] at hlen; rw [rhoFromPos, hlen, ← hp, vecSum, List.foldl_append]
    change vecScale (2 : ℚ)⁻¹ ((((List.range r).map fun i => basisVecQ r i c)).foldl vecAdd (vecSum r (posRootsD r))) = _
    rw [vecSum_posRootsD, show ((List.range r).map fun i => basisVecQ r i c) = ((List.range r).map (fun i => eRootSingle r i c)).map List.ofFn by rw [List.map_map]; exact List.map_congr_left fun i _ => basisVecQ_eq_ofFn r i c, foldl_vecAdd_ofFn_rat, vecScale, List.map_ofFn]
    congr 1; ext m; have hm := m.isLt
    have hsum : ((List.range r).map (fun i => eRootSingle r i c)).sum m = c := by
      have ha : ∀ l : List (Fin r → ℚ), l.sum m = (l.map (· m)).sum := fun l => by induction l with | nil => simp | cons _ _ ih => simp [ih]
      rw [ha, List.map_map, show ((List.range r).map ((· m) ∘ fun i => eRootSingle r i c)).sum = ∑ i : Fin r, if m = i then c else 0 by rw [← List.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ => by simp [eRootSingle, Fin.ext_iff]]; simp
    simp only [Function.comp_apply, Pi.add_apply, hsum, Nat.cast_sub (by omega : m.1 ≤ r - 1), Nat.cast_sub hr]; push_cast; ring
private lemma rhoFromPos_B {r : ℕ} (hr : 1 ≤ r) : rhoFromPos (posRootsB r) = List.ofFn (weightB r hr fun _ => 1) := by
  rw [posRootsB, rhoFromPos_BC hr 1]; congr 1; ext m; have hm := m.isLt; simp only [weightB]; push_cast
  rw [show (∑ k : Fin r, if m.1 ≤ k.1 ∧ k.1 + 1 < r then (1 : ℚ) else 0) = ((r - 1 - m.1 : ℕ) : ℚ) by
    rw [← fin_sum_Ico_rat r m.1 (r - 1) (by omega)]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> first | omega | rfl, Nat.cast_sub (by omega : m.1 ≤ r - 1), Nat.cast_sub hr]; push_cast; ring
private lemma rhoFromPos_C {r : ℕ} (hr : 1 ≤ r) : rhoFromPos (posRootsC r) = List.ofFn (weightC r fun _ => 1) := by
  rw [posRootsC, rhoFromPos_BC hr 2]; congr 1; ext m; have hm := m.isLt; simp only [weightC]; push_cast
  rw [show (∑ k : Fin r, if m.1 ≤ k.1 then (1 : ℚ) else 0) = ((r - m.1 : ℕ) : ℚ) by rw [← fin_sum_Ico_rat r m.1 r le_rfl]; exact Finset.sum_congr rfl fun k _ => by have := k.isLt; split_ifs <;> first | omega | rfl, Nat.cast_sub hm.le]; ring

private lemma corootPair_eRootPair {r i j : ℕ} (hij : i < j) (hj : j < r) {s : ℚ} (hs : s * s = 1) (v : Fin r → ℚ) :
    corootPair (List.ofFn v) (List.ofFn (eRootPair r i j s)) = v ⟨i, by omega⟩ + s * v ⟨j, hj⟩ := by
  rw [corootPair, vecDot_ofFn_rat, vecDot_ofFn_rat]
  rw [show ∑ m : Fin r, v m * eRootPair r i j s m = v ⟨i, by omega⟩ + s * v ⟨j, hj⟩ by
    simp_rw [eRootPair, mul_add, Finset.sum_add_distrib, show ∀ m : Fin r, v m * (if m.1 = i then (1 : ℚ) else 0) = if m.1 = i then v m else 0 from fun _ => by split_ifs <;> ring,
      show ∀ m : Fin r, v m * (s * if m.1 = j then (1 : ℚ) else 0) = if m.1 = j then s * v m else 0 from fun _ => by split_ifs <;> ring]
    rw [fin_sing i (by omega) v, fin_sing j hj (fun m => s * v m)],
    show ∑ m : Fin r, eRootPair r i j s m * eRootPair r i j s m = 2 by
      simp_rw [show ∀ m : Fin r, eRootPair r i j s m * eRootPair r i j s m = (if m = ⟨i, by omega⟩ then (1 : ℚ) else 0) + (if m = ⟨j, hj⟩ then 1 else 0) from fun m => by
        simp only [eRootPair, Fin.ext_iff]; by_cases h1 : m.1 = i <;> by_cases h2 : m.1 = j
        · omega
        · simp [h1, show i ≠ j by omega]
        · simp [h2, show j ≠ i by omega, hs]
        · simp [h1, h2], Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]; norm_num]; ring
private lemma corootPair_eRootSingle {r i : ℕ} (hi : i < r) {c : ℚ} (hc : c ≠ 0) (v : Fin r → ℚ) : corootPair (List.ofFn v) (List.ofFn (eRootSingle r i c)) = 2 * v ⟨i, hi⟩ / c := by
  rw [corootPair, vecDot_ofFn_rat, vecDot_ofFn_rat, show ∑ m : Fin r, v m * eRootSingle r i c m = v ⟨i, hi⟩ * c by simp_rw [eRootSingle, mul_ite, mul_zero]; exact fin_sing i hi (fun m => v m * c),
    show ∑ m : Fin r, eRootSingle r i c m * eRootSingle r i c m = c * c by simp_rw [show ∀ m : Fin r, eRootSingle r i c m * eRootSingle r i c m = if m = ⟨i, hi⟩ then c * c else 0 from fun _ => by simp only [eRootSingle, Fin.ext_iff]; split_ifs <;> simp, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]]; field_simp [hc]
private lemma natDot_range_map {r : ℕ} (f : ℕ → ℕ) (a : Fin r → ℕ) : natDot ((List.range r).map f) (List.ofFn a) = ∑ k : Fin r, f k.1 * a k := by
  rw [show (List.range r).map f = List.ofFn (fun k : Fin r => f k.1) from List.ext_getElem (by simp) fun _ _ _ => by simp, natDot_ofFn]
private lemma sum_range_map {r : ℕ} (f : ℕ → ℕ) : ((List.range r).map f).sum = ∑ k : Fin r, f k.1 := by
  rw [show (List.range r).map f = List.ofFn (fun k : Fin r => f k.1) from List.ext_getElem (by simp) fun _ _ _ => by simp, List.sum_ofFn]
private lemma natDot_ones {r : ℕ} (c : List ℕ) (hc : c.length = r) : natDot c (List.ofFn (fun _ : Fin r => (1 : ℕ))) = c.sum := by
  rw [show c = List.ofFn (fun k : Fin r => c.getD k.1 0) from List.ext_getElem (by simp [hc]) fun i hi _ => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < c.length)], natDot_ofFn, List.sum_ofFn]; simp

private lemma prod_posRootsD_eq {r : ℕ} (wFn : (Fin r → ℕ) → Fin r → ℚ) (fSum : ℕ → ℕ → List ℕ) (a : Fin r → ℕ)
    (hLen : ∀ i j, i < j → j < r → (fSum i j).length = r)
    (hDiff : ∀ (b : Fin r → ℕ) i j (hij : i < j) (hj : j < r), wFn b ⟨i, by omega⟩ - wFn b ⟨j, hj⟩ = (natDot (diffCoroot r i j) (List.ofFn b) : ℚ))
    (hSum : ∀ (b : Fin r → ℕ) i j (hij : i < j) (hj : j < r), wFn b ⟨i, by omega⟩ + wFn b ⟨j, hj⟩ = (natDot (fSum i j) (List.ofFn b) : ℚ)) :
    ((posRootsD r).map fun α => corootPair (vecAdd (List.ofFn (wFn a)) (List.ofFn (wFn fun _ => 1))) α / corootPair (List.ofFn (wFn fun _ => 1)) α).prod =
    ((dBlock r fSum).map fun c => ((natDot c (List.ofFn a) + c.sum : ℕ) : ℚ) / (c.sum : ℚ)).prod := by
  rw [show vecAdd (List.ofFn (wFn a)) (List.ofFn (wFn fun _ => 1)) = List.ofFn (wFn a + wFn fun _ => 1) from List.ext_getElem (by simp [vecAdd]) fun _ _ _ => by simp [vecAdd], posRootsD_eq_ofFn, List.map_map, dBlock]; simp only [List.map_flatMap]; congr 1
  refine List.flatMap_congr fun i hi => List.flatMap_congr fun j hj => ?_; rw [List.mem_range] at hi; rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
  have hd_s : ((diffCoroot r i j).sum : ℚ) = (natDot (diffCoroot r i j) (List.ofFn (fun _ : Fin r => (1 : ℕ))) : ℚ) := by rw [natDot_ones _ (by simp [diffCoroot])]
  have hs_s : ((fSum i j).sum : ℚ) = (natDot (fSum i j) (List.ofFn (fun _ : Fin r => (1 : ℕ))) : ℚ) := by rw [natDot_ones _ (hLen i j hj.2 hj.1)]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, corootPair_eRootPair hj.2 hj.1 (by norm_num : (-1 : ℚ) * -1 = 1), corootPair_eRootPair hj.2 hj.1 (by norm_num : (1 : ℚ) * 1 = 1),
    Pi.add_apply, Nat.cast_add, hd_s, hs_s, show ∀ x y : ℚ, x + -1 * y = x - y from fun _ _ => by ring, one_mul, ← hDiff a i j hj.2 hj.1, ← hDiff (fun _ => 1) i j hj.2 hj.1, ← hSum a i j hj.2 hj.1, ← hSum (fun _ => 1) i j hj.2 hj.1]
  exact congrArg₂ List.cons (by ring) (congrArg (· :: []) (by ring))
private lemma prod_basis_eq {r : ℕ} (wFn : (Fin r → ℕ) → Fin r → ℚ) (c : ℚ) (hc : c ≠ 0) (fC : ℕ → List ℕ) (a : Fin r → ℕ)
    (hLen : ∀ i < r, (fC i).length = r) (hPair : ∀ (b : Fin r → ℕ) (i : ℕ) (hi : i < r), 2 * wFn b ⟨i, hi⟩ / c = (natDot (fC i) (List.ofFn b) : ℚ)) :
    (((List.range r).map fun i => basisVecQ r i c).map fun α => corootPair (vecAdd (List.ofFn (wFn a)) (List.ofFn (wFn fun _ => 1))) α / corootPair (List.ofFn (wFn fun _ => 1)) α).prod =
    (((List.range r).map fC).map fun v => ((natDot v (List.ofFn a) + v.sum : ℕ) : ℚ) / (v.sum : ℚ)).prod := by
  rw [show vecAdd (List.ofFn (wFn a)) (List.ofFn (wFn fun _ => 1)) = List.ofFn (wFn a + wFn fun _ => 1) from List.ext_getElem (by simp [vecAdd]) fun _ _ _ => by simp [vecAdd], List.map_map, List.map_map]; congr 1
  refine List.map_congr_left fun i hi => ?_; rw [List.mem_range] at hi
  have hsum : ((fC i).sum : ℚ) = 2 * wFn (fun _ => 1) ⟨i, hi⟩ / c := by rw [hPair, natDot_ones _ (hLen i hi)]
  simp only [Function.comp_apply, basisVecQ_eq_ofFn, corootPair_eRootSingle hi hc, Pi.add_apply, Nat.cast_add, ← hPair a i hi, hsum]; ring
private lemma dBlock_valid_part {r : ℕ} (f : ℕ → ℕ → List ℕ) (hf : ∀ i j, i < j → j < r → 0 < (f i j).sum) :
    (∀ c ∈ dBlock r f, 0 < c.sum) ∧ (∀ k : Fin r, k.1 + 1 < r → unitVec r k.1 ∈ dBlock r f) :=
  ⟨fun c hc => by
     rcases List.mem_flatMap.mp hc with ⟨i, hi, h1⟩; rcases List.mem_flatMap.mp h1 with ⟨j, hj, h2⟩; rw [List.mem_range] at hi; rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
     rcases List.mem_cons.mp h2 with rfl | h3
     · rw [diffCoroot, sum_range_map]; exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨i, hi⟩, Finset.mem_univ _, by simp [hj.2]⟩
     · rcases List.mem_singleton.mp h3 with rfl; exact hf i j hj.2 hj.1,
   fun k hk => List.mem_flatMap.mpr ⟨k.1, List.mem_range.mpr k.isLt, List.mem_flatMap.mpr ⟨k.1 + 1, List.mem_filter.mpr ⟨List.mem_range.mpr hk, by simp⟩,
     by rw [show diffCoroot r k.1 (k.1 + 1) = unitVec r k.1 from List.map_congr_left fun m _ => by by_cases h : m = k.1 <;> (simp [h]; try omega)]; simp⟩⟩⟩

/-- Validity of `corootsB r`, `corootsC r`, and `corootsD r` for all ranks. -/
theorem isValidCorootMatrix_B {r : ℕ} (hr : 1 ≤ r) : IsValidCorootMatrix r (corootsB r) := by
  have hd := dBlock_valid_part (r := r) (fun i j => (List.range r).map fun k => if k = r - 1 then 1 else if j ≤ k then 2 else if i ≤ k then 1 else 0) (fun _ _ _ _ => by rw [sum_range_map]; exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by simp⟩)
  exact ⟨fun c hc => (List.mem_append.mp hc).elim (hd.1 c) fun hS => by rcases List.mem_map.mp hS with ⟨_, _, rfl⟩; rw [sum_range_map]; exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by simp⟩,
    fun k => if hk : k.1 + 1 < r then List.mem_append_left _ (hd.2 k hk) else List.mem_append_right _ (List.mem_map.mpr ⟨r - 1, List.mem_range.mpr (by omega), List.map_congr_left fun _ hm => by rw [List.mem_range] at hm; simp only [show k.1 = r - 1 by omega]; split_ifs <;> omega⟩)⟩
theorem isValidCorootMatrix_C {r : ℕ} (hr : 1 ≤ r) : IsValidCorootMatrix r (corootsC r) := by
  have hd := dBlock_valid_part (r := r) (fun i j => (List.range r).map fun k => if j ≤ k then 2 else if i ≤ k then 1 else 0) (fun _ j _ hj => by rw [sum_range_map]; exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨j, hj⟩, Finset.mem_univ _, by simp⟩)
  exact ⟨fun c hc => (List.mem_append.mp hc).elim (hd.1 c) fun hL => by rcases List.mem_map.mp hL with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; rw [sum_range_map]; exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨i, hi⟩, Finset.mem_univ _, by simp⟩,
    fun k => if hk : k.1 + 1 < r then List.mem_append_left _ (hd.2 k hk) else List.mem_append_right _ (List.mem_map.mpr ⟨r - 1, List.mem_range.mpr (by omega), List.map_congr_left fun _ hm => by rw [List.mem_range] at hm; simp only [show k.1 = r - 1 by omega]; split_ifs <;> omega⟩)⟩
theorem isValidCorootMatrix_D {r : ℕ} (hr : 2 ≤ r) : IsValidCorootMatrix r (corootsD r) := by
  have hd := dBlock_valid_part (r := r) (fun i j => (List.range r).map fun k => if j = r - 1 then (if k = r - 1 then 1 else if i ≤ k ∧ k + 2 < r then 1 else 0) else (if k + 2 ≥ r then 1 else if j ≤ k then 2 else if i ≤ k then 1 else 0)) (fun _ _ _ _ => by rw [sum_range_map]; exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by dsimp only; split_ifs <;> omega⟩)
  exact ⟨hd.1, fun k => if hk : k.1 + 1 < r then hd.2 k hk else List.mem_flatMap.mpr ⟨r - 2, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ⟨r - 1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp; omega⟩,
    List.mem_cons_of_mem _ (List.mem_singleton.mpr (List.map_congr_left fun _ hm => by rw [List.mem_range] at hm; simp only [show k.1 = r - 1 by omega]; split_ifs <;> omega))⟩⟩⟩

/-- Exact all-rank bridges for `B_r`, `C_r`, and `D_r`. -/
theorem repDim_B_eq_corootWeylDim {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) : repDim (.so (2 * r + 1)) (List.ofFn (weightB r hr a)) = corootWeylDim (corootsB r) (List.ofFn a) := by
  rw [show repDim (.so (2 * r + 1)) (List.ofFn (weightB r hr a)) = weylDimFromPosRoots (posRootsB r) (List.ofFn (weightB r hr a)) by simp [repDim, posRootsOf, show (2 * r + 1) / 2 = r by omega, normWeight, posRootsB, ambientDim_append_basis hr 1],
    weylDimFromPosRoots, rhoFromPos_B hr, corootWeylDim, corootDimNum, corootDimDen, ← list_prod_div_nat, posRootsB, corootsB, List.map_append, List.prod_append, List.map_append, List.prod_append]
  congr 1
  · refine prod_posRootsD_eq (weightB r hr) _ a (fun _ _ _ _ => by simp) (fun b i j hij hj => ?_) (fun b i j hij hj => ?_)
    · rw [diffCoroot, natDot_range_map, Nat.cast_sum]; simp only [weightB, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by have := k.isLt; split_ifs <;> first | omega | simp
    · rw [natDot_range_map, Nat.cast_sum]; simp only [weightB]
      rw [show (∑ k : Fin r, if i ≤ k.1 ∧ k.1 + 1 < r then (b k : ℚ) else 0) + (b ⟨r - 1, by omega⟩ : ℚ) / 2 + ((∑ k : Fin r, if j ≤ k.1 ∧ k.1 + 1 < r then (b k : ℚ) else 0) + (b ⟨r - 1, by omega⟩ : ℚ) / 2) =
          (∑ k : Fin r, if i ≤ k.1 ∧ k.1 + 1 < r then (b k : ℚ) else 0) + (∑ k : Fin r, if j ≤ k.1 ∧ k.1 + 1 < r then (b k : ℚ) else 0) + (b ⟨r - 1, by omega⟩ : ℚ) by ring, ← fin_sing (r - 1) (by omega) (fun k => (b k : ℚ)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by have := k.isLt; split_ifs <;> first | omega | (push_cast; ring)
  · refine prod_basis_eq (weightB r hr) 1 one_ne_zero _ a (fun _ _ => by simp) fun b i hi => ?_
    rw [natDot_range_map, Nat.cast_sum]; simp only [weightB, div_one]
    rw [show 2 * ((∑ k : Fin r, if i ≤ k.1 ∧ k.1 + 1 < r then (b k : ℚ) else 0) + (b ⟨r - 1, by omega⟩ : ℚ) / 2) = (∑ k : Fin r, 2 * (if i ≤ k.1 ∧ k.1 + 1 < r then (b k : ℚ) else 0)) + (b ⟨r - 1, by omega⟩ : ℚ) by rw [← Finset.mul_sum]; ring,
      ← fin_sing (r - 1) (by omega) (fun k => (b k : ℚ)), ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by have := k.isLt; split_ifs <;> first | omega | (push_cast; ring)
theorem repDim_C_eq_corootWeylDim {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) : repDim (.sp r) (List.ofFn (weightC r a)) = corootWeylDim (corootsC r) (List.ofFn a) := by
  rw [show repDim (.sp r) (List.ofFn (weightC r a)) = weylDimFromPosRoots (posRootsC r) (List.ofFn (weightC r a)) by simp [repDim, posRootsOf, normWeight, posRootsC, ambientDim_append_basis hr 2],
    weylDimFromPosRoots, rhoFromPos_C hr, corootWeylDim, corootDimNum, corootDimDen, ← list_prod_div_nat, posRootsC, corootsC, List.map_append, List.prod_append, List.map_append, List.prod_append]
  congr 1
  · refine prod_posRootsD_eq (weightC r) _ a (fun _ _ _ _ => by simp) (fun b i j hij hj => ?_) (fun b i j hij hj => ?_)
    · rw [diffCoroot, natDot_range_map, Nat.cast_sum]; simp only [weightC, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> first | omega | simp
    · rw [natDot_range_map, Nat.cast_sum]; simp only [weightC, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> first | omega | (push_cast; ring)
  · refine prod_basis_eq (weightC r) 2 (by norm_num) _ a (fun _ _ => by simp) fun b i hi => ?_
    rw [natDot_range_map, Nat.cast_sum]; simp only [weightC, mul_div_cancel_left₀ _ (by norm_num : (2 : ℚ) ≠ 0)]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
theorem repDim_D_eq_corootWeylDim {r : ℕ} (hr : 2 ≤ r) (a : Fin r → ℕ) : repDim (.so (2 * r)) (List.ofFn (weightD r hr a)) = corootWeylDim (corootsD r) (List.ofFn a) := by
  rw [show repDim (.so (2 * r)) (List.ofFn (weightD r hr a)) = weylDimFromPosRoots (posRootsD r) (List.ofFn (weightD r hr a)) by simp [repDim, posRootsOf, show (2 * r) / 2 = r by omega, normWeight, ambientDim_posRootsD hr],
    weylDimFromPosRoots, rhoFromPos_D hr, corootWeylDim, corootDimNum, corootDimDen, ← list_prod_div_nat, corootsD]
  refine prod_posRootsD_eq (weightD r hr) _ a (fun _ _ _ _ => by simp) (fun b i j hij hj => ?_) (fun b i j hij hj => ?_)
  · rw [diffCoroot, natDot_range_map, Nat.cast_sum]; by_cases hj1 : j < r - 1
    · simp only [weightD, show i < r - 1 by omega, hj1, ↓reduceIte, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by have := k.isLt; split_ifs <;> first | omega | simp
    · simp only [weightD, show i < r - 1 by omega, hj1, ↓reduceIte]
      rw [show (∑ k : Fin r, if i ≤ k.1 ∧ k.1 + 2 < r then (b k : ℚ) else 0) + ((b ⟨r - 2, by omega⟩ : ℚ) + (b ⟨r - 1, by omega⟩ : ℚ)) / 2 - ((b ⟨r - 1, by omega⟩ : ℚ) - (b ⟨r - 2, by omega⟩ : ℚ)) / 2 = (∑ k : Fin r, if i ≤ k.1 ∧ k.1 + 2 < r then (b k : ℚ) else 0) + (b ⟨r - 2, by omega⟩ : ℚ) by ring, ← fin_sing (r - 2) (by omega) (fun k => (b k : ℚ)), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by have := k.isLt; split_ifs <;> first | omega | (push_cast; ring)
  · rw [natDot_range_map, Nat.cast_sum]; by_cases hjeq : j = r - 1
    · simp only [hjeq, ↓reduceIte, weightD, show i < r - 1 by omega, show ¬(r - 1 < r - 1) by omega]
      rw [show (∑ k : Fin r, if i ≤ k.1 ∧ k.1 + 2 < r then (b k : ℚ) else 0) + ((b ⟨r - 2, by omega⟩ : ℚ) + (b ⟨r - 1, by omega⟩ : ℚ)) / 2 + ((b ⟨r - 1, by omega⟩ : ℚ) - (b ⟨r - 2, by omega⟩ : ℚ)) / 2 = (∑ k : Fin r, if i ≤ k.1 ∧ k.1 + 2 < r then (b k : ℚ) else 0) + (b ⟨r - 1, by omega⟩ : ℚ) by ring, ← fin_sing (r - 1) (by omega) (fun k => (b k : ℚ)), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by have := k.isLt; split_ifs <;> first | omega | (push_cast; ring)
    · simp only [hjeq, ↓reduceIte, weightD, show i < r - 1 by omega, show j < r - 1 by omega]
      rw [show (∑ k : Fin r, if i ≤ k.1 ∧ k.1 + 2 < r then (b k : ℚ) else 0) + ((b ⟨r - 2, by omega⟩ : ℚ) + (b ⟨r - 1, by omega⟩ : ℚ)) / 2 + ((∑ k : Fin r, if j ≤ k.1 ∧ k.1 + 2 < r then (b k : ℚ) else 0) + ((b ⟨r - 2, by omega⟩ : ℚ) + (b ⟨r - 1, by omega⟩ : ℚ)) / 2) =
          (∑ k : Fin r, if i ≤ k.1 ∧ k.1 + 2 < r then (b k : ℚ) else 0) + (∑ k : Fin r, if j ≤ k.1 ∧ k.1 + 2 < r then (b k : ℚ) else 0) + (b ⟨r - 2, by omega⟩ : ℚ) + (b ⟨r - 1, by omega⟩ : ℚ) by ring,
        ← fin_sing (r - 2) (by omega) (fun k => (b k : ℚ)), ← fin_sing (r - 1) (by omega) (fun k => (b k : ℚ)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by have := k.isLt; split_ifs <;> first | omega | (push_cast; ring)

/-! ### 5. Exceptional Coroot Systems (`G₂, F₄, E₆, E₇, E₈`) & Complete Family Enumerators -/

def fundG2Z : List (List ℤ) := [[0, -1, 1], [-1, -1, 2]]
def fundF4Z : List (List ℤ) := [[2, 2, 0, 0], [4, 2, 2, 0], [3, 1, 1, 1], [2, 0, 0, 0]]
def fundE6Z : List (List ℤ) := [[2, 2, 2, 6, 0, 0, 0, 0], [4, 4, 4, 6, 6, 0, 0, 0], [6, 6, 6, 6, 6, 6, 0, 0], [5, 5, 5, 3, 3, 3, 3, -3], [3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 4, 0, 0, 0, 0, 0]]
def fundE7Z : List (List ℤ) := [[1, -1, 2, 0, 0, 0, 0, 0], [2, -2, 2, 2, 0, 0, 0, 0], [3, -3, 2, 2, 2, 0, 0, 0], [4, -4, 2, 2, 2, 2, 0, 0], [3, -3, 1, 1, 1, 1, 1, -1], [2, -2, 1, 1, 1, 1, 1, 1], [2, -2, 0, 0, 0, 0, 0, 0]]
def fundE8Z : List (List ℤ) := [[2, 2, 0, 0, 0, 0, 0, 0], [4, 2, 2, 0, 0, 0, 0, 0], [6, 2, 2, 2, 0, 0, 0, 0], [8, 2, 2, 2, 2, 0, 0, 0], [10, 2, 2, 2, 2, 2, 0, 0], [7, 1, 1, 1, 1, 1, 1, -1], [5, 1, 1, 1, 1, 1, 1, 1], [4, 0, 0, 0, 0, 0, 0, 0]]
def corootsG2 : List (List ℕ) := corootCoeffsZ posRootsG2Z 1 fundG2Z
def corootsF4 : List (List ℕ) := corootCoeffsZ posRootsF4Z 2 fundF4Z
def corootsE6 : List (List ℕ) := corootCoeffsZ posRootsE6Z 6 fundE6Z
def corootsE7 : List (List ℕ) := corootCoeffsZ posRootsE7Z 2 fundE7Z
def corootsE8 : List (List ℕ) := corootCoeffsZ posRootsE8Z 2 fundE8Z
def weightG2 (ds : List ℕ) : HighestWeight := weightFromFund (ambientDim posRootsG2) (fundG2Z.map (toRatVec 1)) ds
def weightF4 (ds : List ℕ) : HighestWeight := weightFromFund (ambientDim posRootsF4) (fundF4Z.map (toRatVec 2)) ds
def weightE6 (ds : List ℕ) : HighestWeight := weightFromFund (ambientDim posRootsE6) (fundE6Z.map (toRatVec 6)) ds
def weightE7 (ds : List ℕ) : HighestWeight := weightFromFund (ambientDim posRootsE7) (fundE7Z.map (toRatVec 2)) ds
def weightE8 (ds : List ℕ) : HighestWeight := weightFromFund (ambientDim posRootsE8) (fundE8Z.map (toRatVec 2)) ds

private lemma bridge_G2 : IsValidCorootMatrix 2 corootsG2 ∧ (∀ ds, (weightG2 ds).length = ambientDim posRootsG2) ∧ (∀ ds, weylDimFromPosRoots posRootsG2 (weightG2 ds) = corootWeylDim corootsG2 ds) := bridge_of_checkRootSystemZ (by decide)
private lemma bridge_F4 : IsValidCorootMatrix 4 corootsF4 ∧ (∀ ds, (weightF4 ds).length = ambientDim posRootsF4) ∧ (∀ ds, weylDimFromPosRoots posRootsF4 (weightF4 ds) = corootWeylDim corootsF4 ds) := bridge_of_checkRootSystemZ (by decide)
private lemma bridge_E6 : IsValidCorootMatrix 6 corootsE6 ∧ (∀ ds, (weightE6 ds).length = ambientDim posRootsE6) ∧ (∀ ds, weylDimFromPosRoots posRootsE6 (weightE6 ds) = corootWeylDim corootsE6 ds) := bridge_of_checkRootSystemZ (by decide +kernel)
private lemma bridge_E7 : IsValidCorootMatrix 7 corootsE7 ∧ (∀ ds, (weightE7 ds).length = ambientDim posRootsE7) ∧ (∀ ds, weylDimFromPosRoots posRootsE7 (weightE7 ds) = corootWeylDim corootsE7 ds) := bridge_of_checkRootSystemZ (by decide +kernel)
private lemma bridge_E8 : IsValidCorootMatrix 8 corootsE8 ∧ (∀ ds, (weightE8 ds).length = ambientDim posRootsE8) ∧ (∀ ds, weylDimFromPosRoots posRootsE8 (weightE8 ds) = corootWeylDim corootsE8 ds) := bridge_of_checkRootSystemZ (by decide +kernel)

def enumerateBWeightsUpToDim (r D : ℕ) : List (List ℕ) := enumerateCorootWeightsUpToDim r (corootsB r) D
def enumerateCWeightsUpToDim (r D : ℕ) : List (List ℕ) := enumerateCorootWeightsUpToDim r (corootsC r) D
def enumerateDWeightsUpToDim (r D : ℕ) : List (List ℕ) := enumerateCorootWeightsUpToDim r (corootsD r) D
def enumerateG2WeightsUpToDim (D : ℕ) : List (List ℕ) := enumerateCorootWeightsUpToDim 2 corootsG2 D
def enumerateF4WeightsUpToDim (D : ℕ) : List (List ℕ) := enumerateCorootWeightsUpToDim 4 corootsF4 D
def enumerateE6WeightsUpToDim (D : ℕ) : List (List ℕ) := enumerateCorootWeightsUpToDim 6 corootsE6 D
def enumerateE7WeightsUpToDim (D : ℕ) : List (List ℕ) := enumerateCorootWeightsUpToDim 7 corootsE7 D
def enumerateE8WeightsUpToDim (D : ℕ) : List (List ℕ) := enumerateCorootWeightsUpToDim 8 corootsE8 D

/-- Universal Dynkin-label linear cutoff `a_k + 1 ≤ repDim` across all classical and exceptional families. -/
theorem classical_exceptional_dynkin_cutoffs :
    (∀ {r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ) (k : Fin r), (a k : ℚ) + 1 ≤ repDim (.so (2 * r + 1)) (List.ofFn (weightB r hr a))) ∧
    (∀ {r : ℕ} (_hr : 1 ≤ r) (a : Fin r → ℕ) (k : Fin r), (a k : ℚ) + 1 ≤ repDim (.sp r) (List.ofFn (weightC r a))) ∧
    (∀ {r : ℕ} (hr : 2 ≤ r) (a : Fin r → ℕ) (k : Fin r), (a k : ℚ) + 1 ≤ repDim (.so (2 * r)) (List.ofFn (weightD r hr a))) ∧
    (∀ (a : Fin 2 → ℕ) (k : Fin 2), (a k : ℚ) + 1 ≤ repDim .g2 (weightG2 (List.ofFn a))) ∧
    (∀ (a : Fin 4 → ℕ) (k : Fin 4), (a k : ℚ) + 1 ≤ repDim .f4 (weightF4 (List.ofFn a))) ∧
    (∀ (a : Fin 6 → ℕ) (k : Fin 6), (a k : ℚ) + 1 ≤ repDim .e6 (weightE6 (List.ofFn a))) ∧
    (∀ (a : Fin 7 → ℕ) (k : Fin 7), (a k : ℚ) + 1 ≤ repDim .e7 (weightE7 (List.ofFn a))) ∧
    (∀ (a : Fin 8 → ℕ) (k : Fin 8), (a k : ℚ) + 1 ≤ repDim .e8 (weightE8 (List.ofFn a))) :=
  ⟨fun hr a k => repDim_B_eq_corootWeylDim hr a ▸ coroot_dynkin_ofFn_add_one_le_weylDim (isValidCorootMatrix_B hr) a k,
   fun hr a k => repDim_C_eq_corootWeylDim hr a ▸ coroot_dynkin_ofFn_add_one_le_weylDim (isValidCorootMatrix_C hr) a k,
   fun hr a k => repDim_D_eq_corootWeylDim hr a ▸ coroot_dynkin_ofFn_add_one_le_weylDim (isValidCorootMatrix_D hr) a k,
   fun a k => by simp only [repDim, posRootsOf, normWeight, bridge_G2.2.1, ↓reduceIte, bridge_G2.2.2]; exact coroot_dynkin_ofFn_add_one_le_weylDim bridge_G2.1 a k,
   fun a k => by simp only [repDim, posRootsOf, normWeight, bridge_F4.2.1, ↓reduceIte, bridge_F4.2.2]; exact coroot_dynkin_ofFn_add_one_le_weylDim bridge_F4.1 a k,
   fun a k => by simp only [repDim, posRootsOf, normWeight, bridge_E6.2.1, ↓reduceIte, bridge_E6.2.2]; exact coroot_dynkin_ofFn_add_one_le_weylDim bridge_E6.1 a k,
   fun a k => by simp only [repDim, posRootsOf, normWeight, bridge_E7.2.1, ↓reduceIte, bridge_E7.2.2]; exact coroot_dynkin_ofFn_add_one_le_weylDim bridge_E7.1 a k,
   fun a k => by simp only [repDim, posRootsOf, normWeight, bridge_E8.2.1, ↓reduceIte, bridge_E8.2.2]; exact coroot_dynkin_ofFn_add_one_le_weylDim bridge_E8.1 a k⟩

/-- Soundness, completeness, and duplicate-freeness for every classical and exceptional simple family. -/
theorem mem_enumerateBWeightsUpToDim_iff {r : ℕ} (hr : 1 ≤ r) (D : ℕ) (a : Fin r → ℕ) : List.ofFn a ∈ enumerateBWeightsUpToDim r D ↔ repDim (.so (2 * r + 1)) (List.ofFn (weightB r hr a)) ≤ (D : ℚ) := by rw [enumerateBWeightsUpToDim, mem_enumerateCorootWeightsUpToDim_ofFn_iff (isValidCorootMatrix_B hr), repDim_B_eq_corootWeylDim hr]
theorem mem_enumerateCWeightsUpToDim_iff {r : ℕ} (hr : 1 ≤ r) (D : ℕ) (a : Fin r → ℕ) : List.ofFn a ∈ enumerateCWeightsUpToDim r D ↔ repDim (.sp r) (List.ofFn (weightC r a)) ≤ (D : ℚ) := by rw [enumerateCWeightsUpToDim, mem_enumerateCorootWeightsUpToDim_ofFn_iff (isValidCorootMatrix_C hr), repDim_C_eq_corootWeylDim hr]
theorem mem_enumerateDWeightsUpToDim_iff {r : ℕ} (hr : 2 ≤ r) (D : ℕ) (a : Fin r → ℕ) : List.ofFn a ∈ enumerateDWeightsUpToDim r D ↔ repDim (.so (2 * r)) (List.ofFn (weightD r hr a)) ≤ (D : ℚ) := by rw [enumerateDWeightsUpToDim, mem_enumerateCorootWeightsUpToDim_ofFn_iff (isValidCorootMatrix_D hr), repDim_D_eq_corootWeylDim hr]
theorem mem_enumerateG2WeightsUpToDim_iff (D : ℕ) (a : Fin 2 → ℕ) : List.ofFn a ∈ enumerateG2WeightsUpToDim D ↔ repDim .g2 (weightG2 (List.ofFn a)) ≤ (D : ℚ) := by rw [enumerateG2WeightsUpToDim, mem_enumerateCorootWeightsUpToDim_ofFn_iff bridge_G2.1]; simp [repDim, posRootsOf, normWeight, bridge_G2.2.1, bridge_G2.2.2]
theorem mem_enumerateF4WeightsUpToDim_iff (D : ℕ) (a : Fin 4 → ℕ) : List.ofFn a ∈ enumerateF4WeightsUpToDim D ↔ repDim .f4 (weightF4 (List.ofFn a)) ≤ (D : ℚ) := by rw [enumerateF4WeightsUpToDim, mem_enumerateCorootWeightsUpToDim_ofFn_iff bridge_F4.1]; simp [repDim, posRootsOf, normWeight, bridge_F4.2.1, bridge_F4.2.2]
theorem mem_enumerateE6WeightsUpToDim_iff (D : ℕ) (a : Fin 6 → ℕ) : List.ofFn a ∈ enumerateE6WeightsUpToDim D ↔ repDim .e6 (weightE6 (List.ofFn a)) ≤ (D : ℚ) := by rw [enumerateE6WeightsUpToDim, mem_enumerateCorootWeightsUpToDim_ofFn_iff bridge_E6.1]; simp [repDim, posRootsOf, normWeight, bridge_E6.2.1, bridge_E6.2.2]
theorem mem_enumerateE7WeightsUpToDim_iff (D : ℕ) (a : Fin 7 → ℕ) : List.ofFn a ∈ enumerateE7WeightsUpToDim D ↔ repDim .e7 (weightE7 (List.ofFn a)) ≤ (D : ℚ) := by rw [enumerateE7WeightsUpToDim, mem_enumerateCorootWeightsUpToDim_ofFn_iff bridge_E7.1]; simp [repDim, posRootsOf, normWeight, bridge_E7.2.1, bridge_E7.2.2]
theorem mem_enumerateE8WeightsUpToDim_iff (D : ℕ) (a : Fin 8 → ℕ) : List.ofFn a ∈ enumerateE8WeightsUpToDim D ↔ repDim .e8 (weightE8 (List.ofFn a)) ≤ (D : ℚ) := by rw [enumerateE8WeightsUpToDim, mem_enumerateCorootWeightsUpToDim_ofFn_iff bridge_E8.1]; simp [repDim, posRootsOf, normWeight, bridge_E8.2.1, bridge_E8.2.2]
theorem enumerateBWeightsUpToDim_nodup (r D : ℕ) : (enumerateBWeightsUpToDim r D).Nodup := enumerateCorootWeightsUpToDim_nodup _ _ _
theorem enumerateCWeightsUpToDim_nodup (r D : ℕ) : (enumerateCWeightsUpToDim r D).Nodup := enumerateCorootWeightsUpToDim_nodup _ _ _
theorem enumerateDWeightsUpToDim_nodup (r D : ℕ) : (enumerateDWeightsUpToDim r D).Nodup := enumerateCorootWeightsUpToDim_nodup _ _ _
theorem enumerateG2WeightsUpToDim_nodup (D : ℕ) : (enumerateG2WeightsUpToDim D).Nodup := enumerateCorootWeightsUpToDim_nodup _ _ _
theorem enumerateF4WeightsUpToDim_nodup (D : ℕ) : (enumerateF4WeightsUpToDim D).Nodup := enumerateCorootWeightsUpToDim_nodup _ _ _
theorem enumerateE6WeightsUpToDim_nodup (D : ℕ) : (enumerateE6WeightsUpToDim D).Nodup := enumerateCorootWeightsUpToDim_nodup _ _ _
theorem enumerateE7WeightsUpToDim_nodup (D : ℕ) : (enumerateE7WeightsUpToDim D).Nodup := enumerateCorootWeightsUpToDim_nodup _ _ _
theorem enumerateE8WeightsUpToDim_nodup (D : ℕ) : (enumerateE8WeightsUpToDim D).Nodup := enumerateCorootWeightsUpToDim_nodup _ _ _

/-! ### 6. Kernel-Checked Automatic Discovery & Anomaly / Witten Classifications -/
/-- `C₂` (`Sp(4)`, `dim ≤ 14`): `{1, 4, 5, 10, 14}`, all cubic-anomaly-free, with `4` (`[1, 0]`) the unique odd-Witten-index irrep. -/
theorem sp4_discover_dim_le_fourteen :
    let expected : List (List ℕ) := [[0, 0], [1, 0], [2, 0], [0, 1], [0, 2]]
    let wOf (ds : List ℕ) : HighestWeight := List.ofFn (weightC 2 fun k => ds.getD k.1 0)
    enumerateCWeightsUpToDim 2 14 = expected ∧ expected.map (fun ds => corootDimNum (corootsC 2) ds / corootDimDen (corootsC 2)) = [1, 4, 10, 5, 14] ∧
    (∀ a : Fin 2 → ℕ, repDim (.sp 2) (List.ofFn (weightC 2 a)) ≤ 14 ↔ List.ofFn a ∈ expected) ∧
    (∀ ds ∈ expected, repCubicAnomaly (.sp 2) (wOf ds) = 0 ∧ (repWittenParity (.sp 2) (wOf ds) = true ↔ ds = [1, 0]) ∧ (IsReductiveAnomalyFree ⟨[.sp 2], 0⟩ [⟨![wOf ds], Fin.elim0⟩] ↔ ds ≠ [1, 0])) := by
  intro expected wOf; have heq : enumerateCWeightsUpToDim 2 14 = expected := by decide
  refine ⟨heq, by decide, fun a => by have h := (mem_enumerateCWeightsUpToDim_iff (r := 2) (by omega) 14 a).symm; rwa [heq] at h, fun ds hds => ?_⟩
  rcases List.mem_cons.mp hds with rfl | h1; · exact ⟨rfl, by decide +kernel, by decide +kernel⟩
  rcases List.mem_cons.mp h1 with rfl | h2; · exact ⟨rfl, by decide +kernel, by decide +kernel⟩
  rcases List.mem_cons.mp h2 with rfl | h3; · exact ⟨rfl, by decide +kernel, by decide +kernel⟩
  rcases List.mem_cons.mp h3 with rfl | h4; · exact ⟨rfl, by decide +kernel, by decide +kernel⟩
  rcases List.mem_singleton.mp h4 with rfl; exact ⟨rfl, by decide +kernel, by decide +kernel⟩
/-- `B₃` (`SO(7)`, `dim ≤ 21`): `{1, 7, 8, 21}`, and `D₅` (`SO(10)`, `dim ≤ 45`): `{1, 10, 16, 16̄, 45}`, all anomaly-free. -/
theorem so7_discover_dim_le_twentyone :
    let expected : List (List ℕ) := [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]]
    enumerateBWeightsUpToDim 3 21 = expected ∧ expected.map (fun ds => corootDimNum (corootsB 3) ds / corootDimDen (corootsB 3)) = [1, 7, 21, 8] ∧
    (∀ a : Fin 3 → ℕ, repDim (.so 7) (List.ofFn (weightB 3 (by omega) a)) ≤ 21 ↔ List.ofFn a ∈ expected) ∧ (∀ ds ∈ expected, IsReductiveAnomalyFree ⟨[.so 7], 0⟩ [⟨![List.ofFn (weightB 3 (by omega) fun k => ds.getD k.1 0)], Fin.elim0⟩]) := by
  intro expected; have heq : enumerateBWeightsUpToDim 3 21 = expected := by decide
  exact ⟨heq, by decide, fun a => by have h := (mem_enumerateBWeightsUpToDim_iff (r := 3) (by omega) 21 a).symm; rwa [heq] at h, fun _ _ => isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _⟩
theorem so10_discover_dim_le_fortyfive :
    let expected : List (List ℕ) := [[0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]
    enumerateDWeightsUpToDim 5 45 = expected ∧ expected.map (fun ds => corootDimNum (corootsD 5) ds / corootDimDen (corootsD 5)) = [1, 10, 45, 16, 16] ∧
    (∀ a : Fin 5 → ℕ, repDim (.so 10) (List.ofFn (weightD 5 (by omega) a)) ≤ 45 ↔ List.ofFn a ∈ expected) ∧ (∀ ds ∈ expected, IsReductiveAnomalyFree ⟨[.so 10], 0⟩ [⟨![List.ofFn (weightD 5 (by omega) fun k => ds.getD k.1 0)], Fin.elim0⟩]) := by
  intro expected; have heq : enumerateDWeightsUpToDim 5 45 = expected := by decide
  exact ⟨heq, by decide, fun a => by have h := (mem_enumerateDWeightsUpToDim_iff (r := 5) (by omega) 45 a).symm; rwa [heq] at h, fun _ _ => isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _⟩
/-- Exceptional automatic discoveries: `G₂ (≤14)`, `F₄ (≤52)`, `E₆ (≤78)`, `E₇ (≤133)`, `E₈ (≤248)`, all anomaly-free. -/
theorem g2_discover_dim_le_fourteen :
    let expected : List (List ℕ) := [[0, 0], [1, 0], [0, 1]]
    enumerateG2WeightsUpToDim 14 = expected ∧ expected.map (fun ds => corootDimNum corootsG2 ds / corootDimDen corootsG2) = [1, 7, 14] ∧
    (∀ a : Fin 2 → ℕ, repDim .g2 (weightG2 (List.ofFn a)) ≤ 14 ↔ List.ofFn a ∈ expected) ∧ (∀ ds ∈ expected, IsReductiveAnomalyFree ⟨[.g2], 0⟩ [⟨![weightG2 ds], Fin.elim0⟩]) := by
  intro expected; have heq : enumerateG2WeightsUpToDim 14 = expected := by decide
  exact ⟨heq, by decide, fun a => by have h := (mem_enumerateG2WeightsUpToDim_iff 14 a).symm; rwa [heq] at h, fun _ _ => isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _⟩
theorem f4_discover_dim_le_fiftytwo :
    let expected : List (List ℕ) := [[0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]
    enumerateF4WeightsUpToDim 52 = expected ∧ expected.map (fun ds => corootDimNum corootsF4 ds / corootDimDen corootsF4) = [1, 52, 26] ∧
    (∀ a : Fin 4 → ℕ, repDim .f4 (weightF4 (List.ofFn a)) ≤ 52 ↔ List.ofFn a ∈ expected) ∧ (∀ ds ∈ expected, IsReductiveAnomalyFree ⟨[.f4], 0⟩ [⟨![weightF4 ds], Fin.elim0⟩]) := by
  intro expected; have heq : enumerateF4WeightsUpToDim 52 = expected := by decide
  exact ⟨heq, by decide, fun a => by have h := (mem_enumerateF4WeightsUpToDim_iff 52 a).symm; rwa [heq] at h, fun _ _ => isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _⟩
theorem e6_discover_dim_le_seventyeight :
    let expected : List (List ℕ) := [[0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]
    enumerateE6WeightsUpToDim 78 = expected ∧ expected.map (fun ds => corootDimNum corootsE6 ds / corootDimDen corootsE6) = [1, 27, 78, 27] ∧
    (∀ a : Fin 6 → ℕ, repDim .e6 (weightE6 (List.ofFn a)) ≤ 78 ↔ List.ofFn a ∈ expected) ∧ (∀ ds ∈ expected, IsReductiveAnomalyFree ⟨[.e6], 0⟩ [⟨![weightE6 ds], Fin.elim0⟩]) := by
  intro expected; have heq : enumerateE6WeightsUpToDim 78 = expected := by decide +kernel
  exact ⟨heq, by decide +kernel, fun a => by have h := (mem_enumerateE6WeightsUpToDim_iff 78 a).symm; rwa [heq] at h, fun _ _ => isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _⟩
theorem e7_discover_dim_le_133 :
    let expected : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1]]
    enumerateE7WeightsUpToDim 133 = expected ∧ expected.map (fun ds => corootDimNum corootsE7 ds / corootDimDen corootsE7) = [1, 56, 133] ∧
    (∀ a : Fin 7 → ℕ, repDim .e7 (weightE7 (List.ofFn a)) ≤ 133 ↔ List.ofFn a ∈ expected) ∧ (∀ ds ∈ expected, IsReductiveAnomalyFree ⟨[.e7], 0⟩ [⟨![weightE7 ds], Fin.elim0⟩]) := by
  intro expected; have heq : enumerateE7WeightsUpToDim 133 = expected := by decide +kernel
  exact ⟨heq, by decide +kernel, fun a => by have h := (mem_enumerateE7WeightsUpToDim_iff 133 a).symm; rwa [heq] at h, fun _ _ => isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _⟩
theorem e8_discover_dim_le_248 :
    let expected : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0]]
    enumerateE8WeightsUpToDim 248 = expected ∧ expected.map (fun ds => corootDimNum corootsE8 ds / corootDimDen corootsE8) = [1, 248] ∧
    (∀ a : Fin 8 → ℕ, repDim .e8 (weightE8 (List.ofFn a)) ≤ 248 ↔ List.ofFn a ∈ expected) ∧ (∀ ds ∈ expected, IsReductiveAnomalyFree ⟨[.e8], 0⟩ [⟨![weightE8 ds], Fin.elim0⟩]) := by
  intro expected; have heq : enumerateE8WeightsUpToDim 248 = expected := by decide +kernel
  exact ⟨heq, by decide +kernel, fun a => by have h := (mem_enumerateE8WeightsUpToDim_iff 248 a).symm; rwa [heq] at h, fun _ _ => isReductiveAnomalyFree_single_safe (fun _ _ h => by cases h) rfl _⟩
end EverythingIsALie.Gauge.ClassicalBoundedEnumerator
