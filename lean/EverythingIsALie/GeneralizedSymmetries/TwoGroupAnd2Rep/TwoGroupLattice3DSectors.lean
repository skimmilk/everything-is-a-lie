/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.TwoGroupLattice3DCohomology

/-!
# 3+1D Discrete 2-Group Lattice Gauge Theory on `T³`: Exact Topological Sector Space `Sector2G c`

Constructs the finite unobstructed ground-state sector space for the 3+1D discrete abelian 2-group
`(G = ℤ₂³, A = ℤ₂, β_c)` lattice gauge theory on `T³`:

1. **Shift Subspace & Coset Space:** For each holonomy matrix `H : HolMat = (ℤ₂³)³`, defines the
   global 0-form gauge-shift subspace `W(c, H) = span { c • (H₁ × H₂), c • (H₀ × H₂), c • (H₀ × H₁) }`
   inside `H²(T³; ℤ₂) ≃ ℤ₂³`, its coset equivalence `cosetSetoid c H`, and the sigma type of
   unobstructed sectors `Sector2G c = Σ H : {H // c * detMat H = 0}, Quotient (cosetSetoid c H.1)`.
2. **Canonical Representative Equivalence & Exact Cardinality:** Constructs `sector2GEquivCanon c`
   identifying each coset with its unique lexicographically minimal representative, equips
   `Sector2G c` with a `Fintype` instance, and proves:
   - `card_sector2G_zero : Fintype.card (Sector2G 0) = 4096` (untwisted `8³ · 2³`);
   - `card_sector2G_one  : Fintype.card (Sector2G 1) = 1576` (Postnikov-twisted
     `1·8 + 49·8 + 294·4 + 168·0`, from rank-0, rank-1, rank-2, and obstructed rank-3 holonomies).
-/

namespace EverythingIsALie.GeneralizedSymmetries.HigherTwoGroup4D

/-- Subspace `W(c, H) = span { c • (H₁ × H₂), c • (H₀ × H₂), c • (H₀ × H₁) } ⊆ ℤ₂³`. -/
def inShiftSubspace (c : ZMod 2) (H : HolMat) (w : Vec3) : Prop :=
  ∃ a₀ a₁ a₂ : ZMod 2, w = a₀ • shiftVec c H 0 + a₁ • shiftVec c H 1 + a₂ • shiftVec c H 2

instance (c : ZMod 2) (H : HolMat) (w : Vec3) : Decidable (inShiftSubspace c H w) := by
  unfold inShiftSubspace; infer_instance

/-- Coset equivalence on `H²(T³; ℤ₂) ≃ ℤ₂³` modulo `W(c, H)`. -/
def cosetSetoid (c : ZMod 2) (H : HolMat) : Setoid Vec3 where
  r m₁ m₂ := inShiftSubspace c H (m₁ + m₂)
  iseqv :=
    { refl := fun m => ⟨0, 0, 0, by rcases m with ⟨a, b, d⟩; simp [Prod.mk_add_mk, z2_add_self]⟩
      symm := fun h => by rwa [add_comm]
      trans := fun {x y z} ⟨a₀, a₁, a₂, h1⟩ ⟨b₀, b₁, b₂, h2⟩ =>
        ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, by
          have heq : x + z = (x + y) + (y + z) := by
            rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩; rcases z with ⟨z1, z2, z3⟩
            refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring_nf <;> simp [z2_two]
          rw [heq, h1, h2]; simp only [add_smul]; abel⟩ }

/-- Unobstructed 2-group ground-state sectors: pairs `(H, [m])` with `c * detMat H = 0`. -/
abbrev Sector2G (c : ZMod 2) := Σ H : {H : HolMat // c * detMat H = 0}, Quotient (cosetSetoid c H.1)

private def vec3Key (m : Vec3) : ℕ := m.1.val + 2 * m.2.1.val + 4 * m.2.2.val

def isCanonRep (c : ZMod 2) (H : HolMat) (m : Vec3) : Prop :=
  ∀ w : Vec3, inShiftSubspace c H w → vec3Key m ≤ vec3Key (m + w)

instance (c : ZMod 2) (H : HolMat) (m : Vec3) : Decidable (isCanonRep c H m) := by
  unfold isCanonRep; infer_instance

private lemma vec3_add_self (x : Vec3) : x + x = 0 := by
  rcases x with ⟨a, b, d⟩; simp [Prod.mk_add_mk, z2_add_self]

private lemma vec3_add_self_left (u v : Vec3) : u + (u + v) = v := by
  rw [← add_assoc, vec3_add_self, zero_add]

private lemma vec3Key_inj {u v : Vec3} (h : vec3Key u = vec3Key v) : u = v := by
  have hall : ∀ (u0 u1 u2 v0 v1 v2 : ZMod 2),
      vec3Key (u0, u1, u2) = vec3Key (v0, v1, v2) → (u0, u1, u2) = (v0, v1, v2) := by decide
  rcases u with ⟨u0, u1, u2⟩; rcases v with ⟨v0, v1, v2⟩
  exact hall u0 u1 u2 v0 v1 v2 h

/-- Explicit bijection between `Sector2G c` and canonical coset representatives `(H, m)`. -/
noncomputable def sector2GEquivCanon (c : ZMod 2) :
    Sector2G c ≃ {p : HolMat × Vec3 // c * detMat p.1 = 0 ∧ isCanonRep c p.1 p.2} := by
  classical
  have hex : ∀ (H : HolMat) (m : Vec3), ∃! r : Vec3, inShiftSubspace c H (m + r) ∧ isCanonRep c H r := fun H m => by
    let S : Finset Vec3 := Finset.univ.filter fun r => inShiftSubspace c H (m + r)
    obtain ⟨r, hrS, hrmin⟩ := Finset.exists_min_image S vec3Key ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, (cosetSetoid c H).refl m⟩⟩
    have hrm : inShiftSubspace c H (m + r) := (Finset.mem_filter.mp hrS).2
    refine ⟨r, ⟨hrm, fun w ⟨b₀, b₁, b₂, hw⟩ => hrmin (r + w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rcases hrm with ⟨a₀, a₁, a₂, hmr⟩; exact ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, by rw [← add_assoc, hmr, hw]; simp only [add_smul]; abel⟩⟩)⟩,
      fun r' ⟨hr'm, hr'min⟩ => ?_⟩
    have h1 : vec3Key r ≤ vec3Key r' := hrmin r' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'm⟩)
    have hrr' : inShiftSubspace c H (r' + r) := (cosetSetoid c H).trans ((cosetSetoid c H).symm hr'm) hrm
    have h2 : vec3Key r' ≤ vec3Key r := by have h := hr'min (r' + r) hrr'; rwa [vec3_add_self_left] at h
    exact vec3Key_inj (le_antisymm h2 h1)
  let pick : ∀ H, Quotient (cosetSetoid c H) → {r : Vec3 // isCanonRep c H r} :=
    fun H => Quotient.lift (fun m => ⟨(hex H m).choose, (hex H m).choose_spec.1.2⟩) fun m₁ m₂ h12 => Subtype.ext <|
      (hex H m₂).choose_spec.2 _ ⟨(cosetSetoid c H).trans ((cosetSetoid c H).symm h12) (hex H m₁).choose_spec.1.1, (hex H m₁).choose_spec.1.2⟩
  exact
    { toFun := fun ⟨⟨H, hH⟩, q⟩ => ⟨(H, (pick H q).1), ⟨hH, (pick H q).2⟩⟩
      invFun := fun ⟨⟨H, m⟩, ⟨hH, _⟩⟩ => ⟨⟨H, hH⟩, Quotient.mk (cosetSetoid c H) m⟩
      left_inv := fun ⟨⟨H, hH⟩, q⟩ => Quotient.inductionOn q fun m => by
        dsimp only; refine Sigma.ext (Subtype.ext rfl) ?_; simp only [heq_eq_eq]
        exact Quotient.sound ((cosetSetoid c H).symm (hex H m).choose_spec.1.1)
      right_inv := fun ⟨⟨H, m⟩, ⟨hH, hm⟩⟩ => Subtype.ext (Prod.ext rfl ((hex H m).choose_spec.2 m ⟨(cosetSetoid c H).refl m, hm⟩).symm) }

noncomputable instance instFintypeSector2G (c : ZMod 2) : Fintype (Sector2G c) :=
  Fintype.ofEquiv _ (sector2GEquivCanon c).symm

private def sectorCountFor (c : ZMod 2) (H : HolMat) : ℕ :=
  if c * detMat H = 0 then (Finset.univ.filter fun m : Vec3 => isCanonRep c H m).card else 0

lemma card_sector2G_eq_sum (c : ZMod 2) : Fintype.card (Sector2G c) = ∑ H : HolMat, sectorCountFor c H := by
  rw [Fintype.card_congr (sector2GEquivCanon c), Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  unfold sectorCountFor; by_cases hH : c * detMat H = 0
  · rw [if_pos hH, Finset.card_filter]; exact Finset.sum_congr rfl fun m _ => by simp [hH]
  · rw [if_neg hH]; exact Finset.sum_eq_zero fun m _ => by simp [hH]

private lemma cross_cross_eq_det (a b d : Vec3) :
    crossVec (crossVec a b) (crossVec a d) = detMat (a, b, d) • a := by
  rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases d with ⟨d0, d1, d2⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [crossVec, detMat, Prod.smul_mk, smul_eq_mul] <;> ring_nf <;> simp [z2_two]

private lemma crossVec_symm (a b : Vec3) : crossVec a b = crossVec b a := by
  rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [crossVec] <;> ring

private lemma cross_eq_zero_imp_eq (p q : Vec3) (hp : p ≠ 0) (hq : q ≠ 0) (h : crossVec p q = 0) : p = q := by
  have hall : ∀ (p0 p1 p2 q0 q1 q2 : ZMod 2), (p0, p1, p2) ≠ (0, 0, 0) → (q0, q1, q2) ≠ (0, 0, 0) →
      crossVec (p0, p1, p2) (q0, q1, q2) = (0, 0, 0) → (p0, p1, p2) = (q0, q1, q2) := by decide
  rcases p with ⟨p0, p1, p2⟩; rcases q with ⟨q0, q1, q2⟩
  exact hall p0 p1 p2 q0 q1 q2 hp hq h

private lemma card_canonRep_of_nz (n : Vec3) (hn : n ≠ 0) :
    (Finset.univ.filter fun m : Vec3 => vec3Key m ≤ vec3Key (m + n)).card = 4 := by
  have hall : ∀ (n0 n1 n2 : ZMod 2), (n0, n1, n2) ≠ (0, 0, 0) →
      (Finset.univ.filter fun m : Vec3 => vec3Key m ≤ vec3Key (m + (n0, n1, n2))).card = 4 := by decide
  rcases n with ⟨n0, n1, n2⟩; exact hall n0 n1 n2 hn

private def fastCount1 (H : HolMat) : ℕ :=
  if detMat H = 0 then
    if shiftVec 1 H 0 = 0 ∧ shiftVec 1 H 1 = 0 ∧ shiftVec 1 H 2 = 0 then 8 else 4
  else 0

private lemma sectorCountFor_zero (H : HolMat) : sectorCountFor 0 H = 8 := by
  unfold sectorCountFor; rw [zero_mul, if_pos rfl]
  have hall : ∀ m : Vec3, isCanonRep 0 H m := fun m w ⟨a0, a1, a2, hw⟩ => by
    have hw0 : w = 0 := by rw [hw]; simp [shiftVec]
    rw [hw0, add_zero]
  rw [Finset.filter_true_of_mem fun m _ => hall m]; decide

private lemma sectorCountFor_one (H : HolMat) : sectorCountFor 1 H = fastCount1 H := by
  unfold sectorCountFor fastCount1; rw [one_mul]
  by_cases hd : detMat H = 0
  · rw [if_pos hd, if_pos hd]
    by_cases h0 : shiftVec 1 H 0 = 0 ∧ shiftVec 1 H 1 = 0 ∧ shiftVec 1 H 2 = 0
    · rw [if_pos h0]
      have hall : ∀ m : Vec3, isCanonRep 1 H m := fun m w ⟨a0, a1, a2, hw⟩ => by
        rw [hw, h0.1, h0.2.1, h0.2.2]; simp
      rw [Finset.filter_true_of_mem fun m _ => hall m]; decide
    · rw [if_neg h0]
      rcases H with ⟨u, v, w⟩
      have hc01 : crossVec (crossVec v w) (crossVec u w) = 0 := by
        have h := cross_cross_eq_det w v u
        have hd' : detMat (w, v, u) = detMat (u, v, w) := by
          rcases u with ⟨u0, u1, u2⟩; rcases v with ⟨v0, v1, v2⟩; rcases w with ⟨w0, w1, w2⟩
          simp only [detMat]; ring
        rw [crossVec_symm w v, crossVec_symm w u, hd', hd, zero_smul] at h; exact h
      have hc02 : crossVec (crossVec v w) (crossVec u v) = 0 := by
        have h := cross_cross_eq_det v w u
        have hd' : detMat (v, w, u) = detMat (u, v, w) := by
          rcases u with ⟨u0, u1, u2⟩; rcases v with ⟨v0, v1, v2⟩; rcases w with ⟨w0, w1, w2⟩
          simp only [detMat]; ring
        rw [crossVec_symm v u, hd', hd, zero_smul] at h; exact h
      have hc12 : crossVec (crossVec u w) (crossVec u v) = 0 := by
        have h := cross_cross_eq_det u w v
        have hd' : detMat (u, w, v) = detMat (u, v, w) := by
          rcases u with ⟨u0, u1, u2⟩; rcases v with ⟨v0, v1, v2⟩; rcases w with ⟨w0, w1, w2⟩
          simp only [detMat]; ring
        rw [hd', hd, zero_smul] at h; exact h
      have hex : ∃ n : Vec3, n ≠ 0 ∧ ∀ t : Vec3, inShiftSubspace 1 (u, v, w) t ↔ t = 0 ∨ t = n := by
        have hcol : ∀ i j : Fin 3, shiftVec 1 (u, v, w) i ≠ 0 → shiftVec 1 (u, v, w) j ≠ 0 →
            shiftVec 1 (u, v, w) i = shiftVec 1 (u, v, w) j := fun i j hi hj => by
          match i, j with
          | 0, 0 | 1, 1 | 2, 2 => rfl
          | 0, 1 => simp only [shiftVec, one_smul] at hi hj ⊢; exact cross_eq_zero_imp_eq _ _ hi hj hc01
          | 1, 0 => simp only [shiftVec, one_smul] at hi hj ⊢; exact (cross_eq_zero_imp_eq _ _ hj hi hc01).symm
          | 0, 2 => simp only [shiftVec, one_smul] at hi hj ⊢; exact cross_eq_zero_imp_eq _ _ hi hj hc02
          | 2, 0 => simp only [shiftVec, one_smul] at hi hj ⊢; exact (cross_eq_zero_imp_eq _ _ hj hi hc02).symm
          | 1, 2 => simp only [shiftVec, one_smul] at hi hj ⊢; exact cross_eq_zero_imp_eq _ _ hi hj hc12
          | 2, 1 => simp only [shiftVec, one_smul] at hi hj ⊢; exact (cross_eq_zero_imp_eq _ _ hj hi hc12).symm
        have hnz : ∃ k : Fin 3, shiftVec 1 (u, v, w) k ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 ⟨hall 0, hall 1, hall 2⟩
        rcases hnz with ⟨k, hk⟩
        refine ⟨shiftVec 1 (u, v, w) k, hk, fun t => ⟨?_, ?_⟩⟩
        · rintro ⟨a0, a1, a2, rfl⟩
          have hterm : ∀ i : Fin 3, ∀ a : ZMod 2, a • shiftVec 1 (u, v, w) i = 0 ∨ a • shiftVec 1 (u, v, w) i = shiftVec 1 (u, v, w) k :=
            fun i a => by
              rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl
              · left; simp
              · by_cases hi : shiftVec 1 (u, v, w) i = 0
                · left; simp [hi]
                · right; simp [hcol i k hi hk]
          rcases hterm 0 a0 with h0' | h0' <;> rcases hterm 1 a1 with h1' | h1' <;> rcases hterm 2 a2 with h2' | h2'
          all_goals rw [h0', h1', h2']
          all_goals first | (left; simp [vec3_add_self]; done) | (right; simp [vec3_add_self])
        · rintro (rfl | rfl)
          · exact ⟨0, 0, 0, by simp⟩
          · match k with
            | 0 => exact ⟨1, 0, 0, by simp⟩
            | 1 => exact ⟨0, 1, 0, by simp⟩
            | 2 => exact ⟨0, 0, 1, by simp⟩
      rcases hex with ⟨n, hn, hiff⟩
      have hfilt : (Finset.univ.filter fun m : Vec3 => isCanonRep 1 (u, v, w) m) =
          Finset.univ.filter fun m : Vec3 => vec3Key m ≤ vec3Key (m + n) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCanonRep, hiff]
        exact ⟨fun h => h n (Or.inr rfl), fun h t ht => by rcases ht with rfl | rfl; simp; exact h⟩
      rw [hfilt, card_canonRep_of_nz n hn]
  · rw [if_neg hd, if_neg hd]

private lemma sum_fastCount1_u (u : Vec3) :
    (∑ v : Vec3, ∑ w : Vec3, fastCount1 (u, v, w)) = if u = 0 then 344 else 176 := by
  revert u; decide

/-- **Untwisted Sector Count (`β = 0`):** `|Sector2G 0| = 4096 = 8³ · 2³`. -/
theorem card_sector2G_zero : Fintype.card (Sector2G 0) = 4096 := by
  rw [card_sector2G_eq_sum]; simp [sectorCountFor_zero]

/-- **Postnikov-Twisted Sector Count (`β = β_III`):**
`|Sector2G 1| = 1576 = 1·8 + 49·8 + 294·4 + 168·0`. -/
theorem card_sector2G_one : Fintype.card (Sector2G 1) = 1576 := by
  rw [card_sector2G_eq_sum]
  calc ∑ H : HolMat, sectorCountFor 1 H = ∑ H : HolMat, fastCount1 H := Finset.sum_congr rfl fun H _ => sectorCountFor_one H
    _ = ∑ u : Vec3, ∑ v : Vec3, ∑ w : Vec3, fastCount1 (u, v, w) := by
        rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun u _ => Fintype.sum_prod_type _
    _ = ∑ u : Vec3, (if u = 0 then 344 else 176) := Finset.sum_congr rfl fun u _ => sum_fastCount1_u u
    _ = 1576 := by decide

end EverythingIsALie.GeneralizedSymmetries.HigherTwoGroup4D
