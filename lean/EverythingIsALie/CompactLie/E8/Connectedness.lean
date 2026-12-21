/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.ComplexRootSystem

/-!
# Self-Centralization of `T⁸` and Unconditional Connectedness of `CompactE8`

Builds on `E8ComplexRootSystem` and the `CompactE8` adjoint-group / Cartan-conjugacy library to
establish:
1. `compactE8_centralizer_cartan_eq_torus`: every `h ∈ CompactE8` fixing `t₈` pointwise lies in
   `e8TorusRaw` (proved by height induction on the 120 positive roots).
2. **`compactE8_isConnected`**: unconditional connectedness `IsConnected (Set.univ : Set CompactE8)`
   and `PreconnectedSpace CompactE8`.
-/

namespace EverythingIsALie.CompactLie.E8Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.Lie.E8AdjointRepBridge
open EverythingIsALie.CompactLie.E8 EverythingIsALie.CompactLie.E8Chars
open EverythingIsALie.CompactLie.E8Group hiding E8C
noncomputable section

/-! ### 1. Self-Centralization of `T⁸` and Unconditional Connectedness of `CompactE8` -/

private lemma sq_dotProduct_eq_iff' {a b : Fin 8 → ℝ}
    (h : ∀ φ : Fin 8 → ℝ, (dotProduct a φ) ^ 2 = (dotProduct b φ) ^ 2) : a = b ∨ a = -b := by
  have hprod (φ : Fin 8 → ℝ) : dotProduct (a - b) φ = 0 ∨ dotProduct (a + b) φ = 0 :=
    mul_eq_zero.mp (by rw [sub_dotProduct, add_dotProduct]; linarith [h φ])
  by_contra hne; push Not at hne
  have hpos (v : Fin 8 → ℝ) (hv : v ≠ 0) : dotProduct v v ≠ 0 := fun h0 => hv <| funext fun i =>
    mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp h0 i (Finset.mem_univ i))
  have hd1 := hpos _ (sub_ne_zero.mpr hne.1)
  have hd2 := hpos _ (fun h0 => hne.2 (eq_neg_of_add_eq_zero_left h0))
  have horth1 := (hprod (a - b)).resolve_left hd1
  have horth2 := (hprod (a + b)).resolve_right hd2
  rcases hprod ((a - b) + (a + b)) with ha | hb
  · rw [dotProduct_add, horth2, add_zero] at ha; exact hd1 ha
  · rw [dotProduct_add, horth1, zero_add] at hb; exact hd2 hb

private lemma posRoot_exists_sep {r s : E8PosRoot} (hrs : s ≠ r) :
    ∃ ψ : Fin 8 → ℝ, (dotProduct (halfVec ℝ s.1.1) ψ) ^ 2 ≠ (dotProduct (halfVec ℝ r.1.1) ψ) ^ 2 := by
  by_contra hall; push Not at hall
  rcases sq_dotProduct_eq_iff' hall with heq | heq
  · exact hrs <| Subtype.ext <| Subtype.ext <| funext fun i => Int.cast_injective (α := ℝ) <| by
      have hi := congrFun heq i; simp only [halfVec] at hi; linarith
  · have hneg : s.1 = negE8Root r.1 := Subtype.ext <| funext fun i => Int.cast_injective (α := ℝ) <| by
      have hi := congrFun heq i; simp only [halfVec, Pi.neg_apply, negE8Root_val, Int.cast_neg] at hi ⊢; linarith
    exact isPosE8Root_not_neg r.2 (hneg ▸ s.2)

private lemma e8Conj_e8Conj (Z : CompactE8Group.E8C) : e8Conj (e8Conj Z) = Z := by ext i <;> simp [e8Conj]
private lemma e8Conj_add (X Y : CompactE8Group.E8C) : e8Conj (X + Y) = e8Conj X + e8Conj Y := by ext i <;> simp [e8Conj, add_comm]
private lemma e8Conj_smul (c : ℂ) (X : CompactE8Group.E8C) : e8Conj (c • X) = star c • e8Conj X := by ext i <;> simp [e8Conj]

private lemma e8C_eq_fromReal_add_I (Z : CompactE8Group.E8C) :
    ∃ x y : Vec248R, Z = e8FromReal x + Complex.I • e8FromReal y := by
  let A : CompactE8Group.E8C := (1 / 2 : ℂ) • (Z + e8Conj Z)
  let B : CompactE8Group.E8C := (-(Complex.I / 2) : ℂ) • (Z - e8Conj Z)
  have hA : e8Conj A = A := by
    simp only [A, e8Conj_smul, e8Conj_add, e8Conj_e8Conj]
    rw [show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp, add_comm]
  have hB : e8Conj B = B := by
    simp only [B, sub_eq_add_neg, e8Conj_smul, e8Conj_add, show e8Conj (-e8Conj Z) = -e8Conj (e8Conj Z) by
      simpa using e8Conj_smul (-1) (e8Conj Z), e8Conj_e8Conj]
    rw [show star (-(Complex.I / 2) : ℂ) = (Complex.I / 2 : ℂ) by simp [neg_div]]
    ext i <;> simp <;> ring
  refine ⟨e8ToReal A, e8ToReal B, ?_⟩
  rw [e8FromReal_e8ToReal_of_conj hA, e8FromReal_e8ToReal_of_conj hB]
  ext i
  · simp only [A, B, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (((Z.1 i) - (e8Conj Z).1 i) / 2) * Complex.I_sq
  · simp only [A, B, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (((Z.2 i) - (e8Conj Z).2 i) / 2) * Complex.I_sq

private lemma e8CartanPart_ofCartan (c : Fin 8 → ℝ) : e8CartanPart (e8OfCartan c) = c := e8CartanPart_mk c 0 0
private lemma e8UPart_ofCartan (c : Fin 8 → ℝ) : e8UPart (e8OfCartan c) = 0 := e8UPart_mk c 0 0
private lemma e8VPart_ofCartan (c : Fin 8 → ℝ) : e8VPart (e8OfCartan c) = 0 := e8VPart_mk c 0 0
private lemma e8CartanPart_basisU (r : E8PosRoot) : e8CartanPart (e8BasisU r) = 0 := e8CartanPart_mk 0 (Pi.single r 1) 0
private lemma e8UPart_basisU (r : E8PosRoot) : e8UPart (e8BasisU r) = Pi.single r 1 := e8UPart_mk 0 (Pi.single r 1) 0
private lemma e8VPart_basisU (r : E8PosRoot) : e8VPart (e8BasisU r) = 0 := e8VPart_mk 0 (Pi.single r 1) 0
private lemma e8CartanPart_basisV (r : E8PosRoot) : e8CartanPart (e8BasisV r) = 0 := e8CartanPart_mk 0 0 (Pi.single r 1)
private lemma e8UPart_basisV (r : E8PosRoot) : e8UPart (e8BasisV r) = 0 := e8UPart_mk 0 0 (Pi.single r 1)
private lemma e8VPart_basisV (r : E8PosRoot) : e8VPart (e8BasisV r) = Pi.single r 1 := e8VPart_mk 0 0 (Pi.single r 1)

/-- **Self-Centralization of `T⁸ ⊂ CompactE8`:** any `h ∈ CompactE8` fixing `t₈` pointwise
is an element of the maximal torus `e8TorusRaw`. -/
theorem compactE8_centralizer_cartan_eq_torus (h : CompactE8)
    (hfix : ∀ ψ : Fin 8 → ℝ, h.1.1 *ᵥ e8OfCartan ψ = e8OfCartan ψ) :
    ∃ φ : Fin 8 → ℝ, h = e8TorusRaw φ := by
  let c : E8PosRoot → ℝ := fun r => e8UPart (h.1.1 *ᵥ e8BasisU r) r
  let s : E8PosRoot → ℝ := fun r => e8VPart (h.1.1 *ᵥ e8BasisU r) r
  have hUV (r : E8PosRoot) :
      h.1.1 *ᵥ e8BasisU r = c r • e8BasisU r + s r • e8BasisV r ∧
      h.1.1 *ᵥ e8BasisV r = -(s r) • e8BasisU r + c r • e8BasisV r ∧
      c r ^ 2 + s r ^ 2 = 1 := by
    let u' := h.1.1 *ᵥ e8BasisU r; let v' := h.1.1 *ᵥ e8BasisV r
    have hbrU (ψ : Fin 8 → ℝ) : e8Bracket (e8OfCartan ψ) u' = (dotProduct (halfVec ℝ r.1.1) ψ) • v' := by
      rw [← hfix ψ, h.2, e8Bracket_cartan_U, Matrix.mulVec_smul]
    have hbrV (ψ : Fin 8 → ℝ) : e8Bracket (e8OfCartan ψ) v' = -(dotProduct (halfVec ℝ r.1.1) ψ) • u' := by
      rw [← hfix ψ, h.2, e8Bracket_cartan_V, Matrix.mulVec_smul]
    have hbr2 (ψ : Fin 8 → ℝ) : e8Bracket (e8OfCartan ψ) (e8Bracket (e8OfCartan ψ) u') =
        -((dotProduct (halfVec ℝ r.1.1) ψ) ^ 2) • u' := by
      rw [hbrU ψ, e8Bracket_smul_right, hbrV ψ, smul_smul]; congr 1; ring
    have hbr2R (ψ : Fin 8 → ℝ) : e8Bracket (e8OfCartan ψ) (e8Bracket (e8OfCartan ψ) u') =
        e8MkVec 0 (fun t => -((dotProduct (halfVec ℝ t.1.1) ψ) ^ 2) * e8UPart u' t)
          (fun t => -((dotProduct (halfVec ℝ t.1.1) ψ) ^ 2) * e8VPart u' t) := by
      rw [e8Bracket_ofCartan, e8Bracket_ofCartan]; apply e8Vec_ext <;> funext t <;> simp <;> ring
    have huC : e8CartanPart u' = 0 := funext fun k => by
      have heq := congrFun (congrArg e8CartanPart ((hbr2 e8RhoVec).symm.trans (hbr2R e8RhoVec))) k
      simp only [e8CartanPart_mk, Pi.zero_apply, show ∀ (a : ℝ) (x : Vec248R), e8CartanPart (a • x) k = a * e8CartanPart x k from fun _ _ => rfl] at heq
      have hne : -((dotProduct (halfVec ℝ r.1.1) e8RhoVec) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt (e8RhoVec_posRoot_pos r)))
      exact (mul_eq_zero.mp heq).resolve_left hne
    have huU (t : E8PosRoot) (htr : t ≠ r) : e8UPart u' t = 0 := by
      obtain ⟨ψ, hψ⟩ := posRoot_exists_sep htr
      have heq := congrFun (congrArg e8UPart ((hbr2 ψ).symm.trans (hbr2R ψ))) t
      simp only [e8UPart_mk, show ∀ (a : ℝ) (x : Vec248R), e8UPart (a • x) t = a * e8UPart x t from fun _ _ => rfl] at heq
      have hfac : ((dotProduct (halfVec ℝ t.1.1) ψ) ^ 2 - (dotProduct (halfVec ℝ r.1.1) ψ) ^ 2) * e8UPart u' t = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hψ)
    have huV (t : E8PosRoot) (htr : t ≠ r) : e8VPart u' t = 0 := by
      obtain ⟨ψ, hψ⟩ := posRoot_exists_sep htr
      have heq := congrFun (congrArg e8VPart ((hbr2 ψ).symm.trans (hbr2R ψ))) t
      simp only [e8VPart_mk, show ∀ (a : ℝ) (x : Vec248R), e8VPart (a • x) t = a * e8VPart x t from fun _ _ => rfl] at heq
      have hfac : ((dotProduct (halfVec ℝ t.1.1) ψ) ^ 2 - (dotProduct (halfVec ℝ r.1.1) ψ) ^ 2) * e8VPart u' t = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hψ)
    have hC_lin (a b : ℝ) (x y : Vec248R) (k : Fin 8) : e8CartanPart (a • x + b • y) k = a * e8CartanPart x k + b * e8CartanPart y k := rfl
    have hU_lin (a b : ℝ) (x y : Vec248R) (t : E8PosRoot) : e8UPart (a • x + b • y) t = a * e8UPart x t + b * e8UPart y t := rfl
    have hV_lin (a b : ℝ) (x y : Vec248R) (t : E8PosRoot) : e8VPart (a • x + b • y) t = a * e8VPart x t + b * e8VPart y t := rfl
    have hu_eq : u' = c r • e8BasisU r + s r • e8BasisV r := e8Vec_ext
      (funext fun k => by rw [huC, hC_lin, e8CartanPart_basisU, e8CartanPart_basisV]; simp)
      (funext fun t => by
        rw [hU_lin, e8UPart_basisU, e8UPart_basisV]
        by_cases htr : t = r
        · subst htr; simp [c, u']
        · rw [huU t htr]; simp [htr])
      (funext fun t => by
        rw [hV_lin, e8VPart_basisU, e8VPart_basisV]
        by_cases htr : t = r
        · subst htr; simp [s, u']
        · rw [huV t htr]; simp [htr])
    have hv_eq : v' = -(s r) • e8BasisU r + c r • e8BasisV r := by
      have h1 := hbrU e8RhoVec; rw [hu_eq, e8Bracket_add_right, e8Bracket_smul_right, e8Bracket_smul_right,
        e8Bracket_cartan_U, e8Bracket_cartan_V, smul_smul, smul_smul] at h1
      have hpos := ne_of_gt (e8RhoVec_posRoot_pos r)
      have h2 : (dotProduct (halfVec ℝ r.1.1) e8RhoVec) • (-(s r) • e8BasisU r + c r • e8BasisV r) =
          (dotProduct (halfVec ℝ r.1.1) e8RhoVec) • v' := by
        rw [← h1, smul_add, smul_smul, smul_smul]; ext idx; simp; ring
      exact smul_right_injective Vec248R hpos h2.symm
    have hnorm : c r ^ 2 + s r ^ 2 = 1 := by
      have hd : dotProduct u' u' = dotProduct (e8BasisU r) (e8BasisU r) := orth_dot h.1 _ _
      rw [dotProduct_eq_e8Parts, dotProduct_eq_e8Parts, huC, hu_eq] at hd
      simp only [hU_lin, hV_lin, e8CartanPart_basisU, e8UPart_basisU, e8UPart_basisV, e8VPart_basisU,
        e8VPart_basisV, Pi.zero_apply, mul_zero, add_zero, zero_add, dotProduct_zero, Pi.single_apply,
        mul_ite, mul_one, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero] at hd
      nlinarith
    exact ⟨hu_eq, hv_eq, hnorm⟩
  let z : E8PosRoot → ℂ := fun r => ⟨c r, s r⟩
  let χ : E8Root → ℂ := fun α => if hp : isPosE8Root α then z ⟨α, hp⟩ else star (z ⟨negE8Root α, isPosE8Root_neg_of_not hp⟩)
  have hmulVec_eq (x : Vec248R) : h.1.1 *ᵥ x = e8MkVec (e8CartanPart x)
      (fun r => c r * e8UPart x r - s r * e8VPart x r)
      (fun r => s r * e8UPart x r + c r * e8VPart x r) := by
    have hx : x = e8OfCartan (e8CartanPart x) + (∑ r : E8PosRoot, e8UPart x r • e8BasisU r) +
        ∑ r : E8PosRoot, e8VPart x r • e8BasisV r := e8Vec_ext
      (funext fun k => by
        simp only [e8CartanPart, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change e8CartanPart x k = e8CartanPart (e8OfCartan (e8CartanPart x)) k +
          (∑ r : E8PosRoot, e8UPart x r * e8CartanPart (e8BasisU r) k) +
          ∑ r : E8PosRoot, e8VPart x r * e8CartanPart (e8BasisV r) k
        simp [e8CartanPart_ofCartan, e8CartanPart_basisU, e8CartanPart_basisV])
      (funext fun t => by
        simp only [e8UPart, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change e8UPart x t = e8UPart (e8OfCartan (e8CartanPart x)) t +
          (∑ r : E8PosRoot, e8UPart x r * e8UPart (e8BasisU r) t) +
          ∑ r : E8PosRoot, e8VPart x r * e8UPart (e8BasisV r) t
        simp [e8UPart_ofCartan, e8UPart_basisU, e8UPart_basisV, Pi.single_apply])
      (funext fun t => by
        simp only [e8VPart, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change e8VPart x t = e8VPart (e8OfCartan (e8CartanPart x)) t +
          (∑ r : E8PosRoot, e8UPart x r * e8VPart (e8BasisU r) t) +
          ∑ r : E8PosRoot, e8VPart x r * e8VPart (e8BasisV r) t
        simp [e8VPart_ofCartan, e8VPart_basisU, e8VPart_basisV, Pi.single_apply])
    conv_lhs => rw [hx]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hfix, Matrix.mulVec_sum, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, fun r => (hUV r).1, fun r => (hUV r).2.1]
    apply e8Vec_ext <;> funext i
    · rw [e8CartanPart_mk]
      simp only [e8CartanPart, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change e8CartanPart (e8OfCartan (e8CartanPart x)) i +
        (∑ r : E8PosRoot, e8UPart x r * (c r * e8CartanPart (e8BasisU r) i + s r * e8CartanPart (e8BasisV r) i)) +
        ∑ r : E8PosRoot, e8VPart x r * (-(s r) * e8CartanPart (e8BasisU r) i + c r * e8CartanPart (e8BasisV r) i) = e8CartanPart x i
      simp [e8CartanPart_ofCartan, e8CartanPart_basisU, e8CartanPart_basisV]
    · rw [e8UPart_mk]
      simp only [e8UPart, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change e8UPart (e8OfCartan (e8CartanPart x)) i +
        (∑ r : E8PosRoot, e8UPart x r * (c r * e8UPart (e8BasisU r) i + s r * e8UPart (e8BasisV r) i)) +
        ∑ r : E8PosRoot, e8VPart x r * (-(s r) * e8UPart (e8BasisU r) i + c r * e8UPart (e8BasisV r) i) =
        c i * e8UPart x i - s i * e8VPart x i
      simp [e8UPart_ofCartan, e8UPart_basisU, e8UPart_basisV, Pi.single_apply]; ring
    · rw [e8VPart_mk]
      simp only [e8VPart, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change e8VPart (e8OfCartan (e8CartanPart x)) i +
        (∑ r : E8PosRoot, e8UPart x r * (c r * e8VPart (e8BasisU r) i + s r * e8VPart (e8BasisV r) i)) +
        ∑ r : E8PosRoot, e8VPart x r * (-(s r) * e8VPart (e8BasisU r) i + c r * e8VPart (e8BasisV r) i) =
        s i * e8UPart x i + c i * e8VPart x i
      simp [e8VPart_ofCartan, e8VPart_basisU, e8VPart_basisV, Pi.single_apply]; ring
  have hfromReal (x : Vec248R) : e8FromReal (h.1.1 *ᵥ x) = ((e8FromReal x).1, fun α => χ α * (e8FromReal x).2 α) := by
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (Real.sqrt 2 : ℝ) ≠ 0)
    rw [hmulVec_eq]; ext i
    · simp [e8FromReal]
    · by_cases hp : isPosE8Root i
      · simp only [e8FromReal, e8UPart_mk, e8VPart_mk, χ, dif_pos hp]
        field_simp [hne]; apply Complex.ext <;> simp [z]; ring
      · simp only [e8FromReal, e8UPart_mk, e8VPart_mk, χ, dif_neg hp]
        field_simp [hne]; apply Complex.ext <;> simp [z]; ring
  let a : Fin 8 → ℝ := fun k => (z (e8SimplePosRoot k)).arg
  let φ : Fin 8 → ℝ := e8AngleFromCartan (e8GramR *ᵥ a)
  have hφ_simple (k : Fin 8) : dotProduct (halfVec ℝ (e8SimpleVec k)) φ = a k := by
    have h1 : e8SimpleRootPair φ = a := by
      rw [e8SimpleRootPair_angleFromCartan, Matrix.mulVec_mulVec, e8CartanR_mul_e8GramR, Matrix.one_mulVec]
    exact congrFun h1 k
  let h' : CompactE8 := e8TorusRaw (-φ) * h
  let χ' : E8Root → ℂ := fun α => Complex.exp (((dotProduct (halfVec ℝ α.1) (-φ) : ℝ) : ℂ) * Complex.I) * χ α
  have h'_fromReal (x : Vec248R) : e8FromReal (h'.1.1 *ᵥ x) = ((e8FromReal x).1, fun α => χ' α * (e8FromReal x).2 α) := by
    change e8FromReal ((e8TorusRawMat (-φ) * h.1.1) *ᵥ x) = _
    rw [← Matrix.mulVec_mulVec, e8TorusRawMat_mulVec]
    have hT : ∀ y : Vec248R, e8FromReal (e8TorusAct (-φ) y) =
        ((e8FromReal y).1, fun α => Complex.exp (((dotProduct (halfVec ℝ α.1) (-φ) : ℝ) : ℂ) * Complex.I) * (e8FromReal y).2 α) := by
      intro y; have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (Real.sqrt 2 : ℝ) ≠ 0)
      have hexp (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      ext i; · simp [e8FromReal, e8TorusAct]
      · by_cases hp : isPosE8Root i
        · simp only [e8FromReal, e8TorusAct, e8UPart_mk, e8VPart_mk, dif_pos hp, hexp]
          field_simp [hne]; apply Complex.ext <;> simp; ring
        · simp only [e8FromReal, e8TorusAct, e8UPart_mk, e8VPart_mk, dif_neg hp]
          rw [show dotProduct (halfVec ℝ i.1) (-φ) = -dotProduct (halfVec ℝ (negE8Root i).1) (-φ) by
            simp [dotProduct, halfVec, neg_div, Finset.sum_neg_distrib], hexp, Real.cos_neg, Real.sin_neg]
          field_simp [hne]; apply Complex.ext <;> simp; ring
    rw [hT, hfromReal]; ext i; · rfl
    · simp only [χ', mul_assoc]
  have hχ'_neg (α : E8Root) : χ' (negE8Root α) = star (χ' α) := by
    simp only [χ', star_mul']
    congr 1
    · rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        show dotProduct (halfVec ℝ (negE8Root α).1) (-φ) = -dotProduct (halfVec ℝ α.1) (-φ) by
          simp [dotProduct, halfVec, neg_div, Finset.sum_neg_distrib], Complex.ofReal_neg]; ring_nf
    · simp only [χ]; by_cases hp : isPosE8Root α
      · rw [dif_pos hp, dif_neg (isPosE8Root_not_neg hp)]; simp
      · rw [dif_neg hp, dif_pos (isPosE8Root_neg_of_not hp)]; simp
  have hχ'_simple (k : Fin 8) : χ' (e8SimplePosRoot k).1 = 1 := by
    have hnorm1 : ‖z (e8SimplePosRoot k)‖ = 1 := by
      have hsq : ‖z (e8SimplePosRoot k)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simpa [z, sq] using (hUV (e8SimplePosRoot k)).2.2
      nlinarith [norm_nonneg (z (e8SimplePosRoot k))]
    have hz_eq : Complex.exp ((a k : ℂ) * Complex.I) = z (e8SimplePosRoot k) := by
      simpa [a, hnorm1] using Complex.norm_mul_exp_arg_mul_I (z (e8SimplePosRoot k))
    have hdot : dotProduct (halfVec ℝ (e8SimplePosRoot k).1.1) (-φ) = -a k := by
      rw [dotProduct_neg, show (e8SimplePosRoot k).1.1 = e8SimpleVec k from rfl, hφ_simple k]
    simp only [χ', hdot, χ, dif_pos (e8SimplePosRoot k).2, ← hz_eq, ← Complex.exp_add, Complex.ofReal_neg]
    rw [show (-(a k : ℂ)) * Complex.I + (a k : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
  let h'C : CompactE8Group.E8C → CompactE8Group.E8C := fun Z => (Z.1, fun α => χ' α * Z.2 α)
  have h'C_add (A B : CompactE8Group.E8C) : h'C (A + B) = h'C A + h'C B := by ext i <;> simp [h'C, mul_add]
  have h'C_smul (q : ℂ) (A : CompactE8Group.E8C) : h'C (q • A) = q • h'C A := by ext i <;> simp [h'C]; ring
  have h'C_fromReal (u : Vec248R) : h'C (e8FromReal u) = e8FromReal (h'.1.1 *ᵥ u) := (h'_fromReal u).symm
  have h'C_bracket (A B : CompactE8Group.E8C) : h'C (e8CBracket A B) = e8CBracket (h'C A) (h'C B) := by
    obtain ⟨x₁, y₁, rfl⟩ := e8C_eq_fromReal_add_I A
    obtain ⟨x₂, y₂, rfl⟩ := e8C_eq_fromReal_add_I B
    have hRR (u v : Vec248R) : h'C (e8CBracket (e8FromReal u) (e8FromReal v)) = e8CBracket (h'C (e8FromReal u)) (h'C (e8FromReal v)) := by
      rw [← e8FromReal_e8Bracket, h'C_fromReal, h'C_fromReal, h'C_fromReal, ← h'.2, e8FromReal_e8Bracket]
    simp only [e8CBracket_add_left, e8CBracket_add_right, e8CBracket_smul_left, e8CBracket_smul_right, h'C_add, h'C_smul, hRR]
  have hχ'_mul {α β γ : E8Root} (hsum : γ.1 = α.1 + β.1) : χ' γ = χ' α * χ' β := by
    have hbr : (e8CBracket (e8CE α) (e8CE β)).2 γ = (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ β.1) : ℂ) := by
      simp only [e8CBracket, e8CE, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul, sub_self, zero_add]
      rw [Finset.sum_eq_single α]
      · have hsub : isE8Vec (γ.1 - α.1) := by simpa [hsum] using β.2.1
        rw [dif_pos hsub, Pi.single_eq_same, show (⟨γ.1 - α.1, hsub, trivial⟩ : E8Root) = β from Subtype.ext (by simp [hsum]),
          Pi.single_eq_same, show γ.1 - α.1 = β.1 by simp [hsum]]; ring
      · intro δ _ hδα; split_ifs <;> simp [Pi.single_apply, hδα]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    have hcomp := congrFun (congrArg Prod.snd (h'C_bracket (e8CE α) (e8CE β))) γ
    have hL : (h'C (e8CBracket (e8CE α) (e8CE β))).2 γ = χ' γ * (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ β.1) : ℂ) := by
      simp only [h'C, hbr]
    have ha : h'C (e8CE α) = χ' α • e8CE α := by
      ext i
      · simp [h'C, e8CE]
      · simp only [h'C, e8CE, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hi : i = α <;> simp [hi]
    have hb : h'C (e8CE β) = χ' β • e8CE β := by
      ext i
      · simp [h'C, e8CE]
      · simp only [h'C, e8CE, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hi : i = β <;> simp [hi]
    have hR : (e8CBracket (h'C (e8CE α)) (h'C (e8CE β))).2 γ = (χ' α * χ' β) * (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ β.1) : ℂ) := by
      rw [ha, hb, e8CBracket_smul_left, e8CBracket_smul_right, smul_smul]; simp [hbr]
    rw [hL, hR] at hcomp
    have hne : (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ β.1) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => by
      have hsq := e8EpsZ_sq (e8CoordsZ α.1) (e8CoordsZ β.1); rw [h0, mul_zero] at hsq; norm_num at hsq
    exact mul_right_cancel₀ hne hcomp
  have hχ'_pos : ∀ n : ℕ, ∀ r : E8PosRoot, ∑ k : Fin 8, e8CoordsZ r.1.1 k ≤ n → χ' r.1 = 1 := fun n => by
    induction n with
    | zero =>
      intro r hle
      exfalso; apply e8CoordsZ_ne_zero r.1.2.1; funext k
      have h2 : ∑ j : Fin 8, e8CoordsZ r.1.1 j = 0 := le_antisymm hle (Finset.sum_nonneg fun j _ => r.2 j)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => r.2 j).mp h2 k (Finset.mem_univ k)
    | succ m ih =>
      intro r hle
      by_cases h1 : ∑ k : Fin 8, e8CoordsZ r.1.1 k ≤ 1
      · have hex : ∃ k : Fin 8, e8CoordsZ r.1.1 k = 1 := by
          by_contra hall; push Not at hall
          have h0 (k : Fin 8) : e8CoordsZ r.1.1 k = 0 := by
            have hk1 := r.2 k
            have hk2 : e8CoordsZ r.1.1 k ≤ ∑ j : Fin 8, e8CoordsZ r.1.1 j :=
              Finset.single_le_sum (fun j _ => r.2 j) (Finset.mem_univ k)
            have := hall k; omega
          exact e8CoordsZ_ne_zero r.1.2.1 (funext h0)
        obtain ⟨k, hk⟩ := hex
        have hzero (j : Fin 8) (hjk : j ≠ k) : e8CoordsZ r.1.1 j = 0 := by
          have hs := Finset.add_sum_erase Finset.univ (fun j => e8CoordsZ r.1.1 j) (Finset.mem_univ k)
          have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase k, e8CoordsZ r.1.1 j := Finset.sum_nonneg fun i _ => r.2 i
          have hsum0 : ∑ j ∈ Finset.univ.erase k, e8CoordsZ r.1.1 j = 0 := by omega
          exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => r.2 i).mp hsum0 j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
        have hr_eq : r.1 = (e8SimplePosRoot k).1 := Subtype.ext <| by
          rw [e8_decomp_Z r.1.2.1, Finset.sum_eq_single k (fun j _ hjk => by rw [hzero j hjk, zero_smul]) (fun h => (h (Finset.mem_univ _)).elim), hk, one_smul]; rfl
        rw [hr_eq]; exact hχ'_simple k
      · have hgt : 1 < ∑ k : Fin 8, e8CoordsZ r.1.1 k := by omega
        have hdot_sum : ∑ k : Fin 8, e8CoordsZ r.1.1 k * dotZ (e8SimpleVec k) r.1.1 = 8 := by
          have hd := r.1.2.1.1
          conv_lhs at hd => arg 1; rw [e8_decomp_Z r.1.2.1]
          simp only [dotZ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at hd
          rw [Finset.sum_comm] at hd
          rw [← hd]; refine Finset.sum_congr rfl fun k _ => ?_; rw [dotZ, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        obtain ⟨k, hk_pos⟩ : ∃ k : Fin 8, 0 < dotZ (e8SimpleVec k) r.1.1 := by
          by_contra hall; push Not at hall
          have hle0 : ∑ k : Fin 8, e8CoordsZ r.1.1 k * dotZ (e8SimpleVec k) r.1.1 ≤ 0 :=
            Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (r.2 k) (hall k)
          omega
        have hrd_pos : 0 < rootDot (e8SimplePosRoot k).1 r.1 := by
          have h4 := four_mul_rootDot (e8SimplePosRoot k).1 r.1; change 4 * _ = dotZ (e8SimpleVec k) r.1.1 at h4; omega
        have hsk_coords : e8CoordsZ (e8SimplePosRoot k).1.1 = Pi.single k 1 :=
          e8CoordsZ_unique (e8SimpleVec_isE8Vec k) (by
            change e8SimpleVec k = _; rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]; simp)
        have hrd_ne2 : rootDot (e8SimplePosRoot k).1 r.1 ≠ 2 := fun h2 => by
          have heq := (rootDot_eq_two_iff (e8SimplePosRoot k).1 r.1).mp h2
          have hc : e8CoordsZ r.1.1 = Pi.single k 1 := by rw [← heq]; exact hsk_coords
          rw [hc] at hgt; simp at hgt
        have hrd1 : rootDot (e8SimplePosRoot k).1 r.1 = 1 := by have hb := rootDot_bounds (e8SimplePosRoot k).1 r.1; omega
        have hβ_vec : isE8Vec (r.1.1 - e8SimpleVec k) := by
          have hadd := (isE8Vec_add_iff (negE8Root (e8SimplePosRoot k).1) r.1).mpr (by rw [rootDot_neg_left, hrd1])
          simpa [negE8Root_val, e8SimplePosRoot, sub_eq_add_neg, add_comm] using hadd
        let β : E8Root := ⟨r.1.1 - e8SimpleVec k, hβ_vec, trivial⟩
        have hr_add : r.1.1 = (e8SimplePosRoot k).1.1 + β.1 := by simp [β, e8SimplePosRoot]
        have hcβ : e8CoordsZ β.1 = e8CoordsZ r.1.1 - Pi.single k 1 := by
          have hadd := e8CoordsZ_add (e8SimplePosRoot k).1.2.1 β.2.1 (hr_add ▸ r.1.2.1)
          rw [← hr_add, hsk_coords] at hadd; funext j; have := congrFun hadd j; simp at this ⊢; omega
        have hsum_sub : ∑ j : Fin 8, e8CoordsZ β.1 j = (∑ j : Fin 8, e8CoordsZ r.1.1 j) - 1 := by
          rw [hcβ]; simp [Finset.sum_sub_distrib]
        have hβ_pos : isPosE8Root β := by
          rcases e8CoordsZ_nonneg_or_nonpos β.2.1 with hp | hn
          · exact hp
          · exfalso
            have hsumβ : ∑ j : Fin 8, e8CoordsZ β.1 j ≤ 0 := Finset.sum_nonpos fun j _ => hn j
            omega
        have hhtβ : ∑ j : Fin 8, e8CoordsZ β.1 j ≤ m := by omega
        rw [hχ'_mul hr_add, hχ'_simple k, ih ⟨β, hβ_pos⟩ hhtβ, one_mul]
  have hχ'_all (α : E8Root) : χ' α = 1 := by
    by_cases hp : isPosE8Root α
    · exact hχ'_pos (∑ k : Fin 8, e8CoordsZ α.1 k).toNat ⟨α, hp⟩ (by
        have hnn : 0 ≤ ∑ k : Fin 8, e8CoordsZ α.1 k := Finset.sum_nonneg fun k _ => hp k
        rw [Int.toNat_of_nonneg hnn])
    · rw [← negE8Root_negE8Root α, hχ'_neg, hχ'_pos (∑ k : Fin 8, e8CoordsZ (negE8Root α).1 k).toNat
        ⟨negE8Root α, isPosE8Root_neg_of_not hp⟩ (by
          have hnn : 0 ≤ ∑ k : Fin 8, e8CoordsZ (negE8Root α).1 k := Finset.sum_nonneg fun k _ => isPosE8Root_neg_of_not hp k
          rw [Int.toNat_of_nonneg hnn]), star_one]
  have hh'_one : h' = 1 := Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => e8FromReal_injective <| by
    change e8FromReal (h'.1.1 *ᵥ Pi.single j 1) = e8FromReal ((1 : Mat248R) *ᵥ Pi.single j 1)
    rw [Matrix.one_mulVec, h'_fromReal]; ext i; · rfl
    · simp [hχ'_all]
  refine ⟨φ, ?_⟩
  have htor_inv : e8TorusRaw φ * e8TorusRaw (-φ) = 1 := by
    rw [e8TorusRaw_eq_e8Exp, e8TorusRaw_eq_e8Exp]
    have had : adCLM (e8OfCartan (-φ)) = (-1 : ℝ) • adCLM (e8OfCartan φ) :=
      ContinuousLinearMap.ext fun v => by
        change e8Bracket (e8OfCartan (-φ)) v = (-1 : ℝ) • e8Bracket (e8OfCartan φ) v
        rw [show e8OfCartan (-φ) = (-1 : ℝ) • e8OfCartan φ by rw [← e8OfCartan_smul]; simp, e8Bracket_smul_left]
    have hclm : e8ExpCLM (e8OfCartan (-φ)) 1 = e8ExpCLM (e8OfCartan φ) (-1) := by
      simp [e8ExpCLM, had]
    have hneg : e8Exp (e8OfCartan (-φ)) 1 = e8Exp (e8OfCartan φ) (-1) := Subtype.ext <| Subtype.ext <|
      Matrix.ext fun i j => by change e8ExpCLM (e8OfCartan (-φ)) 1 (Pi.single j 1) i = _; rw [hclm]; rfl
    rw [hneg, ← e8Exp_add]; simpa using e8Exp_zero (e8OfCartan φ)
  calc h = 1 * h := (one_mul h).symm
    _ = e8TorusRaw φ * (e8TorusRaw (-φ) * h) := by rw [← htor_inv, mul_assoc]
    _ = e8TorusRaw φ := by rw [show e8TorusRaw (-φ) * h = h' from rfl, hh'_one, mul_one]

/-- **Unconditional Connectedness of `CompactE8 = Aut(e₈^{comp})`:**
`IsConnected (Set.univ : Set CompactE8)` proved via Hunt's variational lemma on
`connectedComponent 1`, dominant-chamber uniqueness, normalizer-to-Weyl rigidity,
and self-centralization of `T⁸`. -/
theorem compactE8_isConnected : IsConnected (Set.univ : Set CompactE8) := by
  let S : Set CompactE8 := connectedComponent (1 : CompactE8)
  let K0 : Subgroup CompactE8 :=
    { carrier := S
      one_mem' := mem_connectedComponent
      mul_mem' := fun {a b} ha hb => by
        have h1 : IsConnected ((fun y : CompactE8 => a * y) '' S) :=
          isConnected_connectedComponent.image _ (continuous_const_mul a).continuousOn
        have hmem : a ∈ (fun y : CompactE8 => a * y) '' S := ⟨1, mem_connectedComponent, mul_one a⟩
        have hsub : (fun y : CompactE8 => a * y) '' S ⊆ connectedComponent a :=
          h1.isPreconnected.subset_connectedComponent hmem
        have hca : connectedComponent a = S := (connectedComponent_eq ha).symm
        exact hca ▸ hsub ⟨b, hb, rfl⟩
      inv_mem' := fun {a} ha => by
        have h1 : IsConnected ((fun y : CompactE8 => y⁻¹) '' S) :=
          isConnected_connectedComponent.image _ continuous_inv.continuousOn
        have hmem : (1 : CompactE8) ∈ (fun y : CompactE8 => y⁻¹) '' S := ⟨1, mem_connectedComponent, inv_one⟩
        exact (h1.isPreconnected.subset_connectedComponent hmem) ⟨a, ha, rfl⟩ }
  let K : Subgroup (Matrix.orthogonalGroup (Fin 248) ℝ) := K0.map CompactE8.subtype
  have hK_compact : IsCompact (K : Set (Matrix.orthogonalGroup (Fin 248) ℝ)) := by
    have himg : (K : Set (Matrix.orthogonalGroup (Fin 248) ℝ)) = Subtype.val '' S := by ext x; simp [K, K0]
    rw [himg]; exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hexp_mem (X : E8LieAlg) (t : ℝ) : e8Exp X t ∈ K0 := by
    have hcont : Continuous (fun s : ℝ => e8Exp X s) := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have hclm_cont : Continuous (e8ExpCLM X) :=
        continuous_iff_continuousAt.mpr fun s => (hasDerivAt_exp_smul_const' (adCLM X) s).continuousAt
      change Continuous fun s : ℝ => Matrix.of fun i j => e8ExpCLM X s (Pi.single j 1) i
      exact continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply i).comp
          ((ContinuousLinearMap.apply ℝ Vec248R (Pi.single j 1)).continuous.comp hclm_cont)
    have hconn : IsConnected (Set.range (e8Exp X)) := by
      simpa [Set.image_univ] using isConnected_univ.image (e8Exp X) hcont.continuousOn
    have h1 : (1 : CompactE8) ∈ Set.range (e8Exp X) := ⟨0, e8Exp_zero X⟩
    exact (hconn.isPreconnected.subset_connectedComponent h1) ⟨t, rfl⟩
  have hK_exp (z : Vec248R) (t : ℝ) : ∃ h ∈ K,
      ∀ v, h.1 *ᵥ v = NormedSpace.exp (t • adCLMOf e8Bracket e8Bracket_add_right e8Bracket_smul_right z) v :=
    ⟨(e8Exp z t).1, Subgroup.mem_map_of_mem _ (hexp_mem z t), e8Exp_act_eq z t⟩
  have hall (g : CompactE8) : g ∈ K0 := by
    obtain ⟨k₀, hk₀, hmax, hcomm⟩ :=
      hunt_variational_commuting e8Bracket e8Bracket_add_right e8Bracket_smul_right
        e8Bracket_skew dotProduct_e8Bracket_skew K hK_compact hK_exp (g.1.1 *ᵥ e8RegCartan) e8RegCartan
    obtain ⟨k, hkK0, hk_eq⟩ := hk₀
    have hact : (k * g).1.1 *ᵥ e8RegCartan = k₀.1 *ᵥ (g.1.1 *ᵥ e8RegCartan) := by
      change (k.1.1 * g.1.1) *ᵥ e8RegCartan = _; rw [← Matrix.mulVec_mulVec, ← hk_eq]; rfl
    obtain ⟨φ, hφ⟩ := (e8Bracket_e8RegCartan_eq_zero_iff (k₀.1 *ᵥ (g.1.1 *ᵥ e8RegCartan))).mp hcomm
    have hdom : IsDominantE8Cartan φ := fun i => by
      let r := e8SimplePosRoot i
      let m : Matrix.orthogonalGroup (Fin 248) ℝ := (e8RootRefl r).1 * k₀
      have hm : m ∈ K := K.mul_mem (Subgroup.mem_map_of_mem _ (hexp_mem (e8BasisU r) (Real.pi / Real.sqrt 2))) ⟨k, hkK0, hk_eq⟩
      have hm_act : m.1 *ᵥ (g.1.1 *ᵥ e8RegCartan) = e8OfCartan (e8RootReflect r φ) := by
        change ((e8RootRefl r).1.1 * k₀.1) *ᵥ (g.1.1 *ᵥ e8RegCartan) = _
        rw [← Matrix.mulVec_mulVec, hφ, e8RootRefl_mulVec_cartan]
      have hle := hmax m hm
      rw [hm_act, hφ, e8RegCartan, dotProduct_ofCartan, dotProduct_ofCartan] at hle
      have hdiff : dotProduct (e8RootReflect r φ) e8RhoVec =
          dotProduct φ e8RhoVec - dotProduct (halfVec ℝ (e8SimpleVec i)) φ := by
        simp only [e8RootReflect, r, e8SimplePosRoot, sub_dotProduct, smul_dotProduct, smul_eq_mul,
          e8RhoVec_dot_simple i, mul_one]
      linarith
    have hφ_eq : φ = e8RhoVec := (e8_dominant_cartan_unique_of_conj (fun i => le_of_lt (e8RhoVec_strictDominant i))
      hdom (k * g) (by rw [← e8RegCartan, hact, hφ])).symm
    let h : CompactE8 := k * g
    have hh_reg : h.1.1 *ᵥ e8RegCartan = e8RegCartan := by rw [hact, hφ, hφ_eq]; rfl
    have hh_norm (ψ : Fin 8 → ℝ) : ∃ ψ' : Fin 8 → ℝ, h.1.1 *ᵥ e8OfCartan ψ = e8OfCartan ψ' :=
      (e8Bracket_e8RegCartan_eq_zero_iff _).mp (by
        rw [← hh_reg, h.2, e8RegCartan, e8Bracket_ofCartan_ofCartan, Matrix.mulVec_zero])
    obtain ⟨w, hw⟩ := e8_normalizer_induces_weyl h hh_norm
    have hw1 : w = 1 := by
      have hrho := hw e8RhoVec; rw [← e8RegCartan, hh_reg, e8RegCartan] at hrho
      have heq : e8WeylCartanAct w e8RhoVec = e8RhoVec := by
        simpa [e8CartanPart_ofCartan] using congrArg e8CartanPart hrho.symm
      have hp := congrArg e8SimpleRootPair heq; rw [e8SimpleRootPair_weylCartanAct] at hp
      exact (e8_real_chamber_disjoint (e8SimpleRootPair e8RhoVec) (e8SimpleRootPair e8RhoVec)
        e8RhoVec_strictDominant e8RhoVec_strictDominant w hp).2
    have hh_fix (ψ : Fin 8 → ℝ) : h.1.1 *ᵥ e8OfCartan ψ = e8OfCartan ψ := by rw [hw ψ, hw1, e8WeylCartanAct_one]
    obtain ⟨φ₀, hφ₀⟩ := compactE8_centralizer_cartan_eq_torus h hh_fix
    have hhK0 : h ∈ K0 := by rw [hφ₀, e8TorusRaw_eq_e8Exp]; exact hexp_mem _ 1
    simpa [h] using K0.mul_mem (K0.inv_mem hkK0) hhK0
  have huniv : S = Set.univ := Set.eq_univ_of_forall hall
  rw [← huniv]; exact isConnected_connectedComponent

instance instPreconnectedSpaceCompactE8 : PreconnectedSpace CompactE8 :=
  ⟨compactE8_isConnected.isPreconnected⟩

end
end EverythingIsALie.CompactLie.E8Haar
