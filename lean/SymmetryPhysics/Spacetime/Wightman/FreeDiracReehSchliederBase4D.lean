/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeDiracFullCPT4D
import SymmetryPhysics.Spacetime.Wightman.FreeScalarReehSchliederDensityBase4D

/-!
# Base Infrastructure for Unconditional 4D Free Massive Dirac Reeh–Schlieder

Provides the fermionic CAR Fock-space Wick expansion, sector inner products, translation action on
Dirac modes, and spinor orthogonality identities used to establish the unconditional 4D free massive
Dirac Reeh–Schlieder theorem (`m > 0`):

1. **Unified Mixed-Word Dirac Modes & Translation Action (`diracCreateMode`, `diracAnnihilMode`,
   `diracOneParticleUnitary_trans_coeFn`, `diracCreateMode_poincareTrans`,
   `diracAnnihilMode_poincareTrans`):** Expresses both `ψ_α(f)` (`b = false`) and `ψ_α†(f)`
   (`b = true`) uniformly as `c(a_mode) + c†(c_mode)`, with spacetime translation `a` acting by the
   exact phase `exp(i p(q) · a)` via `diracOneParticleUnitary hm (poincareTrans a)`.
2. **Exact All-`n` Fermionic CAR Wick Expansion (`freeDirac_evalWord_wick_expansion`):**
   Expands any `n`-letter shifted mixed word `evalWord (freeDiracWightmanField hm) w` into a finite
   signed sum of normal-ordered fermionic creation products weighted by time-ordered (`j < k`)
   2-point contractions.
3. **Exact Fermionic Sector Inner Product & Spinor Orthogonality (`inner_sector_createSectorProdFermi`,
   `uSpinorBar_dot_uSpinor`, `vSpinorBar_dot_vSpinor`):** Computes `⟪g, c†(w_0) ⋯ c†(w_{r-1}) Ω⟫_ℂ`
   for any `r`-particle antisymmetric fermionic sector state `g`, and proves
   `∑_α ū_{s'}(q)_α u_s(q)_α = 2 m δ_{s', s}` and `∑_α v̄_{s'}(q)_α v_s(q)_α = -2 m δ_{s', s}`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: Unified Mixed-Word Dirac Modes & Translation Action -/

/-- Creation mode `c†` of the Dirac letter `(b, α, f)`: antiparticle `v_α(f)` for `ψ_α(f)`
(`b = false`), particle `u_α*(f)` for `ψ_α†(f)` (`b = true`). -/
def diracCreateMode {m : ℝ} (hm : 0 < m) (b : Bool) (α : Fin 4) (f : TestFn4D) :
    Lp ℂ 2 (diracModeMeasure m) :=
  match b with
  | false => diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm f α)
  | true => diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm f α)

/-- Annihilation mode `c` of the Dirac letter `(b, α, f)`: particle `u_α*(f*)` for `ψ_α(f)`
(`b = false`), antiparticle `v_α(f*)` for `ψ_α†(f)` (`b = true`). -/
def diracAnnihilMode {m : ℝ} (hm : 0 < m) (b : Bool) (α : Fin 4) (f : TestFn4D) :
    Lp ℂ 2 (diracModeMeasure m) :=
  match b with
  | false => diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α)
  | true => diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn f) α)

/-- Unified Fock-domain letter operator: `diracField` for `false` and `diracDagField` for `true`. -/
def diracLetterOp {m : ℝ} (hm : 0 < m) (b : Bool) (α : Fin 4) (f : TestFn4D) :
    FermionicFockDom m →ₗ[ℂ] FermionicFockDom m :=
  fermiAnnihil m (diracAnnihilMode hm b α f) + fermiCreate m (diracCreateMode hm b α f)

lemma diracLetterOp_false {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    diracLetterOp hm false α f = diracField hm α (schwartzToDiracTestFn hm f) := rfl

lemma diracLetterOp_true {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    diracLetterOp hm true α f = diracDagField hm α f :=
  add_comm _ _

lemma fermionicDomEquiv_symm_fieldOrAdj {m : ℝ} (hm : 0 < m) (b : Bool) (α : Fin 4) (f : TestFn4D)
    (u : (freeDiracWightmanField hm).domain) :
    (fermionicDomEquiv m).symm (fieldOrAdj (freeDiracWightmanField hm) b α f u) =
      diracLetterOp hm b α f ((fermionicDomEquiv m).symm u) := by
  cases b
  · have h1 : (fermionicDomEquiv m).symm (diracDomainOp hm α f u) =
        diracField hm α (schwartzToDiracTestFn hm f) ((fermionicDomEquiv m).symm u) :=
      fermionicDomEquiv_symm_apply m _
    exact h1.trans (congr_fun (congr_arg DFunLike.coe (diracLetterOp_false hm α f).symm) _)
  · have h1 : (fermionicDomEquiv m).symm (diracAdjDomainOp hm α f u) =
        diracDagField hm α f ((fermionicDomEquiv m).symm u) :=
      fermionicDomEquiv_symm_apply m _
    exact h1.trans (congr_fun (congr_arg DFunLike.coe (diracLetterOp_true hm α f).symm) _)

lemma fermionicDomEquiv_symm_evalWord {m : ℝ} (hm : 0 < m) (w : BorchersWord 4) :
    (fermionicDomEquiv m).symm (evalWord (freeDiracWightmanField hm) w) =
      w.foldr (fun p Φ => diracLetterOp hm p.1 p.2.1 p.2.2 Φ) (diracVac m) := by
  induction w with
  | nil => exact fermionicDomEquiv_symm_vac m
  | cons p ps ih =>
    rcases p with ⟨b, α, f⟩
    change (fermionicDomEquiv m).symm (fieldOrAdj (freeDiracWightmanField hm) b α f (evalWord (freeDiracWightmanField hm) ps)) =
      diracLetterOp hm b α f (ps.foldr (fun q Φ => diracLetterOp hm q.1 q.2.1 q.2.2 Φ) (diracVac m))
    rw [fermionicDomEquiv_symm_fieldOrAdj, ih]

lemma diracOneParticleUnitary_trans_coeFn {m : ℝ} (hm : 0 < m) (a : Momentum)
    (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracOneParticleUnitary hm (poincareTrans a) ψ =ᵐ[diracModeMeasure m]
      fun x => Complex.exp (I * (minkDot (onShellFourMom hm x.2.2) a : ℂ)) * ψ x := by
  filter_upwards [diracOneParticleUnitary_coeFn hm (poincareTrans a) ψ] with x hx
  rw [hx]
  have hW : diracWignerRot hm (poincareTrans a).rot x.2.2 = 1 := wignerRotSU2_one hm _
  have hb : boostSpatial hm (poincareTrans a).rot⁻¹ x.2.2 = x.2.2 := by
    change boostSpatial hm (1 : SL2C)⁻¹ x.2.2 = x.2.2; rw [inv_one, boostSpatial_one]; rfl
  rw [hW, wignerSpinHalfMat_one, hb, minkDot_comm]
  simp only [Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_mul,
    ite_mul, zero_mul]
  rfl

private lemma fourierOnShell_poincareTrans {m : ℝ} (hm : 0 < m) (a : Momentum) (f : TestFn4D)
    (q : Fin 3 → ℝ) :
    fourierOnShell hm (poincareTestAct (poincareTrans a) f) q =
      Complex.exp (I * (minkDot (onShellFourMom hm q) a : ℂ)) * fourierOnShell hm f q := by
  have h := fourier4D_poincareAct4D (poincareTrans a) f (onShellFourMom hm q)
  have hsl : sl2Act (poincareTrans a).rot⁻¹ (onShellFourMom hm q) = onShellFourMom hm q := by
    change sl2Act (1 : SL2C)⁻¹ _ = _; rw [inv_one, sl2Act_one]
  change fourier4D (poincareAct4D (poincareTrans a) f) (onShellFourMom hm q) = _
  rw [h, hsl, minkDot_comm]; rfl

private lemma diracModeLp_poincareTrans {m : ℝ} (hm : 0 < m) (isAnti : Bool) (a : Momentum)
    (spinor : (Fin 3 → ℝ) → Fin 2 → ℂ) (f : TestFn4D)
    (h1 : ∀ s, MemLp (fun q => spinor q s * fourierOnShell hm (poincareTestAct (poincareTrans a) f) q) 2 (onShellMeasure m))
    (h2 : ∀ s, MemLp (fun q => spinor q s * fourierOnShell hm f q) 2 (onShellMeasure m)) :
    diracModeLp m isAnti h1 = diracOneParticleUnitary hm (poincareTrans a) (diracModeLp m isAnti h2) := by
  apply Lp.ext
  filter_upwards [(memLp_diracSectorFn isAnti h1).coeFn_toLp,
    diracOneParticleUnitary_trans_coeFn hm a (diracModeLp m isAnti h2),
    (memLp_diracSectorFn isAnti h2).coeFn_toLp] with x hx1 htr hx2
  rw [htr]; change (MemLp.toLp _ _) x = _ * (MemLp.toLp _ _) x
  rw [hx1, hx2]; unfold diracSectorFn; split_ifs
  · dsimp only; rw [fourierOnShell_poincareTrans hm a f x.2.2]; ring
  · simp

def diracShiftedCreate {m : ℝ} (hm : 0 < m) (b : Bool) (α : Fin 4) (a : Momentum) (f : TestFn4D) :
    Lp ℂ 2 (diracModeMeasure m) :=
  diracOneParticleUnitary hm (poincareTrans a) (diracCreateMode hm b α f)

def diracShiftedAnnihil {m : ℝ} (hm : 0 < m) (b : Bool) (α : Fin 4) (a : Momentum) (f : TestFn4D) :
    Lp ℂ 2 (diracModeMeasure m) :=
  diracOneParticleUnitary hm (poincareTrans a) (diracAnnihilMode hm b α f)

lemma diracCreateMode_poincareTrans {m : ℝ} (hm : 0 < m) (b : Bool) (α : Fin 4) (a : Momentum) (f : TestFn4D) :
    diracCreateMode hm b α (poincareTestAct (poincareTrans a) f) = diracShiftedCreate hm b α a f := by
  cases b
  · exact diracModeLp_poincareTrans hm true a (fun q s => vSpinor hm q s α) f
      (memLp_vSpinor_mul_fourierOnShell hm (poincareTestAct (poincareTrans a) f) α)
      (memLp_vSpinor_mul_fourierOnShell hm f α)
  · exact diracModeLp_poincareTrans hm false a (fun q s => star (uSpinor hm q s α)) f
      (memLp_uSpinor_mul_fourierOnShell hm (poincareTestAct (poincareTrans a) f) α)
      (memLp_uSpinor_mul_fourierOnShell hm f α)

lemma diracAnnihilMode_poincareTrans {m : ℝ} (hm : 0 < m) (b : Bool) (α : Fin 4) (a : Momentum) (f : TestFn4D) :
    diracAnnihilMode hm b α (poincareTestAct (poincareTrans a) f) = diracShiftedAnnihil hm b α a f := by
  have hpc : conjTestFn (poincareTestAct (poincareTrans a) f) = poincareTestAct (poincareTrans a) (conjTestFn f) := by
    ext x; simp [conjTestFn_apply, poincareTestAct_apply]
  cases b
  · unfold diracAnnihilMode diracShiftedAnnihil
    have heq : diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn (poincareTestAct (poincareTrans a) f)) α) =
        diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (poincareTestAct (poincareTrans a) (conjTestFn f)) α) := by
      simp only [hpc]
    exact heq.trans (diracModeLp_poincareTrans hm false a (fun q s => star (uSpinor hm q s α)) (conjTestFn f)
      (memLp_uSpinor_mul_fourierOnShell hm (poincareTestAct (poincareTrans a) (conjTestFn f)) α)
      (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α))
  · unfold diracAnnihilMode diracShiftedAnnihil
    have heq : diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn (poincareTestAct (poincareTrans a) f)) α) =
        diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm (poincareTestAct (poincareTrans a) (conjTestFn f)) α) := by
      simp only [hpc]
    exact heq.trans (diracModeLp_poincareTrans hm true a (fun q s => vSpinor hm q s α) (conjTestFn f)
      (memLp_vSpinor_mul_fourierOnShell hm (poincareTestAct (poincareTrans a) (conjTestFn f)) α)
      (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn f) α))

/-! ### Section 2: Exact All-`n` Fermionic CAR Wick Expansion -/

abbrev FermiWickTerm (n : ℕ) := ℂ × List (OrderedPair n) × List (Fin n)

private def fermiLiftPair {n : ℕ} (p : OrderedPair n) : OrderedPair (n + 1) :=
  ⟨(p.1.1.succ, p.1.2.succ), Nat.succ_lt_succ p.2⟩

private def fermiContractCreats {n : ℕ} (sgn : ℂ) (pairs : List (OrderedPair (n + 1))) :
    List (Fin n) → List (FermiWickTerm (n + 1))
  | [] => []
  | k :: ks =>
    (sgn, ⟨(0, k.succ), Nat.succ_pos k.1⟩ :: pairs, ks.map Fin.succ) ::
      (fermiContractCreats (-sgn) pairs ks).map fun t => (t.1, t.2.1, k.succ :: t.2.2)

private def fermiWickStep {n : ℕ} (t : FermiWickTerm n) : List (FermiWickTerm (n + 1)) :=
  let pairs' := t.2.1.map fermiLiftPair
  (t.1, pairs', 0 :: t.2.2.map Fin.succ) :: fermiContractCreats t.1 pairs' t.2.2

/-- Combinatorial signed normal-ordered fermionic Wick terms for an `n`-letter mixed Dirac word. -/
def fermiWickTerms : (n : ℕ) → List (FermiWickTerm n)
  | 0 => [(1, [], [])]
  | n + 1 => (fermiWickTerms n).flatMap fermiWickStep

def fermiCreateList (m : ℝ) : List (Lp ℂ 2 (diracModeMeasure m)) → FermionicFockDom m
  | [] => diracVac m
  | w :: ws => fermiCreate m w (fermiCreateList m ws)

def fermiWickTermEval {m : ℝ} (hm : 0 < m) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin 4)
    (f : Fin n → TestFn4D) (a : Fin n → Momentum) (t : FermiWickTerm n) : FermionicFockDom m :=
  (t.1 * (t.2.1.map fun p =>
    ⟪diracShiftedAnnihil hm (b p.1.1) (α p.1.1) (a p.1.1) (f p.1.1),
     diracShiftedCreate hm (b p.1.2) (α p.1.2) (a p.1.2) (f p.1.2)⟫_ℂ).prod) •
    fermiCreateList m (t.2.2.map fun i => diracShiftedCreate hm (b i) (α i) (a i) (f i))

private lemma fermiWickTermEval_cons_creat {m : ℝ} (hm : 0 < m) {n : ℕ}
    (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) (a : Fin n → Momentum)
    (sgn : ℂ) (pairs : List (OrderedPair n)) (i : Fin n) (creats : List (Fin n)) :
    fermiWickTermEval hm b α f a (sgn, pairs, i :: creats) =
      fermiCreate m (diracShiftedCreate hm (b i) (α i) (a i) (f i))
        (fermiWickTermEval hm b α f a (sgn, pairs, creats)) := by
  simp [fermiWickTermEval, fermiCreateList, map_smul]

private lemma fermiWickTermEval_neg_sgn {m : ℝ} (hm : 0 < m) {n : ℕ}
    (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) (a : Fin n → Momentum)
    (sgn : ℂ) (pairs : List (OrderedPair n)) (creats : List (Fin n)) :
    fermiWickTermEval hm b α f a (-sgn, pairs, creats) =
      -fermiWickTermEval hm b α f a (sgn, pairs, creats) := by
  simp [fermiWickTermEval, neg_mul, neg_smul]

private lemma fermiContractCreats_sum {m : ℝ} (hm : 0 < m) {n : ℕ}
    (b : Fin (n + 1) → Bool) (α : Fin (n + 1) → Fin 4) (f : Fin (n + 1) → TestFn4D)
    (a : Fin (n + 1) → Momentum) (pairs : List (OrderedPair (n + 1))) (ks : List (Fin n)) :
    ∀ sgn : ℂ,
      ((fermiContractCreats sgn pairs ks).map (fermiWickTermEval hm b α f a)).sum =
        fermiAnnihil m (diracShiftedAnnihil hm (b 0) (α 0) (a 0) (f 0))
          (fermiWickTermEval hm b α f a (sgn, pairs, ks.map Fin.succ)) := by
  induction ks with
  | nil => intro sgn; simp [fermiContractCreats, fermiWickTermEval, fermiCreateList, annihilOp_vac]
  | cons k ks ih =>
    intro sgn
    simp only [fermiContractCreats, List.map_cons, List.sum_cons, List.map_map]
    have hmap : (List.map (fermiWickTermEval hm b α f a ∘ fun t => (t.1, t.2.1, k.succ :: t.2.2))
        (fermiContractCreats (-sgn) pairs ks)).sum =
        fermiCreate m (diracShiftedCreate hm (b k.succ) (α k.succ) (a k.succ) (f k.succ))
          ((fermiContractCreats (-sgn) pairs ks).map (fermiWickTermEval hm b α f a)).sum := by
      have hlin : ∀ l : List (FermiWickTerm (n + 1)),
          (l.map fun t => fermiWickTermEval hm b α f a (t.1, t.2.1, k.succ :: t.2.2)).sum =
            fermiCreate m (diracShiftedCreate hm (b k.succ) (α k.succ) (a k.succ) (f k.succ))
              (l.map (fermiWickTermEval hm b α f a)).sum := fun l => by
        induction l with
        | nil => simp
        | cons x xs ihx =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add,
            fermiWickTermEval_cons_creat, ihx]
      exact hlin (fermiContractCreats (-sgn) pairs ks)
    rw [hmap, ih (-sgn), fermiWickTermEval_neg_sgn, map_neg, map_neg]
    have hcar := fermi_car m (diracShiftedAnnihil hm (b 0) (α 0) (a 0) (f 0))
      (diracShiftedCreate hm (b k.succ) (α k.succ) (a k.succ) (f k.succ))
      (fermiWickTermEval hm b α f a (sgn, pairs, ks.map Fin.succ))
    have hfirst : fermiWickTermEval hm b α f a (sgn, ⟨(0, k.succ), Nat.succ_pos k.1⟩ :: pairs, ks.map Fin.succ) =
        ⟪diracShiftedAnnihil hm (b 0) (α 0) (a 0) (f 0),
          diracShiftedCreate hm (b k.succ) (α k.succ) (a k.succ) (f k.succ)⟫_ℂ •
          fermiWickTermEval hm b α f a (sgn, pairs, ks.map Fin.succ) := by
      simp only [fermiWickTermEval, List.map_cons, List.prod_cons, smul_smul]; congr 1; ring
    rw [hfirst, fermiWickTermEval_cons_creat, ← sub_eq_add_neg]
    exact (eq_sub_of_add_eq hcar).symm

private lemma fermiWickStep_sum {m : ℝ} (hm : 0 < m) {n : ℕ}
    (b : Fin (n + 1) → Bool) (α : Fin (n + 1) → Fin 4) (f : Fin (n + 1) → TestFn4D)
    (a : Fin (n + 1) → Momentum) (t : FermiWickTerm n) :
    ((fermiWickStep t).map (fermiWickTermEval hm b α f a)).sum =
      diracLetterOp hm (b 0) (α 0) (poincareTestAct (poincareTrans (a 0)) (f 0))
        (fermiWickTermEval hm (fun k => b k.succ) (fun k => α k.succ) (fun k => f k.succ) (fun k => a k.succ) t) := by
  have hlift : fermiWickTermEval hm b α f a (t.1, t.2.1.map fermiLiftPair, t.2.2.map Fin.succ) =
      fermiWickTermEval hm (fun k => b k.succ) (fun k => α k.succ) (fun k => f k.succ) (fun k => a k.succ) t := by
    simp [fermiWickTermEval, fermiLiftPair, List.map_map, Function.comp_def]
  simp only [fermiWickStep, List.map_cons, List.sum_cons, fermiWickTermEval_cons_creat,
    fermiContractCreats_sum, hlift]
  simp only [diracLetterOp, LinearMap.add_apply, diracCreateMode_poincareTrans,
    diracAnnihilMode_poincareTrans, add_comm]

/-- **Exact All-`n` Fermionic CAR Wick Expansion:**
Expands any `n`-letter shifted mixed Dirac word `evalWord (freeDiracWightmanField hm) w` into a
finite signed sum of normal-ordered fermionic creation products weighted by time-ordered (`j < k`)
2-point contractions. -/
theorem freeDirac_evalWord_wick_expansion {m : ℝ} (hm : 0 < m) :
    ∀ (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
      (fermionicDomEquiv m).symm
        (evalWord (freeDiracWightmanField hm)
          (List.ofFn fun k : Fin n => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k)))) =
        ((fermiWickTerms n).map (fermiWickTermEval hm b α f a)).sum := by
  intro n b α f a
  rw [fermionicDomEquiv_symm_evalWord hm]
  induction n with
  | zero => simp [fermiWickTerms, fermiWickTermEval, fermiCreateList]
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih (fun k => b k.succ) (fun k => α k.succ) (fun k => f k.succ) (fun k => a k.succ),
      linearMap_list_sum (diracLetterOp hm (b 0) (α 0) (poincareTestAct (poincareTrans (a 0)) (f 0)))]
    simp only [fermiWickTerms, List.map_flatMap]
    have hflat : ∀ l : List (FermiWickTerm n),
        (l.map fun t => diracLetterOp hm (b 0) (α 0) (poincareTestAct (poincareTrans (a 0)) (f 0))
          (fermiWickTermEval hm (fun k => b k.succ) (fun k => α k.succ) (fun k => f k.succ) (fun k => a k.succ) t)).sum =
        (l.flatMap fun t => (fermiWickStep t).map (fermiWickTermEval hm b α f a)).sum := fun l => by
      induction l with
      | nil => simp
      | cons t ts iht =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append, iht, fermiWickStep_sum]
    simpa only [List.map_map, Function.comp_def] using hflat (fermiWickTerms n)

/-! ### Section 3: Exact Fermionic Sector Inner Product & Spinor Orthogonality -/

def createSectorProdFermi {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    {r : ℕ} → (Fin r → Lp ℂ 2 μ) → SectorLp μ false r
  | 0, _ => vacSector μ false
  | _ + 1, w => createSector μ false (w 0) (createSectorProdFermi μ fun t => w t.succ)

lemma fermiCreateList_ofFn_eq_single (m : ℝ) :
    ∀ {r : ℕ} (w : Fin r → Lp ℂ 2 (diracModeMeasure m)),
      fermiCreateList m (List.ofFn w) = DFinsupp.single r (createSectorProdFermi (diracModeMeasure m) w)
  | 0, _ => rfl
  | r + 1, w => by
    rw [List.ofFn_succ, fermiCreateList, fermiCreateList_ofFn_eq_single m (fun t => w t.succ), createOp_single]
    rfl

private lemma annihilSector_coeFn_fermi {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {r : ℕ} (ψ : Lp ℂ 2 μ) (g : SectorLp μ false (r + 1)) :
    (annihilSector μ false ψ g).1 =ᵐ[prodMeasure μ r] annihilRaw μ ψ g.1 := by
  let e : X × (Fin r → X) ≃ᵐ (Fin (r + 1) → X) := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => X) 0).symm
  have hmp : MeasurePreserving e (μ.prod (prodMeasure μ r)) (prodMeasure μ (r + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => μ) 0).symm
  have he_app : ∀ p : X × (Fin r → X), e p = Fin.cons (α := fun _ => X) p.1 p.2 := fun p => by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [e]
  have hg_prod : AEStronglyMeasurable (fun p : (Fin r → X) × X => star (ψ p.2) * g.1 (Fin.cons (α := fun _ => X) p.2 p.1))
      ((prodMeasure μ r).prod μ) :=
    ((Lp.aestronglyMeasurable ψ).comp_snd.star).mul
      ((((Lp.aestronglyMeasurable g.1).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving).congr (ae_of_all _ fun p => by simp [he_app]))
  have hmeas_int : AEStronglyMeasurable (fun x : Fin r → X => ∫ q : X, star (ψ q) * g.1 (Fin.cons (α := fun _ => X) q x) ∂μ)
      (prodMeasure μ r) :=
    ⟨fun x => ∫ q : X, hg_prod.mk _ (x, q) ∂μ, hg_prod.stronglyMeasurable_mk.integral_prod_right',
      (Measure.ae_ae_of_ae_prod hg_prod.ae_eq_mk).mono fun x hx => integral_congr_ae hx⟩
  have hg_sq : Integrable (fun p : X × (Fin r → X) => ‖g.1 (Fin.cons (α := fun _ => X) p.1 p.2)‖ ^ 2) (μ.prod (prodMeasure μ r)) :=
    (((Lp.memLp g.1).comp_measurePreserving hmp).norm.integrable_sq).congr (ae_of_all _ fun p => by simp [he_app])
  have hslice_meas : AEStronglyMeasurable (fun p : (Fin r → X) × X => g.1 (Fin.cons (α := fun _ => X) p.2 p.1))
      ((prodMeasure μ r).prod μ) :=
    (((Lp.aestronglyMeasurable g.1).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving).congr (ae_of_all _ fun p => by simp [he_app])
  have hbound : ∀ᵐ x ∂(prodMeasure μ r),
      ‖∫ q : X, star (ψ q) * g.1 (Fin.cons (α := fun _ => X) q x) ∂μ‖ ^ 2 ≤
        ‖ψ‖ ^ 2 * ∫ q : X, ‖g.1 (Fin.cons (α := fun _ => X) q x)‖ ^ 2 ∂μ := by
    filter_upwards [hg_sq.prod_left_ae, Measure.ae_ae_of_ae_prod hslice_meas.ae_eq_mk] with x hsq hm
    have hgx : MemLp (fun q : X => g.1 (Fin.cons (α := fun _ => X) q x)) 2 μ :=
      (memLp_two_iff_integrable_sq_norm ⟨fun q => hslice_meas.mk _ (x, q),
        hslice_meas.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id), hm⟩).mpr hsq
    set gx : Lp ℂ 2 μ := hgx.toLp _
    have hint : ∫ q : X, star (ψ q) * g.1 (Fin.cons (α := fun _ => X) q x) ∂μ = ⟪ψ, gx⟫_ℂ := by
      rw [L2.inner_def]; exact integral_congr_ae (hgx.coeFn_toLp.mono fun q hq => by
        change star (ψ q) * g.1 (Fin.cons (α := fun _ => X) q x) = inner ℂ (ψ q) (hgx.toLp _ q)
        rw [hq, RCLike.inner_apply, mul_comm]; rfl)
    have hnorm_gx : ‖gx‖ ^ 2 = ∫ q : X, ‖g.1 (Fin.cons (α := fun _ => X) q x)‖ ^ 2 ∂μ := by
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) gx gx)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) gx gx)] at hi
      rw [show ‖gx‖ ^ 2 = ∫ q, ‖gx q‖ ^ 2 ∂μ by simpa only [inner_self_eq_norm_sq] using hi]
      exact integral_congr_ae (hgx.coeFn_toLp.mono fun q hq => by change ‖hgx.toLp _ q‖ ^ 2 = _; rw [hq])
    rw [hint, ← hnorm_gx]; have hcs := norm_inner_le_norm (𝕜 := ℂ) ψ gx
    nlinarith [norm_nonneg (⟪ψ, gx⟫_ℂ), norm_nonneg ψ, norm_nonneg gx]
  have hmem : MemLp (annihilRaw μ ψ g.1) 2 (prodMeasure μ r) :=
    ((memLp_two_iff_integrable_sq_norm hmeas_int).mpr
      (((hg_sq.integral_prod_right).const_mul (‖ψ‖ ^ 2)).mono' (hmeas_int.norm.pow 2)
        (hbound.mono fun x hx => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx))).const_mul _
  exact hmem.coeFn_toLp

lemma inner_sector_createSectorProdFermi {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    ∀ {r : ℕ} (g : SectorLp μ false r) (w : Fin r → Lp ℂ 2 μ),
      ⟪g.1, (createSectorProdFermi μ w).1⟫_ℂ =
        (Real.sqrt (Nat.factorial r : ℝ) : ℂ) *
          ∫ q : Fin r → X, star (g.1 q) * (∏ t : Fin r, w t (q t)) ∂(prodMeasure μ r)
  | 0, g, _ => by
    simp only [Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one, createSectorProdFermi]
    rw [L2.inner_def]
    refine integral_congr_ae ((memLp_const (p := 2) (1 : ℂ)).coeFn_toLp.mono fun q hq => ?_)
    change inner ℂ (g.1 q) ((memLp_const (p := 2) (1 : ℂ)).toLp _ q) = star (g.1 q)
    rw [hq, RCLike.inner_apply]; simp
  | r + 1, g, w => by
    have hadj : ⟪g.1, (createSector μ false (w 0) (createSectorProdFermi μ fun t => w t.succ)).1⟫_ℂ =
        ⟪(annihilSector μ false (w 0) g).1, (createSectorProdFermi μ fun t => w t.succ).1⟫_ℂ := by
      rw [← inner_conj_symm, inner_createSector_left, inner_conj_symm]
    rw [createSectorProdFermi, hadj, inner_sector_createSectorProdFermi μ (annihilSector μ false (w 0) g) (fun t => w t.succ)]
    have hcoeff : (Real.sqrt (Nat.factorial r : ℝ) : ℂ) * (Real.sqrt (r + 1 : ℝ) : ℂ) =
        (Real.sqrt (Nat.factorial (r + 1) : ℝ) : ℂ) := by
      norm_cast; rw [← Real.sqrt_mul (Nat.cast_nonneg _), Nat.factorial_succ]
      push_cast; ring_nf
    have hcongr : ∫ x : Fin r → X, star ((annihilSector μ false (w 0) g).1 x) * (∏ t : Fin r, w t.succ (x t)) ∂(prodMeasure μ r) =
        (Real.sqrt (r + 1 : ℝ) : ℂ) *
          ∫ x : Fin r → X, (∫ q₀ : X, star (g.1 (Fin.cons (α := fun _ => X) q₀ x)) *
            (∏ t : Fin (r + 1), w t (Fin.cons (α := fun _ => X) q₀ x t)) ∂μ) ∂(prodMeasure μ r) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((annihilSector_coeFn_fermi μ (w 0) g).mono fun x hx => ?_)
      dsimp only; rw [hx]; unfold annihilRaw
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      have hstar_int : star (∫ q₀ : X, star (w 0 q₀) * g.1 (Fin.cons (α := fun _ => X) q₀ x) ∂μ) =
          ∫ q₀ : X, star (g.1 (Fin.cons (α := fun _ => X) q₀ x)) * w 0 q₀ ∂μ := by
        simpa [Complex.star_def, mul_comm] using
          (Complex.conjCLE.integral_comp_comm (μ := μ)
            (φ := fun q₀ : X => star (w 0 q₀) * g.1 (Fin.cons (α := fun _ => X) q₀ x))).symm
      rw [hstar_int, mul_assoc, mul_left_comm, ← integral_mul_const (∏ t : Fin r, w t.succ (x t))]
      congr 1; refine integral_congr_ae (ae_of_all _ fun q₀ => ?_)
      dsimp only; rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
    rw [hcongr, ← mul_assoc, hcoeff]
    congr 1
    let e : X × (Fin r → X) ≃ᵐ (Fin (r + 1) → X) := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => X) 0).symm
    have hmp : MeasurePreserving e (μ.prod (prodMeasure μ r)) (prodMeasure μ (r + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => μ) 0).symm
    have he_app : ∀ p : X × (Fin r → X), e p = Fin.cons (α := fun _ => X) p.1 p.2 := fun p => by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [e]
    have hint_tot : Integrable (fun q : Fin (r + 1) → X => star (g.1 q) * (∏ t : Fin (r + 1), w t (q t))) (prodMeasure μ (r + 1)) :=
      (Lp.memLp g.1).star.integrable_mul (memLp_fin_prod μ w)
    have hint_prod : Integrable (fun p : X × (Fin r → X) =>
        star (g.1 (Fin.cons (α := fun _ => X) p.1 p.2)) *
          (∏ t : Fin (r + 1), w t (Fin.cons (α := fun _ => X) p.1 p.2 t))) (μ.prod (prodMeasure μ r)) :=
      ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_tot).congr (ae_of_all _ fun p => by simp [he_app])
    rw [← integral_prod_symm _ hint_prod, ← hmp.integral_comp' (g := fun q => star (g.1 q) * (∏ t : Fin (r + 1), w t (q t)))]
    exact integral_congr_ae (ae_of_all _ fun p => by simp [he_app])

private lemma diracSpinorMat_conjTranspose_gamma0_mul (A : SL2C) :
    (diracSpinorMat A)ᴴ * diracGamma 0 * diracSpinorMat A = diracGamma 0 := by
  have hg0_sq : diracGamma 0 * diracGamma 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag, Matrix.mul_apply, Fin.sum_univ_four]
  have hinv : (diracSpinorMat A)⁻¹ * diracSpinorMat A = 1 := by
    rw [diracSpinorMat_inv, ← diracSpinorMat_mul, inv_mul_cancel, diracSpinorMat_one]
  have hrel := diracGamma0_spinorMat_conjTranspose A
  calc (diracSpinorMat A)ᴴ * diracGamma 0 * diracSpinorMat A
      = (diracGamma 0 * (diracGamma 0 * (diracSpinorMat A)ᴴ)) * diracGamma 0 * diracSpinorMat A := by
        rw [← Matrix.mul_assoc, hg0_sq, Matrix.one_mul]
    _ = diracGamma 0 * ((diracSpinorMat A)⁻¹ * diracGamma 0) * diracGamma 0 * diracSpinorMat A := by rw [← hrel]
    _ = diracGamma 0 * ((diracSpinorMat A)⁻¹ * (diracGamma 0 * diracGamma 0) * diracSpinorMat A) := by simp [Matrix.mul_assoc]
    _ = diracGamma 0 := by rw [hg0_sq, Matrix.mul_one, hinv, Matrix.mul_one]

/-- **Exact Particle Spinor Orthogonality:** `∑_α ū_{s'}(q)_α u_s(q)_α = 2 m δ_{s', s}`. -/
theorem uSpinorBar_dot_uSpinor {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) (s' s : Fin 2) :
    ∑ α : Fin 4, uSpinorBar hm q s' α * uSpinor hm q s α = if s' = s then (2 * m : ℂ) else 0 := by
  have hmat : (diracUMat hm q)ᴴ * diracGamma 0 * diracUMat hm q = (m : ℂ) • block4 (2 • 1) 0 0 0 := by
    unfold diracUMat
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, show star ((Real.sqrt m : ℝ) : ℂ) = ((Real.sqrt m : ℝ) : ℂ) from Complex.conj_ofReal _,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hm.le]
    congr 1
    calc (block4 1 0 1 0)ᴴ * (diracSpinorMat (massiveBoost hm (massShellChart hm q)))ᴴ * diracGamma 0 *
          (diracSpinorMat (massiveBoost hm (massShellChart hm q)) * block4 1 0 1 0)
        = (block4 1 0 1 0)ᴴ * ((diracSpinorMat (massiveBoost hm (massShellChart hm q)))ᴴ * diracGamma 0 *
            diracSpinorMat (massiveBoost hm (massShellChart hm q))) * block4 1 0 1 0 := by simp [Matrix.mul_assoc]
      _ = (block4 1 0 1 0)ᴴ * diracGamma 0 * block4 1 0 1 0 := by rw [diracSpinorMat_conjTranspose_gamma0_mul]
      _ = block4 (2 • 1) 0 0 0 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            (simp [diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Fin.sum_univ_four]; try norm_num)
  have hent := congr_fun (congr_fun hmat ⟨s'.val, by omega⟩) ⟨s.val, by omega⟩
  have hL : ((diracUMat hm q)ᴴ * diracGamma 0 * diracUMat hm q) ⟨s'.val, by omega⟩ ⟨s.val, by omega⟩ =
      ∑ α : Fin 4, uSpinorBar hm q s' α * uSpinor hm q s α := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, uSpinorBar, uSpinor]
  rw [hL] at hent; rw [hent]
  fin_cases s' <;> fin_cases s <;> (simp [block4]; try ring)

/-- **Exact Antiparticle Spinor Orthogonality:** `∑_α v̄_{s'}(q)_α v_s(q)_α = -2 m δ_{s', s}`. -/
theorem vSpinorBar_dot_vSpinor {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) (s' s : Fin 2) :
    ∑ α : Fin 4, vSpinorBar hm q s' α * vSpinor hm q s α = if s' = s then -(2 * m : ℂ) else 0 := by
  have hmat : (diracVMat hm q)ᴴ * diracGamma 0 * diracVMat hm q = (m : ℂ) • block4 ((-2 : ℂ) • 1) 0 0 0 := by
    unfold diracVMat
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, show star ((Real.sqrt m : ℝ) : ℂ) = ((Real.sqrt m : ℝ) : ℂ) from Complex.conj_ofReal _,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hm.le]
    congr 1
    calc (block4 1 0 (-1) 0)ᴴ * (diracSpinorMat (massiveBoost hm (massShellChart hm q)))ᴴ * diracGamma 0 *
          (diracSpinorMat (massiveBoost hm (massShellChart hm q)) * block4 1 0 (-1) 0)
        = (block4 1 0 (-1) 0)ᴴ * ((diracSpinorMat (massiveBoost hm (massShellChart hm q)))ᴴ * diracGamma 0 *
            diracSpinorMat (massiveBoost hm (massShellChart hm q))) * block4 1 0 (-1) 0 := by simp [Matrix.mul_assoc]
      _ = (block4 1 0 (-1) 0)ᴴ * diracGamma 0 * block4 1 0 (-1) 0 := by rw [diracSpinorMat_conjTranspose_gamma0_mul]
      _ = block4 ((-2 : ℂ) • 1) 0 0 0 := by
          ext i j; fin_cases i <;> fin_cases j <;>
            (simp [diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Fin.sum_univ_four]; try norm_num)
  have hent := congr_fun (congr_fun hmat ⟨s'.val, by omega⟩) ⟨s.val, by omega⟩
  have hL : ((diracVMat hm q)ᴴ * diracGamma 0 * diracVMat hm q) ⟨s'.val, by omega⟩ ⟨s.val, by omega⟩ =
      ∑ α : Fin 4, vSpinorBar hm q s' α * vSpinor hm q s α := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vSpinorBar, vSpinor]
  rw [hL] at hent; rw [hent]
  fin_cases s' <;> fin_cases s <;> (simp [block4]; try ring)

end
end SymmetryPhysics.Spacetime.Wightman
