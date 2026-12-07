import Pebbles.Soundness

namespace Pebbles

universe v u

variable {σ : Voc.{v}} {k : Nat}

theorem exists_sep {K M : Model.{v, u} σ} {p n : Nat} {S : Fin k → Prop} {w : K.W}
    {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} (h : ¬ Pres K M p n S w a v b) :
    ∃ φ : Formula σ k, φ.BoundLE p n ∧ φ.FVIn S ∧ Forces K φ w a ∧ ¬ Forces M φ v b :=
  Classical.byContradiction fun hne =>
    h fun φ hb hf hF => Classical.byContradiction fun hG => hne ⟨φ, hb, hf, hF, hG⟩

theorem triv_of_forces_all (M : Model.{v, u} σ) :
    ∀ (n : Nat) (S : Fin k → Prop) (v : M.W) (b : Fin k → M.D),
      (∀ X : Formula σ k, X.BoundLE 0 n → X.FVIn S → Forces M X v b) → Triv M n S v b := by
  intro n
  induction n with
  | zero =>
    intro S v b h
    exact ⟨h .fls True.intro True.intro, fun i j hi hj => h (.eq i j) True.intro ⟨hi, hj⟩,
      fun R t ht => h (.rel R t) True.intro ht⟩
  | succ n ih =>
    intro S v b h
    refine ⟨⟨h .fls True.intro True.intro, fun i j hi hj => h (.eq i j) True.intro ⟨hi, hj⟩,
      fun R t ht => h (.rel R t) True.intro ht⟩, ?_⟩
    intro i v' hv d hd
    exact ih (ins i S) v' (upd b i d)
      (fun X hb hf => h (.all i X) ⟨n, rfl, hb⟩ hf v' hv d hd)

theorem exists_not_forced (M : Model.{v, u} σ) {p n : Nat} {S : Fin k → Prop} {v : M.W}
    {b : Fin k → M.D} (h : ¬ Triv M n S v b) :
    ∃ X : Formula σ k, X.BoundLE p n ∧ X.FVIn S ∧ ¬ Forces M X v b :=
  Classical.byContradiction fun hne =>
    h (triv_of_forces_all M n S v b fun X hb hf =>
      Classical.byContradiction fun hX =>
        hne ⟨X, Formula.BoundLE.mono X (Nat.zero_le p) hb, hf, hX⟩)

theorem sep_imp {K M : Model.{v, u} σ} {p n : Nat} {S : Fin k → Prop} (w : K.W)
    (a : Fin k → K.D) (v' : M.W) (b : Fin k → M.D) (hnt : ¬ Triv M n S v' b) (l : List K.W)
    (h : ∀ w', w' ∈ l → K.le w w' →
      ¬ (Pres M K p n S v' b w' a ∧ Pres K M p n S w' a v' b)) :
    ∃ B : Formula σ k, B.BoundLE p n ∧ B.FVIn S ∧ ¬ Forces M B v' b ∧
      ((∀ w', w' ∈ l → K.le w w' → Forces K B w' a) ∨
        ∃ A : Formula σ k, A.BoundLE p n ∧ A.FVIn S ∧ Forces M A v' b ∧
          ∀ w', w' ∈ l → K.le w w' → Forces K A w' a → Forces K B w' a) := by
  induction l with
  | nil =>
    obtain ⟨X, hb, hf, hX⟩ := exists_not_forced (p := p) M hnt
    exact ⟨X, hb, hf, hX, Or.inl (fun w' hw' => by cases hw')⟩
  | cons q l ih =>
    obtain ⟨B, hBb, hBf, hB, hcase⟩ := ih (fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))
    cases Classical.em (K.le w q) with
    | inr hq =>
      refine ⟨B, hBb, hBf, hB, ?_⟩
      cases hcase with
      | inl hl =>
        refine Or.inl ?_
        intro w' hw' hle
        cases List.mem_cons.mp hw' with
        | inl e => rw [e] at hle; exact (hq hle).elim
        | inr hm => exact hl w' hm hle
      | inr hA =>
        obtain ⟨A, hAb, hAf, hA, hl⟩ := hA
        refine Or.inr ⟨A, hAb, hAf, hA, ?_⟩
        intro w' hw' hle hAw
        cases List.mem_cons.mp hw' with
        | inl e => rw [e] at hle; exact (hq hle).elim
        | inr hm => exact hl w' hm hle hAw
    | inl hq =>
      have hno := h q List.mem_cons_self hq
      cases Classical.em (Pres M K p n S v' b q a) with
      | inl h1 =>
        have h2 : ¬ Pres K M p n S q a v' b := fun h2 => hno ⟨h1, h2⟩
        obtain ⟨ψ, hb, hf, hqψ, hvψ⟩ := exists_sep h2
        have hB' : ¬ Forces M (.or ψ B) v' b := by
          intro hs
          have hs' : Forces M ψ v' b ∨ Forces M B v' b := hs
          exact hs'.elim hvψ hB
        refine ⟨.or ψ B, ⟨hb, hBb⟩, ⟨hf, hBf⟩, hB', ?_⟩
        cases hcase with
        | inl hl =>
          refine Or.inl ?_
          intro w' hw' hle
          cases List.mem_cons.mp hw' with
          | inl e => rw [e]; exact Or.inl hqψ
          | inr hm => exact Or.inr (hl w' hm hle)
        | inr hA =>
          obtain ⟨A, hAb, hAf, hA, hl⟩ := hA
          refine Or.inr ⟨A, hAb, hAf, hA, ?_⟩
          intro w' hw' hle hAw
          cases List.mem_cons.mp hw' with
          | inl e => rw [e]; exact Or.inl hqψ
          | inr hm => exact Or.inr (hl w' hm hle hAw)
      | inr h1 =>
        obtain ⟨φ, hb, hf, hvφ, hqφ⟩ := exists_sep h1
        refine ⟨B, hBb, hBf, hB, ?_⟩
        cases hcase with
        | inl hl =>
          refine Or.inr ⟨φ, hb, hf, hvφ, ?_⟩
          intro w' hw' hle hAw
          cases List.mem_cons.mp hw' with
          | inl e => rw [e] at hAw; exact (hqφ hAw).elim
          | inr hm => exact hl w' hm hle
        | inr hA =>
          obtain ⟨A, hAb, hAf, hA, hl⟩ := hA
          refine Or.inr ⟨.and φ A, ⟨hb, hAb⟩, ⟨hf, hAf⟩, ⟨hvφ, hA⟩, ?_⟩
          intro w' hw' hle hAw
          have hAw' : Forces K φ w' a ∧ Forces K A w' a := hAw
          cases List.mem_cons.mp hw' with
          | inl e => rw [e] at hAw'; exact (hqφ hAw'.1).elim
          | inr hm => exact hl w' hm hle hAw'.2

theorem sep_ex {K M : Model.{v, u} σ} {p n : Nat} {S : Fin k → Prop} (w : K.W)
    (a' : Fin k → K.D) (v : M.W) (b : Fin k → M.D) (i : Fin k) (l : List M.D)
    (h : ∀ d, d ∈ l → M.dom v d → ¬ Pres K M p n S w a' v (upd b i d)) :
    (∀ d, d ∈ l → ¬ M.dom v d) ∨
    ∃ A : Formula σ k, A.BoundLE p n ∧ A.FVIn S ∧ Forces K A w a' ∧
      ∀ d, d ∈ l → M.dom v d → ¬ Forces M A v (upd b i d) := by
  induction l with
  | nil => exact Or.inl (fun d hd => by cases hd)
  | cons q l ih =>
    have ih' := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    cases Classical.em (M.dom v q) with
    | inl hq =>
      obtain ⟨φ, hb, hf, hwφ, hqφ⟩ := exists_sep (h q List.mem_cons_self hq)
      cases ih' with
      | inl hnone =>
        refine Or.inr ⟨φ, hb, hf, hwφ, ?_⟩
        intro d hd hdom hs
        cases List.mem_cons.mp hd with
        | inl e => rw [e] at hs; exact hqφ hs
        | inr hm => exact hnone d hm hdom
      | inr hA =>
        obtain ⟨A, hAb, hAf, hA, hl⟩ := hA
        refine Or.inr ⟨.and φ A, ⟨hb, hAb⟩, ⟨hf, hAf⟩, ⟨hwφ, hA⟩, ?_⟩
        intro d hd hdom hs
        have hs' : Forces M φ v (upd b i d) ∧ Forces M A v (upd b i d) := hs
        cases List.mem_cons.mp hd with
        | inl e => rw [e] at hs'; exact hqφ hs'.1
        | inr hm => exact hl d hm hdom hs'.2
    | inr hq =>
      cases ih' with
      | inl hnone =>
        refine Or.inl ?_
        intro d hd hdom
        cases List.mem_cons.mp hd with
        | inl e => rw [e] at hdom; exact hq hdom
        | inr hm => exact hnone d hm hdom
      | inr hA =>
        obtain ⟨A, hAb, hAf, hA, hl⟩ := hA
        refine Or.inr ⟨A, hAb, hAf, hA, ?_⟩
        intro d hd hdom hs
        cases List.mem_cons.mp hd with
        | inl e => rw [e] at hdom; exact hq hdom
        | inr hm => exact hl d hm hdom hs

theorem sep_all {K M : Model.{v, u} σ} {p n : Nat} {S : Fin k → Prop} (w : K.W)
    (a : Fin k → K.D) (i : Fin k) (v' : M.W) (b' : Fin k → M.D) (l : List (K.W × K.D))
    (h : ∀ q, q ∈ l → K.le w q.1 → K.dom q.1 q.2 →
      ¬ Pres K M p n S q.1 (upd a i q.2) v' b') :
    (∀ q, q ∈ l → ¬ (K.le w q.1 ∧ K.dom q.1 q.2)) ∨
    ∃ B : Formula σ k, B.BoundLE p n ∧ B.FVIn S ∧ ¬ Forces M B v' b' ∧
      ∀ q, q ∈ l → K.le w q.1 → K.dom q.1 q.2 → Forces K B q.1 (upd a i q.2) := by
  induction l with
  | nil => exact Or.inl (fun q hq => by cases hq)
  | cons r l ih =>
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    cases Classical.em (K.le w r.1 ∧ K.dom r.1 r.2) with
    | inl hr =>
      obtain ⟨ψ, hb, hf, hrψ, hvψ⟩ := exists_sep (h r List.mem_cons_self hr.1 hr.2)
      cases ih' with
      | inl hnone =>
        refine Or.inr ⟨ψ, hb, hf, hvψ, ?_⟩
        intro q hq hle hdom
        cases List.mem_cons.mp hq with
        | inl e => rw [e]; exact hrψ
        | inr hm => exact absurd ⟨hle, hdom⟩ (hnone q hm)
      | inr hB =>
        obtain ⟨B, hBb, hBf, hB, hl⟩ := hB
        refine Or.inr ⟨.or ψ B, ⟨hb, hBb⟩, ⟨hf, hBf⟩, ?_, ?_⟩
        · intro hs
          have hs' : Forces M ψ v' b' ∨ Forces M B v' b' := hs
          exact hs'.elim hvψ hB
        · intro q hq hle hdom
          cases List.mem_cons.mp hq with
          | inl e => rw [e]; exact Or.inl hrψ
          | inr hm => exact Or.inr (hl q hm hle hdom)
    | inr hr =>
      cases ih' with
      | inl hnone =>
        refine Or.inl ?_
        intro q hq hqr
        cases List.mem_cons.mp hq with
        | inl e => rw [e] at hqr; exact hr hqr
        | inr hm => exact hnone q hm hqr
      | inr hB =>
        obtain ⟨B, hBb, hBf, hB, hl⟩ := hB
        refine Or.inr ⟨B, hBb, hBf, hB, ?_⟩
        intro q hq hle hdom
        cases List.mem_cons.mp hq with
        | inl e =>
          have hqr : K.le w q.1 ∧ K.dom q.1 q.2 := ⟨hle, hdom⟩
          rw [e] at hqr
          exact (hr hqr).elim
        | inr hm => exact hl q hm hle hdom

theorem pres_atom {K M : Model.{v, u} σ} {p n : Nat} {S : Fin k → Prop} {w : K.W}
    {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} (h : Pres K M p n S w a v b) :
    AtomPres K M S w a v b :=
  ⟨fun hs => h .fls True.intro True.intro hs,
    fun i j hi hj hs => h (.eq i j) True.intro ⟨hi, hj⟩ hs,
    fun R t ht hs => h (.rel R t) True.intro ht hs⟩

theorem pres_ex {K M : Model.{v, u} σ} (lE : List M.D) (hE : ∀ d, d ∈ lE) {p n : Nat}
    {S : Fin k → Prop} {w : K.W} {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D}
    (h : Pres K M p (n + 1) S w a v b) (i : Fin k) (c : K.D) (hc : K.dom w c) :
    ∃ d, M.dom v d ∧ Pres K M p n (ins i S) w (upd a i c) v (upd b i d) := by
  apply Classical.byContradiction
  intro hno
  cases sep_ex (p := p) (n := n) (S := ins i S) w (upd a i c) v b i lE
      (fun d _ hd hp => hno ⟨d, hd, hp⟩) with
  | inl hnone =>
    obtain ⟨d, hd⟩ := M.dom_nonempty v
    exact hnone d (hE d) hd
  | inr hA =>
    obtain ⟨A, hb, hf, hA, hl⟩ := hA
    have hK : Forces K (.ex i A) w a := ⟨c, hc, hA⟩
    obtain ⟨d, hd, hF⟩ := h (.ex i A) ⟨n, rfl, hb⟩ hf hK
    exact hl d (hE d) hd hF

theorem pres_all {K M : Model.{v, u} σ} (lW : List K.W) (hW : ∀ w, w ∈ lW) (lD : List K.D)
    (hD : ∀ c, c ∈ lD) {p n : Nat} {S : Fin k → Prop} {w : K.W} {a : Fin k → K.D} {v : M.W}
    {b : Fin k → M.D} (h : Pres K M p (n + 1) S w a v b) (i : Fin k) (v' : M.W)
    (hv : M.le v v') (d : M.D) (hd : M.dom v' d) :
    ∃ w' c, K.le w w' ∧ K.dom w' c ∧
      Pres K M p n (ins i S) w' (upd a i c) v' (upd b i d) := by
  apply Classical.byContradiction
  intro hno
  have hpairs : ∀ q : K.W × K.D, q ∈ lW.flatMap (fun x => lD.map (fun y => (x, y))) :=
    fun q => List.mem_flatMap.mpr ⟨q.1, hW q.1, List.mem_map.mpr ⟨q.2, hD q.2, rfl⟩⟩
  cases sep_all (p := p) (n := n) (S := ins i S) w a i v' (upd b i d)
      (lW.flatMap (fun x => lD.map (fun y => (x, y))))
      (fun q _ hle hdom hp => hno ⟨q.1, q.2, hle, hdom, hp⟩) with
  | inl hnone =>
    obtain ⟨c, hc⟩ := K.dom_nonempty w
    exact hnone (w, c) (hpairs (w, c)) ⟨K.le_refl w, hc⟩
  | inr hB =>
    obtain ⟨B, hb, hf, hB, hl⟩ := hB
    have hK : Forces K (.all i B) w a :=
      fun w' hle c hc => hl (w', c) (hpairs (w', c)) hle hc
    exact hB (h (.all i B) ⟨n, rfl, hb⟩ hf hK v' hv d hd)

theorem pres_world {K M : Model.{v, u} σ} (lW : List K.W) (hW : ∀ w, w ∈ lW) {p n : Nat}
    {S : Fin k → Prop} {w : K.W} {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D}
    (h : Pres K M (p + 1) n S w a v b) (v' : M.W) (hv : M.le v v')
    (hnt : ¬ Triv M n S v' b) :
    ∃ w', K.le w w' ∧ Pres M K p n S v' b w' a ∧ Pres K M p n S w' a v' b := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨B, hBb, hBf, hB, hcase⟩ := sep_imp (p := p) w a v' b hnt lW
    (fun w' _ hle hp => hno ⟨w', hle, hp.1, hp.2⟩)
  cases hcase with
  | inl hl =>
    have hK : Forces K B w a := hl w (hW w) (K.le_refl w)
    have hM : Forces M B v b := h B (Formula.BoundLE.mono B (Nat.le_succ p) hBb) hBf hK
    exact hB (Forces.mono M B b hv hM)
  | inr hA =>
    obtain ⟨A, hAb, hAf, hA, hl⟩ := hA
    have hK : Forces K (.imp A B) w a := fun w' hle hAw => hl w' (hW w') hle hAw
    have hM : Forces M (.imp A B) v b := h (.imp A B) ⟨p, rfl, hAb, hBb⟩ ⟨hAf, hBf⟩ hK
    exact hB (hM v' hv hA)

theorem wins_of_pres {K M : Model.{v, u} σ} (lW : List K.W) (hW : ∀ w, w ∈ lW)
    (lD : List K.D) (hD : ∀ c, c ∈ lD) (lV : List M.W) (hV : ∀ v, v ∈ lV) (lE : List M.D)
    (hE : ∀ d, d ∈ lE) : ∀ p : Nat,
      (∀ (n : Nat) (S : Fin k → Prop) (w : K.W) (a : Fin k → K.D) (v : M.W) (b : Fin k → M.D),
        Pres K M p n S w a v b → Wins p K M n S w a v b) ∧
      (∀ (n : Nat) (S : Fin k → Prop) (v : M.W) (b : Fin k → M.D) (w : K.W) (a : Fin k → K.D),
        Pres M K p n S v b w a → Wins p M K n S v b w a) := by
  intro p
  induction p with
  | zero =>
    constructor
    · exact level_intro (Wc := wcTrue) (Pres K M 0) (fun _ _ _ _ _ _ h => pres_atom h)
        (fun _ _ _ _ _ _ _ => True.intro)
        (fun _ _ _ _ _ _ h i c hc => pres_ex lE hE h i c hc)
        (fun _ _ _ _ _ _ h i v' hv d hd => pres_all lW hW lD hD h i v' hv d hd)
    · exact level_intro (Wc := wcTrue) (Pres M K 0) (fun _ _ _ _ _ _ h => pres_atom h)
        (fun _ _ _ _ _ _ _ => True.intro)
        (fun _ _ _ _ _ _ h i c hc => pres_ex lD hD h i c hc)
        (fun _ _ _ _ _ _ h i v' hv d hd => pres_all lV hV lE hE h i v' hv d hd)
  | succ p ih =>
    constructor
    · exact level_intro (Wc := wcStep (Wins p)) (Pres K M (p + 1))
        (fun _ _ _ _ _ _ h => pres_atom h)
        (fun n S w a v b h v' hv hnt => by
          obtain ⟨w', hw, h2, h1⟩ := pres_world lW hW h v' hv hnt
          exact ⟨w', hw, ih.2 n S v' b w' a h2, ih.1 n S w' a v' b h1⟩)
        (fun _ _ _ _ _ _ h i c hc => pres_ex lE hE h i c hc)
        (fun _ _ _ _ _ _ h i v' hv d hd => pres_all lW hW lD hD h i v' hv d hd)
    · exact level_intro (Wc := wcStep (Wins p)) (Pres M K (p + 1))
        (fun _ _ _ _ _ _ h => pres_atom h)
        (fun n S v b w a h w' hw hnt => by
          obtain ⟨v', hv, h2, h1⟩ := pres_world lV hV h w' hw hnt
          exact ⟨v', hv, ih.1 n S w' a v' b h2, ih.2 n S v' b w' a h1⟩)
        (fun _ _ _ _ _ _ h i c hc => pres_ex lD hD h i c hc)
        (fun _ _ _ _ _ _ h i v' hv d hd => pres_all lV hV lE hE h i v' hv d hd)

variable {K M : Model.{v, u} σ}

theorem Pres.wins (hK : K.IsFinite) (hM : M.IsFinite) {p n : Nat} {S : Fin k → Prop}
    {w : K.W} {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} (h : Pres K M p n S w a v b) :
    Wins p K M n S w a v b := by
  obtain ⟨⟨lW, hW⟩, ⟨lD, hD⟩⟩ := hK
  obtain ⟨⟨lV, hV⟩, ⟨lE, hE⟩⟩ := hM
  exact (wins_of_pres lW hW lD hD lV hV lE hE p).1 n S w a v b h

theorem wins_iff_pres (hK : K.IsFinite) (hM : M.IsFinite) {p n : Nat} {S : Fin k → Prop}
    {w : K.W} {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} :
    Wins p K M n S w a v b ↔ Pres K M p n S w a v b :=
  ⟨Wins.pres, Pres.wins hK hM⟩

theorem wins_both_iff (hK : K.IsFinite) (hM : M.IsFinite) {p n : Nat} {S : Fin k → Prop}
    {w : K.W} {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} :
    (Wins p K M n S w a v b ∧ Wins p M K n S v b w a) ↔
      ∀ φ : Formula σ k, φ.BoundLE p n → φ.FVIn S → (Forces K φ w a ↔ Forces M φ v b) :=
  ⟨fun h φ hb hf => ⟨h.1.pres φ hb hf, h.2.pres φ hb hf⟩,
    fun h => ⟨Pres.wins hK hM (fun φ hb hf => (h φ hb hf).mp),
      Pres.wins hM hK (fun φ hb hf => (h φ hb hf).mpr)⟩⟩

end Pebbles
