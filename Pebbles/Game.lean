import Pebbles.Model

namespace Pebbles

universe v u

variable {σ : Voc.{v}} {k : Nat}

abbrev Rel (K M : Model.{v, u} σ) (k : Nat) :=
  Nat → (Fin k → Prop) → K.W → (Fin k → K.D) → M.W → (Fin k → M.D) → Prop

def AtomPres (K M : Model.{v, u} σ) (S : Fin k → Prop) (w : K.W) (a : Fin k → K.D)
    (v : M.W) (b : Fin k → M.D) : Prop :=
  (K.abn w → M.abn v) ∧
  (∀ i j, S i → S j → K.eqv w (a i) (a j) → M.eqv v (b i) (b j)) ∧
  (∀ (R : σ.Rel) (t : Fin (σ.ar R) → Fin k), (∀ j, S (t j)) →
    K.rel R w (fun j => a (t j)) → M.rel R v (fun j => b (t j)))

def AtomTriv (M : Model.{v, u} σ) (S : Fin k → Prop) (v : M.W) (b : Fin k → M.D) : Prop :=
  M.abn v ∧ (∀ i j, S i → S j → M.eqv v (b i) (b j)) ∧
  (∀ (R : σ.Rel) (t : Fin (σ.ar R) → Fin k), (∀ j, S (t j)) → M.rel R v (fun j => b (t j)))

def Triv (M : Model.{v, u} σ) : Nat → (Fin k → Prop) → M.W → (Fin k → M.D) → Prop
  | 0, S, v, b => AtomTriv M S v b
  | n + 1, S, v, b => AtomTriv M S v b ∧
      ∀ i v', M.le v v' → ∀ d, M.dom v' d → Triv M n (ins i S) v' (upd b i d)

theorem Triv.atom {M : Model.{v, u} σ} {n : Nat} {S : Fin k → Prop} {v : M.W}
    {b : Fin k → M.D} (h : Triv M n S v b) : AtomTriv M S v b := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem AtomTriv.mono {M : Model.{v, u} σ} {S : Fin k → Prop} {v v' : M.W} {b : Fin k → M.D}
    (h : AtomTriv M S v b) (hv : M.le v v') : AtomTriv M S v' b :=
  ⟨M.abn_mono hv h.1, fun i j hi hj => M.eqv_mono _ _ hv (h.2.1 i j hi hj),
    fun R t ht => M.rel_mono R _ hv (h.2.2 R t ht)⟩

theorem Triv.mono {M : Model.{v, u} σ} {n : Nat} {S : Fin k → Prop} {v v' : M.W}
    {b : Fin k → M.D} (h : Triv M n S v b) (hv : M.le v v') : Triv M n S v' b := by
  cases n with
  | zero => exact AtomTriv.mono h hv
  | succ n =>
    exact ⟨AtomTriv.mono h.1 hv, fun i v'' hv' d hd => h.2 i v'' (M.le_trans hv hv') d hd⟩

theorem not_triv {M : Model.{v, u} σ} (hM : M.Intuitionistic) (n : Nat) (S : Fin k → Prop) (v : M.W)
    (b : Fin k → M.D) : ¬ Triv M n S v b :=
  fun h => hM v h.atom.1

abbrev GRel (σ : Voc.{v}) (k : Nat) :=
  ∀ (K M : Model.{v, u} σ), Nat → (Fin k → Prop) → K.W → (Fin k → K.D) → M.W →
    (Fin k → M.D) → Prop

abbrev wcTrue : GRel.{v, u} σ k := fun _ _ _ _ _ _ _ _ => True

abbrev wcStep (G : GRel.{v, u} σ k) : GRel.{v, u} σ k :=
  fun K M n S w a v b =>
    ∀ v', M.le v v' → ¬ Triv M n S v' b →
      ∃ w', K.le w w' ∧ G M K n S v' b w' a ∧ G K M n S w' a v' b

def level (Wc : GRel.{v, u} σ k) (K M : Model.{v, u} σ) :
    Nat → (Fin k → Prop) → K.W → (Fin k → K.D) → M.W → (Fin k → M.D) → Prop
  | 0, S, w, a, v, b => AtomPres K M S w a v b ∧ Wc K M 0 S w a v b
  | n + 1, S, w, a, v, b =>
      AtomPres K M S w a v b ∧ Wc K M (n + 1) S w a v b ∧
      (∀ i c, K.dom w c →
        ∃ d, M.dom v d ∧ level Wc K M n (ins i S) w (upd a i c) v (upd b i d)) ∧
      (∀ i v', M.le v v' → ∀ d, M.dom v' d →
        ∃ w' c, K.le w w' ∧ K.dom w' c ∧
          level Wc K M n (ins i S) w' (upd a i c) v' (upd b i d))

def Wins : Nat → GRel.{v, u} σ k
  | 0 => level wcTrue
  | p + 1 => level (wcStep (Wins p))

theorem level.atom {Wc : GRel.{v, u} σ k} {K M : Model.{v, u} σ} {n : Nat} {S : Fin k → Prop}
    {w : K.W} {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D}
    (h : level Wc K M n S w a v b) : AtomPres K M S w a v b := by
  cases n with
  | zero => exact h.1
  | succ n => exact h.1

theorem level.world {Wc : GRel.{v, u} σ k} {K M : Model.{v, u} σ} {n : Nat} {S : Fin k → Prop}
    {w : K.W} {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D}
    (h : level Wc K M n S w a v b) : Wc K M n S w a v b := by
  cases n with
  | zero => exact h.2
  | succ n => exact h.2.1

theorem level.ex {Wc : GRel.{v, u} σ k} {K M : Model.{v, u} σ} {n : Nat} {S : Fin k → Prop}
    {w : K.W} {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D}
    (h : level Wc K M (n + 1) S w a v b) :
    ∀ i c, K.dom w c →
      ∃ d, M.dom v d ∧ level Wc K M n (ins i S) w (upd a i c) v (upd b i d) :=
  h.2.2.1

theorem level.all {Wc : GRel.{v, u} σ k} {K M : Model.{v, u} σ} {n : Nat} {S : Fin k → Prop}
    {w : K.W} {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D}
    (h : level Wc K M (n + 1) S w a v b) :
    ∀ i v', M.le v v' → ∀ d, M.dom v' d →
      ∃ w' c, K.le w w' ∧ K.dom w' c ∧
        level Wc K M n (ins i S) w' (upd a i c) v' (upd b i d) :=
  h.2.2.2

theorem level_intro {Wc : GRel.{v, u} σ k} {K M : Model.{v, u} σ} (I : Rel K M k)
    (hA : ∀ n S w a v b, I n S w a v b → AtomPres K M S w a v b)
    (hW : ∀ n S w a v b, I n S w a v b → Wc K M n S w a v b)
    (hE : ∀ n S w a v b, I (n + 1) S w a v b → ∀ i c, K.dom w c →
      ∃ d, M.dom v d ∧ I n (ins i S) w (upd a i c) v (upd b i d))
    (hU : ∀ n S w a v b, I (n + 1) S w a v b → ∀ i v', M.le v v' → ∀ d, M.dom v' d →
      ∃ w' c, K.le w w' ∧ K.dom w' c ∧ I n (ins i S) w' (upd a i c) v' (upd b i d)) :
    ∀ n S w a v b, I n S w a v b → level Wc K M n S w a v b := by
  intro n
  induction n with
  | zero =>
    intro S w a v b h
    exact ⟨hA 0 S w a v b h, hW 0 S w a v b h⟩
  | succ n ih =>
    intro S w a v b h
    refine ⟨hA _ S w a v b h, hW _ S w a v b h, ?_, ?_⟩
    · intro i c hc
      obtain ⟨d, hd, hI⟩ := hE n S w a v b h i c hc
      exact ⟨d, hd, ih _ _ _ _ _ hI⟩
    · intro i v' hv d hd
      obtain ⟨w', c, hw, hc, hI⟩ := hU n S w a v b h i v' hv d hd
      exact ⟨w', c, hw, hc, ih _ _ _ _ _ hI⟩

theorem level_mono {Wc Wc' : GRel.{v, u} σ k} {K M : Model.{v, u} σ}
    (hm : ∀ n S w a v b, Wc K M n S w a v b → Wc' K M n S w a v b) :
    ∀ n S w a v b, level Wc K M n S w a v b → level Wc' K M n S w a v b :=
  level_intro (Wc := Wc') (level Wc K M) (fun _ _ _ _ _ _ h => level.atom h)
    (fun n S w a v b h => hm n S w a v b (level.world h)) (fun _ _ _ _ _ _ h => level.ex h)
    (fun _ _ _ _ _ _ h => level.all h)

theorem Wins.atom {p : Nat} {K M : Model.{v, u} σ} {n : Nat} {S : Fin k → Prop} {w : K.W}
    {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} (h : Wins p K M n S w a v b) :
    AtomPres K M S w a v b := by
  cases p with
  | zero => exact level.atom (Wc := wcTrue) h
  | succ p => exact level.atom (Wc := wcStep (Wins p)) h

theorem Wins.world {p : Nat} {K M : Model.{v, u} σ} {n : Nat} {S : Fin k → Prop} {w : K.W}
    {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} (h : Wins (p + 1) K M n S w a v b) :
    ∀ v', M.le v v' → ¬ Triv M n S v' b →
      ∃ w', K.le w w' ∧ Wins p M K n S v' b w' a ∧ Wins p K M n S w' a v' b :=
  level.world (Wc := wcStep (Wins p)) h

theorem Wins.ex {p : Nat} {K M : Model.{v, u} σ} {n : Nat} {S : Fin k → Prop} {w : K.W}
    {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} (h : Wins p K M (n + 1) S w a v b) :
    ∀ i c, K.dom w c →
      ∃ d, M.dom v d ∧ Wins p K M n (ins i S) w (upd a i c) v (upd b i d) := by
  cases p with
  | zero => exact level.ex (Wc := wcTrue) h
  | succ p => exact level.ex (Wc := wcStep (Wins p)) h

theorem Wins.all {p : Nat} {K M : Model.{v, u} σ} {n : Nat} {S : Fin k → Prop} {w : K.W}
    {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D} (h : Wins p K M (n + 1) S w a v b) :
    ∀ i v', M.le v v' → ∀ d, M.dom v' d →
      ∃ w' c, K.le w w' ∧ K.dom w' c ∧
        Wins p K M n (ins i S) w' (upd a i c) v' (upd b i d) := by
  cases p with
  | zero => exact level.all (Wc := wcTrue) h
  | succ p => exact level.all (Wc := wcStep (Wins p)) h

structure BackForth (K M : Model.{v, u} σ) (Z1 : Rel K M k) (Z2 : Rel M K k) : Prop where
  atom : ∀ (n : Nat) (S : Fin k → Prop) (w : K.W) (a : Fin k → K.D) (v : M.W)
    (b : Fin k → M.D), Z1 n S w a v b → AtomPres K M S w a v b
  imp : ∀ (n : Nat) (S : Fin k → Prop) (w : K.W) (a : Fin k → K.D) (v : M.W)
    (b : Fin k → M.D), Z1 n S w a v b → ∀ v', M.le v v' → ¬ Triv M n S v' b →
      ∃ w', K.le w w' ∧ Z2 n S v' b w' a ∧ Z1 n S w' a v' b
  ex : ∀ (n : Nat) (S : Fin k → Prop) (w : K.W) (a : Fin k → K.D) (v : M.W)
    (b : Fin k → M.D), Z1 (n + 1) S w a v b → ∀ i c, K.dom w c →
      ∃ d, M.dom v d ∧ Z1 n (ins i S) w (upd a i c) v (upd b i d)
  all : ∀ (n : Nat) (S : Fin k → Prop) (w : K.W) (a : Fin k → K.D) (v : M.W)
    (b : Fin k → M.D), Z1 (n + 1) S w a v b → ∀ i v', M.le v v' → ∀ d, M.dom v' d →
      ∃ w' c, K.le w w' ∧ K.dom w' c ∧ Z1 n (ins i S) w' (upd a i c) v' (upd b i d)

theorem wins_of_backForth :
    ∀ (p : Nat) (K M : Model.{v, u} σ) (Z1 : Rel K M k) (Z2 : Rel M K k), BackForth K M Z1 Z2 →
      BackForth M K Z2 Z1 → ∀ n S w a v b, Z1 n S w a v b → Wins p K M n S w a v b := by
  intro p
  induction p with
  | zero =>
    intro K M Z1 Z2 h1 _
    exact level_intro (Wc := wcTrue) Z1 h1.atom (fun _ _ _ _ _ _ _ => True.intro) h1.ex h1.all
  | succ p ih =>
    intro K M Z1 Z2 h1 h2
    exact level_intro (Wc := wcStep (Wins p)) Z1 h1.atom
      (fun n S w a v b hz v' hv hnt => by
        obtain ⟨w', hw, hz2, hz1⟩ := h1.imp n S w a v b hz v' hv hnt
        exact ⟨w', hw, ih M K Z2 Z1 h2 h1 n S v' b w' a hz2, ih K M Z1 Z2 h1 h2 n S w' a v' b hz1⟩)
      h1.ex h1.all

theorem wins_succ :
    ∀ (p : Nat) (K M : Model.{v, u} σ) n S w a v b,
      Wins (k := k) (p + 1) K M n S w a v b → Wins p K M n S w a v b := by
  intro p
  induction p with
  | zero =>
    intro K M
    exact level_mono (Wc := wcStep (Wins 0)) (Wc' := wcTrue) (fun _ _ _ _ _ _ _ => True.intro)
  | succ p ih =>
    intro K M
    exact level_mono (Wc := wcStep (Wins (p + 1))) (Wc' := wcStep (Wins p))
      (fun n S w a v b h v' hv hnt => by
        obtain ⟨w', hw, h2, h1⟩ := h v' hv hnt
        exact ⟨w', hw, ih M K n S v' b w' a h2, ih K M n S w' a v' b h1⟩)

theorem wins_mono {K M : Model.{v, u} σ} {p q : Nat} (hpq : p ≤ q) {n : Nat}
    {S : Fin k → Prop} {w : K.W} {a : Fin k → K.D} {v : M.W} {b : Fin k → M.D}
    (h : Wins q K M n S w a v b) : Wins p K M n S w a v b := by
  induction hpq with
  | refl => exact h
  | step _ ih => exact ih (wins_succ _ K M n S w a v b h)

end Pebbles
