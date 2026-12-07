import Pebbles.Corollaries

namespace Pebbles

universe v u

variable {σ : Voc.{v}} {k : Nat}

theorem wins_zero_of_atomPres {K M : Model.{v, u} σ} {w : K.W} {v : M.W}
    (h : ∀ (S : Fin k → Prop) (a : Fin k → K.D) (b : Fin k → M.D) v', M.le v v' →
      AtomPres K M S w a v' b) :
    ∀ (n : Nat) (S : Fin k → Prop) (a : Fin k → K.D) (b : Fin k → M.D),
      Wins 0 K M n S w a v b := by
  intro n S a b
  exact level_intro (Wc := wcTrue)
    (fun _ _ w0 _ v0 _ => ∀ (S : Fin k → Prop) (a : Fin k → K.D) (b : Fin k → M.D) v',
      M.le v0 v' → AtomPres K M S w0 a v' b)
    (fun _ S w0 a0 v0 b0 hI => hI S a0 b0 v0 (M.le_refl v0))
    (fun _ _ _ _ _ _ _ => True.intro)
    (fun _ _ _ _ v0 _ hI _ _ _ => by
      obtain ⟨d, hd⟩ := M.dom_nonempty v0
      exact ⟨d, hd, hI⟩)
    (fun _ _ w0 _ _ _ hI _ _ hv _ _ => by
      obtain ⟨c, hc⟩ := K.dom_nonempty w0
      exact ⟨w0, c, K.le_refl w0, hc, fun S a b v'' hv' => hI S a b v'' (M.le_trans hv hv')⟩)
    n S w a v b h

namespace Examples

abbrev voc : Voc.{0} where
  Rel := Unit
  ar := fun _ => 0

abbrev p (k : Nat) : Formula voc k := .rel () (fun j => j.elim0)

abbrev chain : Model.{0, 0} voc where
  W := Bool
  le := fun x y => x = false ∨ y = true
  le_refl := fun x => by cases x with
    | false => exact Or.inl rfl
    | true => exact Or.inr rfl
  le_trans := fun {x y z} h1 h2 => by
    cases h1 with
    | inl e => exact Or.inl e
    | inr e =>
      cases h2 with
      | inl e2 => rw [e] at e2; cases e2
      | inr e2 => exact Or.inr e2
  D := Unit
  dom := fun _ _ => True
  dom_mono := fun _ _ h => h
  dom_nonempty := fun _ => ⟨(), True.intro⟩
  eqv := fun _ c d => c = d
  eqv_refl := fun _ _ => rfl
  eqv_symm := fun h => h.symm
  eqv_trans := fun h1 h2 => h1.trans h2
  eqv_mono := fun _ _ _ h => h
  rel := fun _ w _ => w = true
  rel_mono := fun _ {w w'} _ h hw => by
    cases h with
    | inl e => rw [e] at hw; cases hw
    | inr e => exact e
  rel_congr := fun _ _ _ _ _ h => h
  abn := fun _ => False
  abn_mono := fun _ h => h

abbrev point : Model.{0, 0} voc where
  W := Unit
  le := fun _ _ => True
  le_refl := fun _ => True.intro
  le_trans := fun _ _ => True.intro
  D := Unit
  dom := fun _ _ => True
  dom_mono := fun _ _ h => h
  dom_nonempty := fun _ => ⟨(), True.intro⟩
  eqv := fun _ c d => c = d
  eqv_refl := fun _ _ => rfl
  eqv_symm := fun h => h.symm
  eqv_trans := fun h1 h2 => h1.trans h2
  eqv_mono := fun _ _ _ h => h
  rel := fun _ _ _ => True
  rel_mono := fun _ {_ _} _ _ h => h
  rel_congr := fun _ _ _ _ _ h => h
  abn := fun _ => False
  abn_mono := fun _ h => h

theorem chain_to_point (q k n : Nat) (S : Fin k → Prop) (a : Fin k → Unit) (b : Fin k → Unit) :
    Wins q chain point n S (false : Bool) a () b := by
  refine wins_of_backForth q chain point (fun _ _ _ _ _ _ => True) (fun _ _ _ _ w _ => w = true)
    ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ n S false a () b True.intro
  · intro n S w a v b _
    exact ⟨fun x => x, fun _ _ _ _ _ => rfl, fun _ _ _ _ => True.intro⟩
  · intro n S w a v b _ v' _ _
    exact ⟨true, Or.inr rfl, rfl, True.intro⟩
  · intro n S w a v b _ i c _
    exact ⟨(), True.intro, True.intro⟩
  · intro n S w a v b _ i v' _ d _
    exact ⟨w, (), chain.le_refl w, True.intro, True.intro⟩
  · intro n S v b w a hz
    exact ⟨fun x => x, fun _ _ _ _ _ => rfl, fun _ _ _ _ => hz⟩
  · intro n S v b w a hz w' hw _
    refine ⟨(), True.intro, True.intro, ?_⟩
    cases hw with
    | inl e => rw [e] at hz; cases hz
    | inr e => exact e
  · intro n S v b w a hz i d _
    exact ⟨(), True.intro, hz⟩
  · intro n S v b w a hz i w' hw c _
    refine ⟨(), (), True.intro, True.intro, ?_⟩
    cases hw with
    | inl e => rw [e] at hz; cases hz
    | inr e => exact e

theorem not_point_to_chain (q k n : Nat) (S : Fin k → Prop) (a b : Fin k → Unit) :
    ¬ Wins q point chain n S () a (false : Bool) b := by
  intro h
  have hp : (false : Bool) = true := (Wins.atom h).2.2 () (fun j => j.elim0) (fun j => j.elim0)
    True.intro
  exact Bool.noConfusion hp

abbrev bare : Model.{0, 0} voc where
  W := Unit
  le := fun _ _ => True
  le_refl := fun _ => True.intro
  le_trans := fun _ _ => True.intro
  D := Unit
  dom := fun _ _ => True
  dom_mono := fun _ _ h => h
  dom_nonempty := fun _ => ⟨(), True.intro⟩
  eqv := fun _ c d => c = d
  eqv_refl := fun _ _ => rfl
  eqv_symm := fun h => h.symm
  eqv_trans := fun h1 h2 => h1.trans h2
  eqv_mono := fun _ _ _ h => h
  rel := fun _ _ _ => False
  rel_mono := fun _ {_ _} _ _ h => h
  rel_congr := fun _ _ _ _ _ h => h
  abn := fun _ => False
  abn_mono := fun _ h => h

theorem zero_moves (k n : Nat) (S : Fin k → Prop) (a b : Fin k → Unit) :
    Wins 0 (bare) chain n S () a (false : Bool) b :=
  wins_zero_of_atomPres (K := bare) (M := chain)
    (fun _ _ _ _ _ => ⟨fun x => x, fun _ _ _ _ _ => rfl, fun _ _ _ hr => False.elim hr⟩) n S a b

theorem not_one_move (k n : Nat) (S : Fin k → Prop) (a b : Fin k → Unit) :
    ¬ Wins 1 (bare) chain n S () a (false : Bool) b := by
  intro h
  have hL : Forces (bare) (.imp (p k) .fls) () a := fun _ _ hp => False.elim hp
  have hR : Forces chain (.imp (p k) .fls) (false : Bool) b :=
    h.pres (.imp (p k) .fls) ⟨0, rfl, True.intro, True.intro⟩ ⟨fun j => j.elim0, True.intro⟩ hL
  exact hR true (Or.inr rfl) (rfl : (true : Bool) = true)

inductive Node where
  | root | yes | no

abbrev fork : Model.{0, 0} voc where
  W := Node
  le := fun x y => x = Node.root ∨ x = y
  le_refl := fun _ => Or.inr rfl
  le_trans := fun {x y z} h1 h2 => by
    cases h1 with
    | inl e => exact Or.inl e
    | inr e => rw [e]; exact h2
  D := Unit
  dom := fun _ _ => True
  dom_mono := fun _ _ h => h
  dom_nonempty := fun _ => ⟨(), True.intro⟩
  eqv := fun _ c d => c = d
  eqv_refl := fun _ _ => rfl
  eqv_symm := fun h => h.symm
  eqv_trans := fun h1 h2 => h1.trans h2
  eqv_mono := fun _ _ _ h => h
  rel := fun _ w _ => w = Node.yes
  rel_mono := fun _ {w w'} _ h hw => by
    cases h with
    | inl e => rw [e] at hw; cases hw
    | inr e => rw [← e]; exact hw
  rel_congr := fun _ _ _ _ _ h => h
  abn := fun _ => False
  abn_mono := fun _ h => h

theorem nnp_chain (k : Nat) (a : Fin k → Unit) :
    Forces chain (.imp (.imp (p k) .fls) .fls) (false : Bool) a :=
  fun _ _ h => h true (Or.inr rfl) (rfl : (true : Bool) = true)

theorem nnp_not_fork (k : Nat) (b : Fin k → Unit) :
    ¬ Forces fork (.imp (.imp (p k) .fls) .fls) Node.root b := by
  intro h
  refine h Node.no (Or.inl rfl) ?_
  intro w' hw hp
  have hp' : w' = Node.yes := hp
  cases hw with
  | inl e => cases e
  | inr e => rw [hp'] at e; cases e

theorem cf0 {w : Bool} {v : Node} (h : w = true → v = Node.yes) (n : Nat) (S : Fin k → Prop)
    (a b : Fin k → Unit) : Wins 0 chain fork n S w a v b :=
  wins_zero_of_atomPres (K := chain) (M := fork)
    (fun _ _ _ v' hv => ⟨fun x => x, fun _ _ _ _ _ => rfl, fun _ _ _ hr => by
      have e : v = Node.yes := h hr
      have hv' : v = Node.root ∨ v = v' := hv
      cases hv' with
      | inl e2 => rw [e] at e2; cases e2
      | inr e2 => rw [← e2]; exact e⟩) n S a b

theorem fc0 {v : Node} {w : Bool} (h : v = Node.yes → w = true) (n : Nat) (S : Fin k → Prop)
    (b a : Fin k → Unit) : Wins 0 fork chain n S v b w a :=
  wins_zero_of_atomPres (K := fork) (M := chain)
    (fun _ _ _ w' hw => ⟨fun x => x, fun _ _ _ _ _ => rfl, fun _ _ _ hr => by
      have e : w = true := h hr
      have hw' : w = false ∨ w' = true := hw
      cases hw' with
      | inl e2 => rw [e] at e2; cases e2
      | inr e2 => exact e2⟩) n S b a

theorem pick {w : Bool} {v v' : Node} (hI : w = true ↔ v = Node.yes)
    (hv : v = Node.root ∨ v = v') :
    ∃ w' : Bool, (w = false ∨ w' = true) ∧ (w' = true ↔ v' = Node.yes) := by
  cases v' with
  | yes => exact ⟨true, Or.inr rfl, fun _ => rfl, fun _ => rfl⟩
  | root =>
    have hvn : v ≠ Node.yes := by
      intro x
      cases hv with
      | inl e => rw [e] at x; cases x
      | inr e => rw [e] at x; cases x
    have hw : w = false := by
      cases w with
      | false => rfl
      | true => exact absurd (hI.mp rfl) hvn
    exact ⟨false, Or.inl hw, fun e => (by cases e), fun e => (by cases e)⟩
  | no =>
    have hvn : v ≠ Node.yes := by
      intro x
      cases hv with
      | inl e => rw [e] at x; cases x
      | inr e => rw [e] at x; cases x
    have hw : w = false := by
      cases w with
      | false => rfl
      | true => exact absurd (hI.mp rfl) hvn
    exact ⟨false, Or.inl hw, fun e => (by cases e), fun e => (by cases e)⟩

theorem one_move (k n : Nat) (S : Fin k → Prop) (a b : Fin k → Unit) :
    Wins 1 chain fork n S (false : Bool) a Node.root b :=
  level_intro (Wc := wcStep (Wins 0)) (K := chain) (M := fork)
    (fun _ _ w _ v _ => (w = true ↔ v = Node.yes))
    (fun _ _ _ _ _ _ hI => ⟨fun x => x, fun _ _ _ _ _ => rfl, fun _ _ _ hr => hI.mp hr⟩)
    (fun n S _ a _ b hI _ hv _ => by
      obtain ⟨w', hw, hI'⟩ := pick hI hv
      exact ⟨w', hw, fc0 hI'.mpr n S b a, cf0 hI'.mp n S a b⟩)
    (fun _ _ _ _ _ _ hI _ _ _ => ⟨(), True.intro, hI⟩)
    (fun _ _ _ _ _ _ hI _ _ hv _ _ => by
      obtain ⟨w', hw, hI'⟩ := pick hI hv
      exact ⟨w', (), hw, True.intro, hI'⟩)
    n S false a Node.root b ⟨fun e => (by cases e), fun e => (by cases e)⟩

theorem not_two_moves (k n : Nat) (S : Fin k → Prop) (a b : Fin k → Unit) :
    ¬ Wins 2 chain fork n S (false : Bool) a Node.root b := by
  intro h
  exact nnp_not_fork k b
    (h.pres (.imp (.imp (p k) .fls) .fls) ⟨1, rfl, ⟨0, rfl, True.intro, True.intro⟩, True.intro⟩
      ⟨⟨fun j => j.elim0, True.intro⟩, True.intro⟩ (nnp_chain k a))

abbrev voc0 : Voc.{0} where
  Rel := Empty
  ar := fun e => nomatch e

theorem bool_le_refl (x : Bool) : x = false ∨ x = true := by
  cases x with
  | false => exact Or.inl rfl
  | true => exact Or.inr rfl

theorem bool_le_trans {x y z : Bool} (h1 : x = false ∨ y = true) (h2 : y = false ∨ z = true) :
    x = false ∨ z = true := by
  cases h1 with
  | inl e => exact Or.inl e
  | inr e =>
    cases h2 with
    | inl e2 => rw [e] at e2; cases e2
    | inr e2 => exact Or.inr e2

abbrev grow : Model.{0, 0} voc0 where
  W := Bool
  le := fun x y => x = false ∨ y = true
  le_refl := bool_le_refl
  le_trans := bool_le_trans
  D := Bool
  dom := fun w c => c = true ∨ w = true
  dom_mono := fun {w w'} c h hc => by
    cases hc with
    | inl e => exact Or.inl e
    | inr e =>
      cases h with
      | inl e2 => rw [e] at e2; cases e2
      | inr e2 => exact Or.inr e2
  dom_nonempty := fun _ => ⟨true, Or.inl rfl⟩
  eqv := fun _ c d => c = d
  eqv_refl := fun _ _ => rfl
  eqv_symm := fun h => h.symm
  eqv_trans := fun h1 h2 => h1.trans h2
  eqv_mono := fun _ _ _ h => h
  rel := fun e => nomatch e
  rel_mono := fun e => nomatch e
  rel_congr := fun e => nomatch e
  abn := fun _ => False
  abn_mono := fun _ h => h

abbrev single : Model.{0, 0} voc0 where
  W := Unit
  le := fun _ _ => True
  le_refl := fun _ => True.intro
  le_trans := fun _ _ => True.intro
  D := Unit
  dom := fun _ _ => True
  dom_mono := fun _ _ h => h
  dom_nonempty := fun _ => ⟨(), True.intro⟩
  eqv := fun _ c d => c = d
  eqv_refl := fun _ _ => rfl
  eqv_symm := fun h => h.symm
  eqv_trans := fun h1 h2 => h1.trans h2
  eqv_mono := fun _ _ _ h => h
  rel := fun e => nomatch e
  rel_mono := fun e => nomatch e
  rel_congr := fun e => nomatch e
  abn := fun _ => False
  abn_mono := fun _ h => h

abbrev allEqual : Formula voc0 2 := .all 0 (.all 1 (.eq 0 1))

theorem spoiler_two_pebbles (q : Nat) (a : Fin 2 → Bool) (b : Fin 2 → Unit) :
    ¬ Wins q single grow 2 (fun _ => False) () b (false : Bool) a := by
  intro h
  have h0 := wins_mono (Nat.zero_le q) h
  have hM : Forces single allEqual () b := fun _ _ _ _ _ _ _ _ => rfl
  have hK : Forces grow allEqual (false : Bool) a :=
    h0.pres allEqual ⟨1, rfl, 0, rfl, True.intro⟩
      ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩ hM
  have e := hK true (Or.inr rfl) true (Or.inl rfl) true (Or.inr rfl) false (Or.inr rfl)
  have e1 : upd (upd a 0 true) 1 false 0 = true := rfl
  have e2 : upd (upd a 0 true) 1 false 1 = false := rfl
  have e3 : upd (upd a 0 true) 1 false 0 = upd (upd a 0 true) 1 false 1 := e
  rw [e1, e2] at e3
  exact Bool.noConfusion e3

theorem duplicator_one_pebble (q n : Nat) (S : Fin 1 → Prop) (a : Fin 1 → Bool)
    (b : Fin 1 → Unit) : Wins q single grow n S () b (false : Bool) a := by
  have sub : ∀ i j : Fin 1, i = j := fun i j => Fin.ext (by omega)
  refine wins_of_backForth q single grow (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ => True)
    ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ n S () b false a True.intro
  · intro n S w a v b _
    exact ⟨fun x => x, fun i j _ _ _ => congrArg b (sub i j), fun e => nomatch e⟩
  · intro n S w a v b _ v' _ _
    exact ⟨(), True.intro, True.intro, True.intro⟩
  · intro n S w a v b _ i c _
    exact ⟨true, Or.inl rfl, True.intro⟩
  · intro n S w a v b _ i v' _ d _
    exact ⟨(), (), True.intro, True.intro, True.intro⟩
  · intro n S v b w a _
    exact ⟨fun x => x, fun i j _ _ _ => congrArg a (sub i j), fun e => nomatch e⟩
  · intro n S v b w a _ w' _ _
    exact ⟨v, grow.le_refl v, True.intro, True.intro⟩
  · intro n S v b w a _ i d _
    exact ⟨(), True.intro, True.intro⟩
  · intro n S v b w a _ i w' _ c _
    exact ⟨v, true, grow.le_refl v, Or.inl rfl, True.intro⟩

end Examples

end Pebbles
