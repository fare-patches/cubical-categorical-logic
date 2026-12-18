{-
  A comparison acts on marks. Its action on the chosen states gives
  the path of functors, and uniqueness over each state supplies the
  square relating that path to the left triangle of the comparison.
-}
module Cubical.Categories.Span.Section.Preservation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Span
open import Cubical.Categories.Span.Map
open import Cubical.Categories.Span.Section
open import Cubical.Categories.Span.Section.Marking

open Span
open SpanMap
open SpanSection
open Marking
open Functor

module _ {ℓ ℓ'} {A B : Category ℓ ℓ'} {S T : Span A B ℓ ℓ'}
         {s : SpanSection S} {t : SpanSection T} (M : Marking s) (N : Marking t)
         (m : SpanMap S T) where
  Action = (x : Category.ob (S .apex)) → M .Mark x → N .Mark (m .map ⟅ x ⟆)

  Respects : Action → Type (ℓ-max ℓ ℓ')
  Respects k = ∀ x y (u : M .Mark x) (v : M .Mark y) f →
    M .Edge u v f → N .Edge (k x u) (k y v) (m .map .F-hom f)

  respectsProp : ∀ k → isProp (Respects k)
  respectsProp k p q i x y u v f h =
    N .prop _ _ _ (p x y u v f h) (q x y u v f h) i

  Preserves = Σ Action Respects

  module _ (k : Preserves) where
    private
      l = (inclusion s ⋆S m) .leg₁
      path = λ (a : Category.ob A) → N .unique a
        (m .map ⟅ s .σ ⟅ a ⟆ ⟆ , k .fst _ (M .pick a) , λ i → l i ⟅ a ⟆)
        (t .σ ⟅ a ⟆ , N .pick a , λ i → t .law i ⟅ a ⟆)

      onEffect : ∀ {a b} (f : A [ a , b ]) → PathP
        (λ i → T .apex [ path a i .fst , path b i .fst ])
        (m .map .F-hom (s .σ .F-hom f)) (t .σ .F-hom f)
      onEffect {a} {b} f = toPathP (N .faithful _ _ mark (N .chosen f) imageEq)
        where
        h = transport-filler (λ i → T .apex [ path a i .fst , path b i .fst ])
              (m .map .F-hom (s .σ .F-hom f))
        mark = transport (λ i → N .Edge (path a i .snd .fst)
          (path b i .snd .fst) (h i)) (k .snd _ _ _ _ _ (M .chosen f))
        image = transport (λ i → PathP
          (λ j → A [ path a i .snd .snd j , path b i .snd .snd j ])
          (T .left .F-hom (h i)) f) (λ j → l j .F-hom f)
        -- Both paths end at f over the very same pair of object paths.
        imageEq = sym (fromPathP (symP image)) ∙ fromPathP
          (symP (λ j → t .law j .F-hom f))

    preservesSection : PreservesSection s t m
    preservesSection .fst = Functor≡ (λ a i → path a i .fst) onEffect
    preservesSection .snd = FunctorSquare l (t .law)
      (λ i → T .left ∘F preservesSection .fst i) refl
      (λ i j a → path a i .snd .snd j)

  -- Conversely, transport the target marks along a comparison.
  module _ (p : PreservesSection s t m) where
    private
      L = S .left
      F = m .map
      start = λ (a : Category.ob A) → transport-filler
        (λ i → N .Mark (p .fst (~ i) ⟅ a ⟆)) (N .pick a)
      route = λ (x : Category.ob (S .apex)) (u : M .Mark x) →
        M .unique (L ⟅ x ⟆)
          (s .σ ⟅ L ⟅ x ⟆ ⟆ , M .pick _ , λ i → s .law i ⟅ L ⟅ x ⟆ ⟆)
          (x , u , refl)
      carry = λ (x : Category.ob (S .apex)) (u : M .Mark x) →
        transport-filler (λ i → N .Mark (F ⟅ route x u i .fst ⟆))
          (start (L ⟅ x ⟆) i1)

    onMarks : Preserves
    onMarks .fst x u = carry x u i1
    onMarks .snd x y u v f e =
      subst (N .Edge (carry x u i1) (carry y v i1))
        (cong (F .F-hom) eq) result
      where
      g = L .F-hom f
      a = L ⟅ x ⟆
      b = L ⟅ y ⟆
      r = route x u
      q = route y v
      h = transport-filler (λ i → S .apex [ r i .fst , q i .fst ])
            (s .σ .F-hom g)
      image = transport (λ i → PathP
        (λ j → A [ r i .snd .snd j , q i .snd .snd j ])
        (L .F-hom (h i)) g) (λ j → s .law j .F-hom g)
      marked = transport (λ i → M .Edge (r i .snd .fst) (q i .snd .fst)
        (h i)) (M .chosen g)
      eq = M .faithful u v marked e image
      first = transport (λ i → N .Edge (start a i) (start b i)
        (p .fst (~ i) .F-hom g)) (N .chosen g)
      result = transport (λ i → N .Edge (carry x u i) (carry y v i)
        (F .F-hom (h i))) first
