-- Spans of functors. The middle objects agree by a path, which is
-- retained in the apex. No univalence or sethood of objects is assumed.
module Cubical.Categories.Span where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation as PT using (∣_∣₁; squash₁)
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.Functions.Embedding
  using (isEmbedding; isEmbedding-∘; isEmbedding→hasPropFibers; iso→isEmbedding)
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base

private
  variable
    ℓ ℓ' : Level
    A B C : Category ℓ ℓ'

-- Pull back functors directly. The category of categories is wild,
-- so the ordinary hom-set-based Pullbacks interface does not apply.
module Matching {L M R : Category ℓ ℓ'} (F : Functor L M) (G : Functor R M) where
  open Category
  open Functor

  Obj = Σ[ x ∈ L .ob ] Σ[ y ∈ R .ob ] F-ob F x ≡ F-ob G y

  Agree : (x y : Obj) → (L [ x .fst , y .fst ] × R [ x .snd .fst , y .snd .fst ]) → Type ℓ'
  Agree x y (f , g) = PathP (λ i → M [ x .snd .snd i , y .snd .snd i ])
    (F-hom F f) (F-hom G g)

  unique : ∀ x y fg → isProp (Agree x y fg)
  unique x y fg = isOfHLevelPathP' 1 (M .isSetHom) _ _

  apex : Category ℓ ℓ'
  apex .ob = Obj
  apex .Hom[_,_] x y = Σ _ (Agree x y)
  apex .id {x} = (L .id , R .id) ,
    (F-id F ◁ (λ i → M .id {x .snd .snd i}) ▷ sym (F-id G))
  apex ._⋆_ ((f , g) , p) ((h , k) , q) =
    ((f ⋆⟨ L ⟩ h) , (g ⋆⟨ R ⟩ k)) ,
    (F-seq F f h ◁ (λ i → p i ⋆⟨ M ⟩ q i) ▷ sym (F-seq G g k))
  apex .⋆IdL ((f , g) , _) = Σ≡Prop (unique _ _) (λ i → L .⋆IdL f i , R .⋆IdL g i)
  apex .⋆IdR ((f , g) , _) = Σ≡Prop (unique _ _) (λ i → L .⋆IdR f i , R .⋆IdR g i)
  apex .⋆Assoc ((f , g) , _) ((h , k) , _) ((u , v) , _) =
    Σ≡Prop (unique _ _) (λ i → L .⋆Assoc f h u i , R .⋆Assoc g k v i)
  apex .isSetHom = isSetΣSndProp (isSet× (L .isSetHom) (R .isSetHom)) (unique _ _)

  π₁ : Functor apex L
  π₁ .F-ob = fst
  π₁ .F-hom p = p .fst .fst
  π₁ .F-id = refl
  π₁ .F-seq _ _ = refl

  π₂ : Functor apex R
  π₂ .F-ob x = x .snd .fst
  π₂ .F-hom p = p .fst .snd
  π₂ .F-id = refl
  π₂ .F-seq _ _ = refl

  commutes : F ∘F π₁ ≡ G ∘F π₂
  commutes = Functor≡ (λ x → x .snd .snd) (λ p → p .snd)

  -- A cone includes the chosen equality between the two composites.
  module Cone {X : Category ℓ ℓ'} (U : Functor X L) (V : Functor X R)
              (p : F ∘F U ≡ G ∘F V) where
    pair : Functor X apex
    pair .F-ob x = F-ob U x , F-ob V x , λ i → F-ob (p i) x
    pair .F-hom f = (F-hom U f , F-hom V f) , λ i → F-hom (p i) f
    pair .F-id = Σ≡Prop (unique _ _) (λ i → F-id U i , F-id V i)
    pair .F-seq f g = Σ≡Prop (unique _ _) (λ i → F-seq U f g i , F-seq V f g i)

    β₁ : π₁ ∘F pair ≡ U
    β₁ = Functor≡ (λ _ → refl) (λ _ → refl)

    β₂ : π₂ ∘F pair ≡ V
    β₂ = Functor≡ (λ _ → refl) (λ _ → refl)

  η : {X : Category ℓ ℓ'} (H : Functor X apex) →
    Cone.pair (π₁ ∘F H) (π₂ ∘F H)
      (Functor≡ (λ x → F-ob H x .snd .snd) (λ f → F-hom H f .snd)) ≡ H
  η H = Functor≡ (λ _ → refl) (λ _ → refl)

record Span (A B : Category ℓ ℓ') : Type (ℓ-suc (ℓ-max ℓ ℓ')) where
  constructor span
  field
    apex : Category ℓ ℓ'
    left : Functor apex A
    right : Functor apex B

open Span
open Functor

identity : Span A A
identity {A = A} = span A 𝟙⟨ A ⟩ 𝟙⟨ A ⟩

converse : Span A B → Span B A
converse S = span (S .apex) (S .right) (S .left)

involutive : (S : Span A B) → converse (converse S) ≡ S
involutive S = refl

compose : Span A B → Span B C → Span A C
compose S T = span P.apex (S .left ∘F P.π₁) (T .right ∘F P.π₂)
  where module P = Matching (S .right) (T .left)

-- Chosen preimages, so these operations can be used computationally.
-- Functor.isFull instead truncates the choice in each hom-set.
Covers : Functor A B → Type _
Covers {A = A} {B = B} F = (y : Category.ob B) → Σ[ x ∈ Category.ob A ] F-ob F x ≡ y

Lifts : Functor A B → Type _
Lifts {A = A} {B = B} F = (x y : Category.ob A) (g : B [ F-ob F x , F-ob F y ]) →
  Σ[ f ∈ A [ x , y ] ] F-hom F f ≡ g

module Composition {A B C : Category ℓ ℓ'} (S : Span A B) (T : Span B C) where

  covers-left : Covers (S .left) → Covers (T .left) → Covers (compose S T .left)
  covers-left u v a with u a
  ... | x , p with v (F-ob (S .right) x)
  ... | y , q = (x , y , sym q) , p

  covers-right : Covers (S .right) → Covers (T .right) → Covers (compose S T .right)
  covers-right u v c with v c
  ... | y , q with u (F-ob (T .left) y)
  ... | x , p = (x , y , p) , q

  lifts-left : Lifts (S .left) → Lifts (T .left) → Lifts (compose S T .left)
  lifts-left u v (x , y , p) (x' , y' , q) h with u x x' h
  ... | f , r with v y y' (transport (λ i → B [ p i , q i ]) (F-hom (S .right) f))
  ... | g , s = ((f , g) , toPathP (sym s)) , r

  lifts-right : Lifts (S .right) → Lifts (T .right) → Lifts (compose S T .right)
  lifts-right u v (x , y , p) (x' , y' , q) h with v y y' h
  ... | g , s with u x x' (transport (λ i → B [ p (~ i) , q (~ i) ]) (F-hom (T .left) g))
  ... | f , r = ((f , g) , (λ i → toPathP {A = λ j → B [ p (~ j) , q (~ j) ]} (sym r) (~ i))) , s

  module P = Matching (S .right) (T .left)

  -- Embeddings on objects express uniqueness of witnesses, a stronger
  -- condition than single-valuedness of a proof-irrelevant relation.
  embedding-left : isEmbedding (S .left .F-ob) → isEmbedding (T .left .F-ob) →
    isEmbedding (compose S T .left .F-ob)
  embedding-left u v = isEmbedding-∘ u (isEmbedding-∘ proj (iso→isEmbedding reorder))
    where
    Fib : Category.ob (S .apex) → Type ℓ
    Fib x = Σ[ y ∈ Category.ob (T .apex) ] T .left .F-ob y ≡ S .right .F-ob x
    reorder : Iso P.Obj (Σ _ Fib)
    reorder = iso (λ { (x , y , p) → x , y , sym p })
                  (λ { (x , y , p) → x , y , sym p }) (λ _ → refl) (λ _ → refl)
    proj : isEmbedding (fst {B = Fib})
    proj _ _ = isEmbeddingFstΣProp (λ x → isEmbedding→hasPropFibers v (S .right .F-ob x))

  embedding-right : isEmbedding (S .right .F-ob) → isEmbedding (T .right .F-ob) →
    isEmbedding (compose S T .right .F-ob)
  embedding-right u v = isEmbedding-∘ v (isEmbedding-∘ proj (iso→isEmbedding reorder))
    where
    Fib : Category.ob (T .apex) → Type ℓ
    Fib y = Σ[ x ∈ Category.ob (S .apex) ] S .right .F-ob x ≡ T .left .F-ob y
    reorder : Iso P.Obj (Σ _ Fib)
    reorder = iso (λ { (x , y , p) → y , x , p })
                  (λ { (y , x , p) → x , y , p }) (λ _ → refl) (λ _ → refl)
    proj : isEmbedding (fst {B = Fib})
    proj _ _ = isEmbeddingFstΣProp (λ y → isEmbedding→hasPropFibers u (T .left .F-ob y))

  faithful-left : isFaithful (S .left) → isFaithful (T .left) →
    isFaithful (compose S T .left)
  faithful-left u v x y ((f , g) , p) ((f' , g') , q) e =
    Σ≡Prop (P.unique x y) (λ i → a i , b i)
    where
    a = u _ _ f f' e
    b = v _ _ g g' (sym (fromPathP p) ∙
      cong (λ k → transport (λ i → B [ x .snd .snd i , y .snd .snd i ])
        (S .right .F-hom k)) a ∙ fromPathP q)

  faithful-right : isFaithful (S .right) → isFaithful (T .right) →
    isFaithful (compose S T .right)
  faithful-right u v x y ((f , g) , p) ((f' , g') , q) e =
    Σ≡Prop (P.unique x y) (λ i → a i , b i)
    where
    back = λ i → B [ x .snd .snd (~ i) , y .snd .snd (~ i) ]
    b = v _ _ g g' e
    a = u _ _ f f' (sym (fromPathP {A = back} (λ i → p (~ i))) ∙
      cong (λ k → transport (λ i → back i) (T .left .F-hom k)) b ∙
      fromPathP {A = back} (λ i → q (~ i)))

  -- The same closure results for mere existence need no choice.
  surjective-left : isSurjection (S .left .F-ob) → isSurjection (T .left .F-ob) →
    isSurjection (compose S T .left .F-ob)
  surjective-left u v a = PT.rec squash₁ (λ { (x , p) →
    PT.map (λ { (y , q) → (x , y , sym q) , p }) (v (S .right .F-ob x)) }) (u a)

  surjective-right : isSurjection (S .right .F-ob) → isSurjection (T .right .F-ob) →
    isSurjection (compose S T .right .F-ob)
  surjective-right u v c = PT.rec squash₁ (λ { (y , q) →
    PT.map (λ { (x , p) → (x , y , p) , q }) (u (T .left .F-ob y)) }) (v c)

  full-left : isFull (S .left) → isFull (T .left) → isFull (compose S T .left)
  full-left u v (x , y , p) (x' , y' , q) h = PT.rec squash₁ (λ { (f , r) →
    PT.map (λ { (g , s) → ((f , g) , toPathP (sym s)) , r })
      (v y y' (transport (λ i → B [ p i , q i ]) (S .right .F-hom f))) }) (u x x' h)

  full-right : isFull (S .right) → isFull (T .right) → isFull (compose S T .right)
  full-right u v (x , y , p) (x' , y' , q) h = PT.rec squash₁ (λ { (g , s) →
    PT.map (λ { (f , r) → ((f , g) , (λ i → toPathP {A = λ j →
      B [ p (~ j) , q (~ j) ]} (sym r) (~ i))) , s })
      (u x x' (transport (λ i → B [ p (~ i) , q (~ i) ]) (T .left .F-hom g))) }) (v y y' h)

module Identity (X : Category ℓ ℓ') where
  covers : Covers (identity {A = X} .left)
  covers x = x , refl

  lifts : Lifts (identity {A = X} .left)
  lifts x y f = f , refl

  embedding : isEmbedding (identity {A = X} .left .F-ob)
  embedding = iso→isEmbedding (iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl))

  faithful : isFaithful (identity {A = X} .left)
  faithful x y f g p = p

  surjective : isSurjection (identity {A = X} .left .F-ob)
  surjective x = ∣ covers x ∣₁

  full : isFull (identity {A = X} .left)
  full x y f = ∣ lifts x y f ∣₁
