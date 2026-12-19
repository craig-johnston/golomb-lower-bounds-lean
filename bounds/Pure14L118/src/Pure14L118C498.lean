import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32715 : Forces 14 118 11 [1,3,0,0,0,0,9,6,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step32716 : Forces 14 118 11 [1,3,10,0,0,0,9,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step61974 : Forces 14 118 12 [1,3,0,10,0,0,9,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step61975 : Forces 14 118 12 [1,3,11,10,0,0,9,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step107420 : Forces 14 118 13 [1,3,0,10,11,0,9,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step107421 : Forces 14 118 13 [1,3,12,10,11,0,9,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step107422 : Forces 14 118 13 [1,3,0,10,11,12,9,6,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step146915 : Forces 14 118 14 [1,3,0,10,11,0,9,6,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146916 : Forces 14 118 14 [1,3,13,10,11,0,9,6,8,12,0,5,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step146917 : Forces 14 118 14 [1,3,0,10,11,13,9,6,8,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146918 : Forces 14 118 14 [1,3,0,10,11,0,9,6,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107423 : Forces 14 118 13 [1,3,0,10,11,0,9,6,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step146915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146916⟩, True.intro⟩, True.intro⟩, step146917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146919 : Forces 14 118 14 [1,3,0,10,11,0,9,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146920 : Forces 14 118 14 [1,3,13,10,11,0,9,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step182716 : Forces 14 118 17 [1,3,0,10,11,13,9,6,8,0,12,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182717 : Forces 14 118 17 [1,3,16,10,11,13,9,6,8,0,12,5,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step182718 : Forces 14 118 17 [1,3,0,10,11,13,9,6,8,16,12,5,2] [] Required := by
  refine collision 4 7 9 12 33 ?_
  decide +kernel

theorem step176856 : Forces 14 118 16 [1,3,0,10,11,13,9,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step182716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166692 : Forces 14 118 15 [1,3,0,10,11,13,9,6,8,0,12,5,2] [] Required := by
  refine advance 6 8 ?_ step176856
  decide +kernel

theorem step146921 : Forces 14 118 14 [1,3,0,10,11,13,9,6,8,0,12,5,2] [] Required := by
  refine advance 7 9 ?_ step166692
  decide +kernel

theorem step146922 : Forces 14 118 14 [1,3,0,10,11,0,9,6,8,13,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step107424 : Forces 14 118 13 [1,3,0,10,11,0,9,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step146919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146920⟩, True.intro⟩, True.intro⟩, step146921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61976 : Forces 14 118 12 [1,3,0,10,11,0,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107421⟩, True.intro⟩, True.intro⟩, step107422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107423⟩, step107424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107425 : Forces 14 118 13 [1,3,0,10,0,11,9,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step107426 : Forces 14 118 13 [1,3,12,10,0,11,9,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step107427 : Forces 14 118 13 [1,3,0,10,12,11,9,6,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step107428 : Forces 14 118 13 [1,3,0,10,0,11,9,6,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step146923 : Forces 14 118 14 [1,3,0,10,0,11,9,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step146924 : Forces 14 118 14 [1,3,13,10,0,11,9,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146925 : Forces 14 118 14 [1,3,0,10,13,11,9,6,8,0,12,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step146926 : Forces 14 118 14 [1,3,0,10,0,11,9,6,8,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step107429 : Forces 14 118 13 [1,3,0,10,0,11,9,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step146923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146924⟩, True.intro⟩, step146925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61977 : Forces 14 118 12 [1,3,0,10,0,11,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107426⟩, True.intro⟩, step107427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107428⟩, step107429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107430 : Forces 14 118 13 [1,3,0,10,0,0,9,6,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step107431 : Forces 14 118 13 [1,3,12,10,0,0,9,6,8,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step146927 : Forces 14 118 14 [1,3,0,10,12,0,9,6,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146928 : Forces 14 118 14 [1,3,13,10,12,0,9,6,8,11,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step146929 : Forces 14 118 14 [1,3,0,10,12,13,9,6,8,11,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step146930 : Forces 14 118 14 [1,3,0,10,12,0,9,6,8,11,13,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step107432 : Forces 14 118 13 [1,3,0,10,12,0,9,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step146927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146928⟩, True.intro⟩, True.intro⟩, step146929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146931 : Forces 14 118 14 [1,3,0,10,0,12,9,6,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146932 : Forces 14 118 14 [1,3,13,10,0,12,9,6,8,11,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step146933 : Forces 14 118 14 [1,3,0,10,13,12,9,6,8,11,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step146934 : Forces 14 118 14 [1,3,0,10,0,12,9,6,8,11,13,5,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step107433 : Forces 14 118 13 [1,3,0,10,0,12,9,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step146931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146932⟩, True.intro⟩, step146933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107434 : Forces 14 118 13 [1,3,0,10,0,0,9,6,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61978 : Forces 14 118 12 [1,3,0,10,0,0,9,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step107430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107431⟩, True.intro⟩, step107432⟩, step107433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107435 : Forces 14 118 13 [1,3,0,10,0,0,9,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step107436 : Forces 14 118 13 [1,3,12,10,0,0,9,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146935 : Forces 14 118 14 [1,3,0,10,12,0,9,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146936 : Forces 14 118 14 [1,3,13,10,12,0,9,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146937 : Forces 14 118 14 [1,3,0,10,12,13,9,6,8,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step146938 : Forces 14 118 14 [1,3,0,10,12,0,9,6,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step107437 : Forces 14 118 13 [1,3,0,10,12,0,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step146935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146936⟩, True.intro⟩, True.intro⟩, step146937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146939 : Forces 14 118 14 [1,3,0,10,0,12,9,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step146940 : Forces 14 118 14 [1,3,13,10,0,12,9,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146941 : Forces 14 118 14 [1,3,0,10,13,12,9,6,8,0,11,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step146942 : Forces 14 118 14 [1,3,0,10,0,12,9,6,8,13,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step107438 : Forces 14 118 13 [1,3,0,10,0,12,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step146939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146940⟩, True.intro⟩, step146941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107439 : Forces 14 118 13 [1,3,0,10,0,0,9,6,8,12,11,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step61979 : Forces 14 118 12 [1,3,0,10,0,0,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step107435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107436⟩, True.intro⟩, step107437⟩, step107438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32717 : Forces 14 118 11 [1,3,0,10,0,0,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61975⟩, True.intro⟩, step61976⟩, step61977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61978⟩, step61979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61980 : Forces 14 118 12 [1,3,0,0,10,0,9,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step61981 : Forces 14 118 12 [1,3,11,0,10,0,9,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step107440 : Forces 14 118 13 [1,3,0,11,10,0,9,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step107441 : Forces 14 118 13 [1,3,12,11,10,0,9,6,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step107442 : Forces 14 118 13 [1,3,0,11,10,12,9,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step146943 : Forces 14 118 14 [1,3,0,11,10,0,9,6,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146944 : Forces 14 118 14 [1,3,13,11,10,0,9,6,8,12,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xd9ab50d5a45ad04c83143988),(1,p 0x6cd5a85ad24c83143188)] ?_
  decide +kernel

theorem step146945 : Forces 14 118 14 [1,3,0,11,10,13,9,6,8,12,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step146946 : Forces 14 118 14 [1,3,0,11,10,0,9,6,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107443 : Forces 14 118 13 [1,3,0,11,10,0,9,6,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step146943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146944⟩, True.intro⟩, True.intro⟩, step146945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146947 : Forces 14 118 14 [1,3,0,11,10,0,9,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146948 : Forces 14 118 14 [1,3,13,11,10,0,9,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146949 : Forces 14 118 14 [1,3,0,11,10,13,9,6,8,0,12,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step146950 : Forces 14 118 14 [1,3,0,11,10,0,9,6,8,13,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step107444 : Forces 14 118 13 [1,3,0,11,10,0,9,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step146947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146948⟩, True.intro⟩, True.intro⟩, step146949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61982 : Forces 14 118 12 [1,3,0,11,10,0,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107441⟩, True.intro⟩, True.intro⟩, step107442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107443⟩, step107444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107445 : Forces 14 118 13 [1,3,0,0,10,11,9,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step107446 : Forces 14 118 13 [1,3,12,0,10,11,9,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step146951 : Forces 14 118 14 [1,3,0,12,10,11,9,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146952 : Forces 14 118 14 [1,3,13,12,10,11,9,6,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e),(2,p 0x1b6ca5245290),(2,p 0x365294)] ?_
  decide +kernel

theorem step146953 : Forces 14 118 14 [1,3,0,12,10,11,9,6,8,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step146954 : Forces 14 118 14 [1,3,0,12,10,11,9,6,8,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107447 : Forces 14 118 13 [1,3,0,12,10,11,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146953⟩, step146954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107448 : Forces 14 118 13 [1,3,0,0,10,11,9,6,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step107449 : Forces 14 118 13 [1,3,0,0,10,11,9,6,8,0,12,5,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5246a902d4714a31134518828c2),(5,p 0xa94a48b1c318818c2)] ?_
  decide +kernel

theorem step61983 : Forces 14 118 12 [1,3,0,0,10,11,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107446⟩, step107447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107448⟩, step107449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107450 : Forces 14 118 13 [1,3,0,0,10,0,9,6,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step107451 : Forces 14 118 13 [1,3,12,0,10,0,9,6,8,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step146955 : Forces 14 118 14 [1,3,0,12,10,0,9,6,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146956 : Forces 14 118 14 [1,3,13,12,10,0,9,6,8,11,0,5,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step146957 : Forces 14 118 14 [1,3,0,12,10,13,9,6,8,11,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step146958 : Forces 14 118 14 [1,3,0,12,10,0,9,6,8,11,13,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step107452 : Forces 14 118 13 [1,3,0,12,10,0,9,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step146955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146956⟩, True.intro⟩, True.intro⟩, step146957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107453 : Forces 14 118 13 [1,3,0,0,10,12,9,6,8,11,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad4356916b40f2c518828c2),(477,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step107454 : Forces 14 118 13 [1,3,0,0,10,0,9,6,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61984 : Forces 14 118 12 [1,3,0,0,10,0,9,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step107450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107451⟩, step107452⟩, True.intro⟩, step107453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107455 : Forces 14 118 13 [1,3,0,0,10,0,9,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step107456 : Forces 14 118 13 [1,3,12,0,10,0,9,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146959 : Forces 14 118 14 [1,3,0,12,10,0,9,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146960 : Forces 14 118 14 [1,3,13,12,10,0,9,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146961 : Forces 14 118 14 [1,3,0,12,10,13,9,6,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step146962 : Forces 14 118 14 [1,3,0,12,10,0,9,6,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step107457 : Forces 14 118 13 [1,3,0,12,10,0,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step146959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146960⟩, True.intro⟩, True.intro⟩, step146961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146963 : Forces 14 118 14 [1,3,0,0,10,12,9,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step146964 : Forces 14 118 14 [1,3,13,0,10,12,9,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146965 : Forces 14 118 14 [1,3,0,13,10,12,9,6,8,0,11,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step146966 : Forces 14 118 14 [1,3,0,0,10,12,9,6,8,13,11,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step107458 : Forces 14 118 13 [1,3,0,0,10,12,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step146963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146964⟩, step146965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107459 : Forces 14 118 13 [1,3,0,0,10,0,9,6,8,12,11,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step61985 : Forces 14 118 12 [1,3,0,0,10,0,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step107455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107456⟩, step107457⟩, True.intro⟩, step107458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32718 : Forces 14 118 11 [1,3,0,0,10,0,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61981⟩, step61982⟩, True.intro⟩, step61983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61984⟩, step61985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61986 : Forces 14 118 12 [1,3,0,0,0,10,9,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step61987 : Forces 14 118 12 [1,3,11,0,0,10,9,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step107460 : Forces 14 118 13 [1,3,0,11,0,10,9,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step107461 : Forces 14 118 13 [1,3,12,11,0,10,9,6,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step107462 : Forces 14 118 13 [1,3,0,11,12,10,9,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step146967 : Forces 14 118 14 [1,3,0,11,0,10,9,6,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146968 : Forces 14 118 14 [1,3,13,11,0,10,9,6,8,12,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1b2d6a1a3148)] ?_
  decide +kernel

theorem step146969 : Forces 14 118 14 [1,3,0,11,13,10,9,6,8,12,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step146970 : Forces 14 118 14 [1,3,0,11,0,10,9,6,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107463 : Forces 14 118 13 [1,3,0,11,0,10,9,6,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step146967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146968⟩, True.intro⟩, step146969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107464 : Forces 14 118 13 [1,3,0,11,0,10,9,6,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61988 : Forces 14 118 12 [1,3,0,11,0,10,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107461⟩, True.intro⟩, step107462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107463⟩, step107464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107465 : Forces 14 118 13 [1,3,0,0,11,10,9,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step107466 : Forces 14 118 13 [1,3,12,0,11,10,9,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step107467 : Forces 14 118 13 [1,3,0,12,11,10,9,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step107468 : Forces 14 118 13 [1,3,0,0,11,10,9,6,8,12,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x6cd5a86ad2356816b39134618830c2),(333,p 0x1ab5891c318818c2),(333,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step107469 : Forces 14 118 13 [1,3,0,0,11,10,9,6,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61989 : Forces 14 118 12 [1,3,0,0,11,10,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107466⟩, step107467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107468⟩, step107469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61990 : Forces 14 118 12 [1,3,0,0,0,10,9,6,8,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step107470 : Forces 14 118 13 [1,3,0,0,0,10,9,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step107471 : Forces 14 118 13 [1,3,12,0,0,10,9,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146971 : Forces 14 118 14 [1,3,0,12,0,10,9,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step146972 : Forces 14 118 14 [1,3,13,12,0,10,9,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146973 : Forces 14 118 14 [1,3,0,12,13,10,9,6,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step146974 : Forces 14 118 14 [1,3,0,12,0,10,9,6,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step107472 : Forces 14 118 13 [1,3,0,12,0,10,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step146971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146972⟩, True.intro⟩, step146973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107473 : Forces 14 118 13 [1,3,0,0,12,10,9,6,8,0,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5246a902d4714a31134518828c2),(5,p 0xa94a48b1c318818c2)] ?_
  decide +kernel

theorem step107474 : Forces 14 118 13 [1,3,0,0,0,10,9,6,8,12,11,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step61991 : Forces 14 118 12 [1,3,0,0,0,10,9,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step107470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107471⟩, step107472⟩, step107473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32719 : Forces 14 118 11 [1,3,0,0,0,10,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61987⟩, step61988⟩, step61989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61990⟩, step61991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61992 : Forces 14 118 12 [1,3,0,0,0,0,9,6,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41344f34518828c2),(2,p 0xd9ab5113cd24418820c2),(2,p 0x1ab58f3491c318818c2)] ?_
  decide +kernel

theorem step61993 : Forces 14 118 12 [1,3,11,0,0,0,9,6,8,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step61994 : Forces 14 118 12 [1,3,0,11,0,0,9,6,8,10,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a1ab48b5a0aa239482c518828c2),(119,p 0x1b356a1ab48b5a09a231482c518828c2),(119,p 0x6cb5a889a294824418820c2),(239,p 0x1a294a1c318818c2)] ?_
  decide +kernel

theorem step61995 : Forces 14 118 12 [1,3,0,0,11,0,9,6,8,10,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab48b5a0a92628f2c518828c2),(444,p 0x1b356a1ab48b5a0990628d2c518828c2),(333,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step61996 : Forces 14 118 12 [1,3,0,0,0,11,9,6,8,10,0,5,2] [] Required := by
  refine priced 9999 [(571,p 0xd9ab50d5a45ad04cf2c518828c2),(667,p 0x366ad43cd24418820c2),(95,p 0x6ad63491c318818c2),(191,p 0x2c91c318818c2)] ?_
  decide +kernel

theorem step61997 : Forces 14 118 12 [1,3,0,0,0,0,9,6,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32720 : Forces 14 118 11 [1,3,0,0,0,0,9,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step61992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61993⟩, step61994⟩, step61995⟩, step61996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32721 : Forces 14 118 11 [1,3,0,0,0,0,9,6,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step17517 : Forces 14 118 10 [1,3,0,0,0,0,9,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step32715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32716⟩, step32717⟩, step32718⟩, step32719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32720⟩, step32721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32722 : Forces 14 118 11 [1,3,0,0,0,0,0,6,8,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad055344f34518828c2),(2,p 0x366ad44d13cd24418820c2),(2,p 0x6ad644f3491c318818c2)] ?_
  decide +kernel

theorem step32723 : Forces 14 118 11 [1,3,10,0,0,0,0,6,8,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step61998 : Forces 14 118 12 [1,3,0,10,0,0,0,6,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step61999 : Forces 14 118 12 [1,3,11,10,0,0,0,6,8,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step62000 : Forces 14 118 12 [1,3,0,10,11,0,0,6,8,9,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab415549314418834618830c2),(445,p 0x366ad4356916b4154c831431882c518828c2),(111,p 0x1b356a16b4954c731431882c518828c2),(111,p 0x1b356a16b49544731431882c518828c2)] ?_
  decide +kernel

theorem step107475 : Forces 14 118 13 [1,3,0,10,0,11,0,6,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step107476 : Forces 14 118 13 [1,3,12,10,0,11,0,6,8,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730f18a40a51852882942),(2,p 0x739c294a)] ?_
  decide +kernel

theorem step107477 : Forces 14 118 13 [1,3,0,10,12,11,0,6,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 10 23 ?_
  decide +kernel

theorem step107478 : Forces 14 118 13 [1,3,0,10,0,11,12,6,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 10 23 ?_
  decide +kernel

theorem step107479 : Forces 14 118 13 [1,3,0,10,0,11,0,6,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62001 : Forces 14 118 12 [1,3,0,10,0,11,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step107475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107476⟩, True.intro⟩, step107477⟩, True.intro⟩, step107478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62002 : Forces 14 118 12 [1,3,0,10,0,0,11,6,8,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step62003 : Forces 14 118 12 [1,3,0,10,0,0,0,6,8,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step32724 : Forces 14 118 11 [1,3,0,10,0,0,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step61998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61999⟩, True.intro⟩, step62000⟩, step62001⟩, step62002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32725 : Forces 14 118 11 [1,3,0,0,10,0,0,6,8,9,0,5,2] [] Required := by
  refine priced 10001 [(341,p 0x6cd5a86ad235682aa92628f34618830c2),(114,p 0x6cd5a86ad235682aa92628f34518828c2),(454,p 0x6cd5a86ad22d682a990628d2c518828c2),(227,p 0x88c63091c318818c2)] ?_
  decide +kernel

theorem step62004 : Forces 14 118 12 [1,3,0,0,0,10,0,6,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step62005 : Forces 14 118 12 [1,3,11,0,0,10,0,6,8,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step107480 : Forces 14 118 13 [1,3,0,11,0,10,0,6,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step107481 : Forces 14 118 13 [1,3,12,11,0,10,0,6,8,9,0,5,2] [] Required := by
  refine collision 2 4 7 10 23 ?_
  decide +kernel

theorem step107482 : Forces 14 118 13 [1,3,0,11,12,10,0,6,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 10 23 ?_
  decide +kernel

theorem step107483 : Forces 14 118 13 [1,3,0,11,0,10,12,6,8,9,0,5,2] [] Required := by
  refine priced 9998 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(278,p 0x6cd5a86ad2356822394834518828c2),(463,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step107484 : Forces 14 118 13 [1,3,0,11,0,10,0,6,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step62006 : Forces 14 118 12 [1,3,0,11,0,10,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step107480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107481⟩, True.intro⟩, step107482⟩, True.intro⟩, step107483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62007 : Forces 14 118 12 [1,3,0,0,11,10,0,6,8,9,0,5,2] [] Required := by
  refine priced 49 [(3,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x366ad435691ab41528e612728d2c518828c2),(1,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step62008 : Forces 14 118 12 [1,3,0,0,0,10,11,6,8,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step62009 : Forces 14 118 12 [1,3,0,0,0,10,0,6,8,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step32726 : Forces 14 118 11 [1,3,0,0,0,10,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step62004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62005⟩, step62006⟩, step62007⟩, True.intro⟩, step62008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32727 : Forces 14 118 11 [1,3,0,0,0,0,10,6,8,9,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435691ab4154cf34518828c2),(454,p 0x366ad4356916b41544d2c518828c2),(455,p 0xd2c91c318818c2)] ?_
  decide +kernel

theorem step32728 : Forces 14 118 11 [1,3,0,0,0,0,0,6,8,9,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step17518 : Forces 14 118 10 [1,3,0,0,0,0,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step32722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32723⟩, step32724⟩, step32725⟩, step32726⟩, step32727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17519 : Forces 14 118 10 [1,3,0,0,0,0,0,6,8,0,9,5,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step17520 : Forces 14 118 10 [1,3,0,0,0,0,0,6,0,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step32729 : Forces 14 118 11 [1,3,9,0,0,0,0,6,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step32730 : Forces 14 118 11 [1,3,9,10,0,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x6cd5a8b94941544f18a40a51852882942),(322,p 0x6cd5a8a94941344d18a40a51852882942),(968,p 0xd9ab51529282289a2948),(2258,p 0x94a479a294a)] ?_
  decide +kernel

theorem step62010 : Forces 14 118 12 [1,3,9,0,10,0,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step62011 : Forces 14 118 12 [1,3,9,11,10,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step166693 : Forces 14 118 15 [1,3,9,0,10,11,0,6,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step166694 : Forces 14 118 15 [1,3,9,14,10,11,0,6,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step176857 : Forces 14 118 16 [1,3,9,0,10,11,14,6,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176858 : Forces 14 118 16 [1,3,9,15,10,11,14,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step176859 : Forces 14 118 16 [1,3,9,0,10,11,14,6,15,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step176860 : Forces 14 118 16 [1,3,9,0,10,11,14,6,0,8,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step166695 : Forces 14 118 15 [1,3,9,0,10,11,14,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step176857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176859⟩, True.intro⟩, step176860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176861 : Forces 14 118 16 [1,3,9,0,10,11,0,6,14,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176862 : Forces 14 118 16 [1,3,9,15,10,11,0,6,14,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step176863 : Forces 14 118 16 [1,3,9,0,10,11,15,6,14,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step176864 : Forces 14 118 16 [1,3,9,0,10,11,0,6,14,8,15,5,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step166696 : Forces 14 118 15 [1,3,9,0,10,11,0,6,14,8,0,5,2] [] Required := by
  refine splitGap ?_ step176861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176862⟩, True.intro⟩, True.intro⟩, step176863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166697 : Forces 14 118 15 [1,3,9,0,10,11,0,6,0,8,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step146975 : Forces 14 118 14 [1,3,9,0,10,11,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step166693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166694⟩, True.intro⟩, True.intro⟩, step166695⟩, True.intro⟩, step166696⟩, True.intro⟩, step166697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107485 : Forces 14 118 13 [1,3,9,0,10,11,0,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step146975
  decide +kernel

theorem step62012 : Forces 14 118 12 [1,3,9,0,10,11,0,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step107485
  decide +kernel

theorem step62013 : Forces 14 118 12 [1,3,9,0,10,0,11,6,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step62014 : Forces 14 118 12 [1,3,9,0,10,0,0,6,11,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad63c63182108)] ?_
  decide +kernel

theorem step62015 : Forces 14 118 12 [1,3,9,0,10,0,0,6,0,8,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step32731 : Forces 14 118 11 [1,3,9,0,10,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62011⟩, True.intro⟩, step62012⟩, step62013⟩, True.intro⟩, step62014⟩, True.intro⟩, step62015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62016 : Forces 14 118 12 [1,3,9,0,0,10,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step62017 : Forces 14 118 12 [1,3,9,11,0,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 5001 [(278,p 0x366ad454a4a0990730f18a40a51852882942),(833,p 0x6cb5a8a94941120e61a2948),(278,p 0x94a4294a)] ?_
  decide +kernel

theorem step166698 : Forces 14 118 15 [1,3,9,0,11,10,0,6,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step166699 : Forces 14 118 15 [1,3,9,14,11,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step176865 : Forces 14 118 16 [1,3,9,0,11,10,14,6,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176866 : Forces 14 118 16 [1,3,9,15,11,10,14,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step176867 : Forces 14 118 16 [1,3,9,0,11,10,14,6,15,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step176868 : Forces 14 118 16 [1,3,9,0,11,10,14,6,0,8,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step166700 : Forces 14 118 15 [1,3,9,0,11,10,14,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step176865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176867⟩, True.intro⟩, step176868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176869 : Forces 14 118 16 [1,3,9,0,11,10,0,6,14,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176870 : Forces 14 118 16 [1,3,9,15,11,10,0,6,14,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step176871 : Forces 14 118 16 [1,3,9,0,11,10,15,6,14,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step176872 : Forces 14 118 16 [1,3,9,0,11,10,0,6,14,8,15,5,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step166701 : Forces 14 118 15 [1,3,9,0,11,10,0,6,14,8,0,5,2] [] Required := by
  refine splitGap ?_ step176869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176870⟩, True.intro⟩, True.intro⟩, step176871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166702 : Forces 14 118 15 [1,3,9,0,11,10,0,6,0,8,14,5,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step146976 : Forces 14 118 14 [1,3,9,0,11,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step166698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166699⟩, True.intro⟩, True.intro⟩, step166700⟩, True.intro⟩, step166701⟩, True.intro⟩, step166702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107486 : Forces 14 118 13 [1,3,9,0,11,10,0,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step146976
  decide +kernel

theorem step62018 : Forces 14 118 12 [1,3,9,0,11,10,0,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step107486
  decide +kernel

theorem step62019 : Forces 14 118 12 [1,3,9,0,0,10,11,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e58841842082102),(1666,p 0x2529162108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step62020 : Forces 14 118 12 [1,3,9,0,0,10,0,6,11,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad61ce7162108)] ?_
  decide +kernel

theorem step62021 : Forces 14 118 12 [1,3,9,0,0,10,0,6,0,8,11,5,2] [] Required := by
  refine priced 10001 [(833,p 0xb94941320e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step32732 : Forces 14 118 11 [1,3,9,0,0,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62017⟩, step62018⟩, True.intro⟩, step62019⟩, True.intro⟩, step62020⟩, True.intro⟩, step62021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32733 : Forces 14 118 11 [1,3,9,0,0,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c89e58841842082102),(1666,p 0x94a46962108)] ?_
  decide +kernel

theorem step32734 : Forces 14 118 11 [1,3,9,0,0,0,0,6,10,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1e6962108)] ?_
  decide +kernel

theorem step32735 : Forces 14 118 11 [1,3,9,0,0,0,0,6,0,8,10,5,2] [] Required := by
  refine priced 10000 [(690,p 0x1729282689e68841842082102),(344,p 0x1529282689e68841842082102),(690,p 0x1529282679a58841842082102),(345,p 0x1325282279a2108)] ?_
  decide +kernel

theorem step17521 : Forces 14 118 10 [1,3,9,0,0,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32730⟩, step32731⟩, step32732⟩, step32733⟩, True.intro⟩, step32734⟩, True.intro⟩, step32735⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
