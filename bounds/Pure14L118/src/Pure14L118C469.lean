import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32393 : Forces 14 118 11 [1,3,0,0,0,0,6,8,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step32394 : Forces 14 118 11 [1,3,10,0,0,0,6,8,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step60798 : Forces 14 118 12 [1,3,0,10,0,0,6,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step60799 : Forces 14 118 12 [1,3,11,10,0,0,6,8,9,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step104952 : Forces 14 118 13 [1,3,0,10,11,0,6,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step104953 : Forces 14 118 13 [1,3,12,10,11,0,6,8,9,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x36d96a48a520528e4c83143988),(667,p 0x36d96a48a520528e4473143188),(1000,p 0x6d529491e318a)] ?_
  decide +kernel

theorem step104954 : Forces 14 118 13 [1,3,0,10,11,12,6,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step104955 : Forces 14 118 13 [1,3,0,10,11,0,6,8,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step104956 : Forces 14 118 13 [1,3,0,10,11,0,6,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step60800 : Forces 14 118 12 [1,3,0,10,11,0,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104953⟩, True.intro⟩, True.intro⟩, step104954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104955⟩, step104956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60801 : Forces 14 118 12 [1,3,0,10,0,11,6,8,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step104957 : Forces 14 118 13 [1,3,0,10,0,0,6,8,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step104958 : Forces 14 118 13 [1,3,12,10,0,0,6,8,9,11,0,5,2] [] Required := by
  refine priced 9998 [(263,p 0x6cd5a862d24cf1ca40a51852882942),(263,p 0x6cd5a85ad24cf1ca40a51852882942),(263,p 0x6cd5a85ad244f18a40a51852882942),(1053,p 0x6cb5a889a2948)] ?_
  decide +kernel

theorem step144876 : Forces 14 118 14 [1,3,0,10,12,0,6,8,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144877 : Forces 14 118 14 [1,3,13,10,12,0,6,8,9,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step144878 : Forces 14 118 14 [1,3,0,10,12,13,6,8,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step144879 : Forces 14 118 14 [1,3,0,10,12,0,6,8,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104959 : Forces 14 118 13 [1,3,0,10,12,0,6,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step144876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144877⟩, True.intro⟩, True.intro⟩, step144878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144880 : Forces 14 118 14 [1,3,0,10,0,12,6,8,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144881 : Forces 14 118 14 [1,3,13,10,0,12,6,8,9,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step144882 : Forces 14 118 14 [1,3,0,10,13,12,6,8,9,11,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step144883 : Forces 14 118 14 [1,3,0,10,0,12,6,8,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104960 : Forces 14 118 13 [1,3,0,10,0,12,6,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step144880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144881⟩, True.intro⟩, step144882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104961 : Forces 14 118 13 [1,3,0,10,0,0,6,8,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step60802 : Forces 14 118 12 [1,3,0,10,0,0,6,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step104957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104958⟩, True.intro⟩, step104959⟩, step104960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104962 : Forces 14 118 13 [1,3,0,10,0,0,6,8,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step104963 : Forces 14 118 13 [1,3,12,10,0,0,6,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step144884 : Forces 14 118 14 [1,3,0,10,12,0,6,8,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144885 : Forces 14 118 14 [1,3,13,10,12,0,6,8,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step176576 : Forces 14 118 16 [1,3,0,10,12,13,6,8,9,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176577 : Forces 14 118 16 [1,3,15,10,12,13,6,8,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step176578 : Forces 14 118 16 [1,3,0,10,12,13,6,8,9,15,11,5,2] [] Required := by
  refine collision 4 7 9 12 31 ?_
  decide +kernel

theorem step166307 : Forces 14 118 15 [1,3,0,10,12,13,6,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step176576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144886 : Forces 14 118 14 [1,3,0,10,12,13,6,8,9,0,11,5,2] [] Required := by
  refine advance 6 8 ?_ step166307
  decide +kernel

theorem step144887 : Forces 14 118 14 [1,3,0,10,12,0,6,8,9,13,11,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step104964 : Forces 14 118 13 [1,3,0,10,12,0,6,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step144884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144885⟩, True.intro⟩, True.intro⟩, step144886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104965 : Forces 14 118 13 [1,3,0,10,0,12,6,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step104966 : Forces 14 118 13 [1,3,0,10,0,0,6,8,9,12,11,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step60803 : Forces 14 118 12 [1,3,0,10,0,0,6,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step104962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104963⟩, True.intro⟩, step104964⟩, step104965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32395 : Forces 14 118 11 [1,3,0,10,0,0,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step60798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60799⟩, True.intro⟩, step60800⟩, step60801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60802⟩, step60803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60804 : Forces 14 118 12 [1,3,0,0,10,0,6,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step60805 : Forces 14 118 12 [1,3,11,0,10,0,6,8,9,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step104967 : Forces 14 118 13 [1,3,0,11,10,0,6,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step104968 : Forces 14 118 13 [1,3,12,11,10,0,6,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step144888 : Forces 14 118 14 [1,3,0,11,10,12,6,8,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step144889 : Forces 14 118 14 [1,3,13,11,10,12,6,8,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step144890 : Forces 14 118 14 [1,3,0,11,10,12,6,8,9,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step144891 : Forces 14 118 14 [1,3,0,11,10,12,6,8,9,0,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step104969 : Forces 14 118 13 [1,3,0,11,10,12,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step144888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144890⟩, step144891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104970 : Forces 14 118 13 [1,3,0,11,10,0,6,8,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step104971 : Forces 14 118 13 [1,3,0,11,10,0,6,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step60806 : Forces 14 118 12 [1,3,0,11,10,0,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104968⟩, True.intro⟩, True.intro⟩, step104969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104970⟩, step104971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60807 : Forces 14 118 12 [1,3,0,0,10,11,6,8,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step104972 : Forces 14 118 13 [1,3,0,0,10,0,6,8,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step144892 : Forces 14 118 14 [1,3,12,0,10,0,6,8,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step144893 : Forces 14 118 14 [1,3,12,13,10,0,6,8,9,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step144894 : Forces 14 118 14 [1,3,12,0,10,13,6,8,9,11,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step144895 : Forces 14 118 14 [1,3,12,0,10,0,6,8,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104973 : Forces 14 118 13 [1,3,12,0,10,0,6,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step144892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144893⟩, True.intro⟩, step144894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144896 : Forces 14 118 14 [1,3,0,12,10,0,6,8,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144897 : Forces 14 118 14 [1,3,13,12,10,0,6,8,9,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step144898 : Forces 14 118 14 [1,3,0,12,10,13,6,8,9,11,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step144899 : Forces 14 118 14 [1,3,0,12,10,0,6,8,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104974 : Forces 14 118 13 [1,3,0,12,10,0,6,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step144896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144897⟩, True.intro⟩, True.intro⟩, step144898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104975 : Forces 14 118 13 [1,3,0,0,10,12,6,8,9,11,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step104976 : Forces 14 118 13 [1,3,0,0,10,0,6,8,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step60808 : Forces 14 118 12 [1,3,0,0,10,0,6,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step104972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104973⟩, step104974⟩, True.intro⟩, step104975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104977 : Forces 14 118 13 [1,3,0,0,10,0,6,8,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step104978 : Forces 14 118 13 [1,3,12,0,10,0,6,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step144900 : Forces 14 118 14 [1,3,0,12,10,0,6,8,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144901 : Forces 14 118 14 [1,3,13,12,10,0,6,8,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144902 : Forces 14 118 14 [1,3,0,12,10,13,6,8,9,0,11,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step144903 : Forces 14 118 14 [1,3,0,12,10,0,6,8,9,13,11,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step104979 : Forces 14 118 13 [1,3,0,12,10,0,6,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step144900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144901⟩, True.intro⟩, True.intro⟩, step144902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104980 : Forces 14 118 13 [1,3,0,0,10,12,6,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step104981 : Forces 14 118 13 [1,3,0,0,10,0,6,8,9,12,11,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step60809 : Forces 14 118 12 [1,3,0,0,10,0,6,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step104977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104978⟩, step104979⟩, True.intro⟩, step104980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32396 : Forces 14 118 11 [1,3,0,0,10,0,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step60804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60805⟩, step60806⟩, True.intro⟩, step60807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60808⟩, step60809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60810 : Forces 14 118 12 [1,3,0,0,0,10,6,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step60811 : Forces 14 118 12 [1,3,11,0,0,10,6,8,9,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step104982 : Forces 14 118 13 [1,3,0,11,0,10,6,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step104983 : Forces 14 118 13 [1,3,12,11,0,10,6,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step104984 : Forces 14 118 13 [1,3,0,11,12,10,6,8,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step104985 : Forces 14 118 13 [1,3,0,11,0,10,6,8,9,12,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x366ad42d692239482c418820c2),(1,p 0x1b356a22394824418820c2),(2,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step104986 : Forces 14 118 13 [1,3,0,11,0,10,6,8,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step60812 : Forces 14 118 12 [1,3,0,11,0,10,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104983⟩, True.intro⟩, step104984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104985⟩, step104986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60813 : Forces 14 118 12 [1,3,0,0,11,10,6,8,9,0,0,5,2] [] Required := by
  refine priced 10006 [(417,p 0x36d9aa48d5206a8e294614a2933c718838c2),(1250,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step60814 : Forces 14 118 12 [1,3,0,0,0,10,6,8,9,11,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a85ad244d24418820c2),(834,p 0x3662d444d24418820c2)] ?_
  decide +kernel

theorem step60815 : Forces 14 118 12 [1,3,0,0,0,10,6,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32397 : Forces 14 118 11 [1,3,0,0,0,10,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step60810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60811⟩, step60812⟩, step60813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60814⟩, step60815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60816 : Forces 14 118 12 [1,3,0,0,0,0,6,8,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41344f34518828c2),(2,p 0xd9ab5113cd24418820c2),(2,p 0x1ab58f3491c318818c2)] ?_
  decide +kernel

theorem step60817 : Forces 14 118 12 [1,3,11,0,0,0,6,8,9,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step104987 : Forces 14 118 13 [1,3,0,11,0,0,6,8,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step104988 : Forces 14 118 13 [1,3,12,11,0,0,6,8,9,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step104989 : Forces 14 118 13 [1,3,0,11,12,0,6,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step144904 : Forces 14 118 14 [1,3,0,11,0,12,6,8,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144905 : Forces 14 118 14 [1,3,13,11,0,12,6,8,9,10,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step144906 : Forces 14 118 14 [1,3,0,11,13,12,6,8,9,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step144907 : Forces 14 118 14 [1,3,0,11,0,12,6,8,9,10,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step104990 : Forces 14 118 13 [1,3,0,11,0,12,6,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step144904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144905⟩, True.intro⟩, step144906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104991 : Forces 14 118 13 [1,3,0,11,0,0,6,8,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60818 : Forces 14 118 12 [1,3,0,11,0,0,6,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step104987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104988⟩, True.intro⟩, step104989⟩, step104990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104992 : Forces 14 118 13 [1,3,0,0,11,0,6,8,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step104993 : Forces 14 118 13 [1,3,12,0,11,0,6,8,9,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step104994 : Forces 14 118 13 [1,3,0,12,11,0,6,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step104995 : Forces 14 118 13 [1,3,0,0,11,12,6,8,9,10,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step104996 : Forces 14 118 13 [1,3,0,0,11,0,6,8,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60819 : Forces 14 118 12 [1,3,0,0,11,0,6,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step104992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104993⟩, step104994⟩, True.intro⟩, step104995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60820 : Forces 14 118 12 [1,3,0,0,0,11,6,8,9,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step60821 : Forces 14 118 12 [1,3,0,0,0,0,6,8,9,10,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1344f34518828c2),(2,p 0x113cd24418820c2),(2,p 0xf3491c318818c2)] ?_
  decide +kernel

theorem step32398 : Forces 14 118 11 [1,3,0,0,0,0,6,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step60816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60817⟩, step60818⟩, step60819⟩, step60820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32399 : Forces 14 118 11 [1,3,0,0,0,0,6,8,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step17453 : Forces 14 118 10 [1,3,0,0,0,0,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step32393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32394⟩, step32395⟩, step32396⟩, step32397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32398⟩, step32399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32400 : Forces 14 118 11 [1,3,0,0,0,0,6,8,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step32401 : Forces 14 118 11 [1,3,10,0,0,0,6,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step60822 : Forces 14 118 12 [1,3,0,10,0,0,6,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step60823 : Forces 14 118 12 [1,3,11,10,0,0,6,8,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step104997 : Forces 14 118 13 [1,3,0,10,11,0,6,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104998 : Forces 14 118 13 [1,3,12,10,11,0,6,8,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step144908 : Forces 14 118 14 [1,3,0,10,11,12,6,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144909 : Forces 14 118 14 [1,3,13,10,11,12,6,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step144910 : Forces 14 118 14 [1,3,0,10,11,12,6,8,13,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144911 : Forces 14 118 14 [1,3,0,10,11,12,6,8,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step104999 : Forces 14 118 13 [1,3,0,10,11,12,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144910⟩, True.intro⟩, step144911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105000 : Forces 14 118 13 [1,3,0,10,11,0,6,8,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step105001 : Forces 14 118 13 [1,3,0,10,11,0,6,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step60824 : Forces 14 118 12 [1,3,0,10,11,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104998⟩, True.intro⟩, True.intro⟩, step104999⟩, True.intro⟩, True.intro⟩, step105000⟩, True.intro⟩, step105001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105002 : Forces 14 118 13 [1,3,0,10,0,11,6,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step105003 : Forces 14 118 13 [1,3,12,10,0,11,6,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step144912 : Forces 14 118 14 [1,3,0,10,12,11,6,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144913 : Forces 14 118 14 [1,3,13,10,12,11,6,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step144914 : Forces 14 118 14 [1,3,0,10,12,11,6,8,13,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step144915 : Forces 14 118 14 [1,3,0,10,12,11,6,8,0,9,13,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step105004 : Forces 14 118 13 [1,3,0,10,12,11,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144914⟩, True.intro⟩, step144915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144916 : Forces 14 118 14 [1,3,0,10,0,11,6,8,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144917 : Forces 14 118 14 [1,3,13,10,0,11,6,8,12,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step144918 : Forces 14 118 14 [1,3,0,10,13,11,6,8,12,9,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a85ad22c418820c2)] ?_
  decide +kernel

theorem step144919 : Forces 14 118 14 [1,3,0,10,0,11,6,8,12,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step105005 : Forces 14 118 13 [1,3,0,10,0,11,6,8,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step144916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144917⟩, True.intro⟩, step144918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105006 : Forces 14 118 13 [1,3,0,10,0,11,6,8,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60825 : Forces 14 118 12 [1,3,0,10,0,11,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step105002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105003⟩, True.intro⟩, step105004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105005⟩, True.intro⟩, step105006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105007 : Forces 14 118 13 [1,3,0,10,0,0,6,8,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step105008 : Forces 14 118 13 [1,3,12,10,0,0,6,8,11,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step144920 : Forces 14 118 14 [1,3,0,10,12,0,6,8,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144921 : Forces 14 118 14 [1,3,13,10,12,0,6,8,11,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad44473143188)] ?_
  decide +kernel

theorem step144922 : Forces 14 118 14 [1,3,0,10,12,13,6,8,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step144923 : Forces 14 118 14 [1,3,0,10,12,0,6,8,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105009 : Forces 14 118 13 [1,3,0,10,12,0,6,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step144920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144921⟩, True.intro⟩, True.intro⟩, step144922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144924 : Forces 14 118 14 [1,3,0,10,0,12,6,8,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144925 : Forces 14 118 14 [1,3,13,10,0,12,6,8,11,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step144926 : Forces 14 118 14 [1,3,0,10,13,12,6,8,11,9,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step144927 : Forces 14 118 14 [1,3,0,10,0,12,6,8,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105010 : Forces 14 118 13 [1,3,0,10,0,12,6,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step144924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144925⟩, True.intro⟩, step144926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105011 : Forces 14 118 13 [1,3,0,10,0,0,6,8,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60826 : Forces 14 118 12 [1,3,0,10,0,0,6,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step105007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105008⟩, True.intro⟩, step105009⟩, step105010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105012 : Forces 14 118 13 [1,3,0,10,0,0,6,8,0,9,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step105013 : Forces 14 118 13 [1,3,12,10,0,0,6,8,0,9,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step144928 : Forces 14 118 14 [1,3,0,10,12,0,6,8,0,9,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144929 : Forces 14 118 14 [1,3,13,10,12,0,6,8,0,9,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144930 : Forces 14 118 14 [1,3,0,10,12,13,6,8,0,9,11,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step144931 : Forces 14 118 14 [1,3,0,10,12,0,6,8,13,9,11,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step105014 : Forces 14 118 13 [1,3,0,10,12,0,6,8,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step144928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144929⟩, True.intro⟩, True.intro⟩, step144930⟩, True.intro⟩, True.intro⟩, step144931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105015 : Forces 14 118 13 [1,3,0,10,0,12,6,8,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step105016 : Forces 14 118 13 [1,3,0,10,0,0,6,8,12,9,11,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step60827 : Forces 14 118 12 [1,3,0,10,0,0,6,8,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step105012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105013⟩, True.intro⟩, step105014⟩, step105015⟩, True.intro⟩, True.intro⟩, step105016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32402 : Forces 14 118 11 [1,3,0,10,0,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step60822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60823⟩, True.intro⟩, step60824⟩, step60825⟩, True.intro⟩, True.intro⟩, step60826⟩, True.intro⟩, step60827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60828 : Forces 14 118 12 [1,3,0,0,10,0,6,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step60829 : Forces 14 118 12 [1,3,11,0,10,0,6,8,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step105017 : Forces 14 118 13 [1,3,0,11,10,0,6,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step105018 : Forces 14 118 13 [1,3,12,11,10,0,6,8,0,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step144932 : Forces 14 118 14 [1,3,0,11,10,12,6,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144933 : Forces 14 118 14 [1,3,13,11,10,12,6,8,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step144934 : Forces 14 118 14 [1,3,0,11,10,12,6,8,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step144935 : Forces 14 118 14 [1,3,0,11,10,12,6,8,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step105019 : Forces 14 118 13 [1,3,0,11,10,12,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144934⟩, True.intro⟩, step144935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105020 : Forces 14 118 13 [1,3,0,11,10,0,6,8,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step105021 : Forces 14 118 13 [1,3,0,11,10,0,6,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step60830 : Forces 14 118 12 [1,3,0,11,10,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step105017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105018⟩, True.intro⟩, True.intro⟩, step105019⟩, True.intro⟩, True.intro⟩, step105020⟩, True.intro⟩, step105021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105022 : Forces 14 118 13 [1,3,0,0,10,11,6,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step144936 : Forces 14 118 14 [1,3,12,0,10,11,6,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step144937 : Forces 14 118 14 [1,3,12,13,10,11,6,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step144938 : Forces 14 118 14 [1,3,12,0,10,11,6,8,13,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144939 : Forces 14 118 14 [1,3,12,0,10,11,6,8,0,9,13,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step105023 : Forces 14 118 13 [1,3,12,0,10,11,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144938⟩, True.intro⟩, step144939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144940 : Forces 14 118 14 [1,3,0,12,10,11,6,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144941 : Forces 14 118 14 [1,3,13,12,10,11,6,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step144942 : Forces 14 118 14 [1,3,0,12,10,11,6,8,13,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step144943 : Forces 14 118 14 [1,3,0,12,10,11,6,8,0,9,13,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step105024 : Forces 14 118 13 [1,3,0,12,10,11,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144942⟩, True.intro⟩, step144943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105025 : Forces 14 118 13 [1,3,0,0,10,11,6,8,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step105026 : Forces 14 118 13 [1,3,0,0,10,11,6,8,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60831 : Forces 14 118 12 [1,3,0,0,10,11,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step105022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105023⟩, step105024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105025⟩, True.intro⟩, step105026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105027 : Forces 14 118 13 [1,3,0,0,10,0,6,8,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step144944 : Forces 14 118 14 [1,3,12,0,10,0,6,8,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step144945 : Forces 14 118 14 [1,3,12,13,10,0,6,8,11,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step144946 : Forces 14 118 14 [1,3,12,0,10,13,6,8,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step144947 : Forces 14 118 14 [1,3,12,0,10,0,6,8,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105028 : Forces 14 118 13 [1,3,12,0,10,0,6,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step144944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144945⟩, True.intro⟩, step144946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144948 : Forces 14 118 14 [1,3,0,12,10,0,6,8,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144949 : Forces 14 118 14 [1,3,13,12,10,0,6,8,11,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step144950 : Forces 14 118 14 [1,3,0,12,10,13,6,8,11,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step144951 : Forces 14 118 14 [1,3,0,12,10,0,6,8,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105029 : Forces 14 118 13 [1,3,0,12,10,0,6,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step144948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144949⟩, True.intro⟩, True.intro⟩, step144950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105030 : Forces 14 118 13 [1,3,0,0,10,12,6,8,11,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step105031 : Forces 14 118 13 [1,3,0,0,10,0,6,8,11,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60832 : Forces 14 118 12 [1,3,0,0,10,0,6,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step105027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105028⟩, step105029⟩, True.intro⟩, step105030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105032 : Forces 14 118 13 [1,3,0,0,10,0,6,8,0,9,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step105033 : Forces 14 118 13 [1,3,12,0,10,0,6,8,0,9,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step144952 : Forces 14 118 14 [1,3,0,12,10,0,6,8,0,9,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144953 : Forces 14 118 14 [1,3,13,12,10,0,6,8,0,9,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144954 : Forces 14 118 14 [1,3,0,12,10,13,6,8,0,9,11,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step144955 : Forces 14 118 14 [1,3,0,12,10,0,6,8,13,9,11,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step105034 : Forces 14 118 13 [1,3,0,12,10,0,6,8,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step144952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144953⟩, True.intro⟩, True.intro⟩, step144954⟩, True.intro⟩, True.intro⟩, step144955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105035 : Forces 14 118 13 [1,3,0,0,10,12,6,8,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step105036 : Forces 14 118 13 [1,3,0,0,10,0,6,8,12,9,11,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step60833 : Forces 14 118 12 [1,3,0,0,10,0,6,8,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step105032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105033⟩, step105034⟩, True.intro⟩, step105035⟩, True.intro⟩, True.intro⟩, step105036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32403 : Forces 14 118 11 [1,3,0,0,10,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step60828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60829⟩, step60830⟩, True.intro⟩, step60831⟩, True.intro⟩, True.intro⟩, step60832⟩, True.intro⟩, step60833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60834 : Forces 14 118 12 [1,3,0,0,0,10,6,8,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step60835 : Forces 14 118 12 [1,3,11,0,0,10,6,8,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step105037 : Forces 14 118 13 [1,3,0,11,0,10,6,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step105038 : Forces 14 118 13 [1,3,12,11,0,10,6,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step144956 : Forces 14 118 14 [1,3,0,11,12,10,6,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144957 : Forces 14 118 14 [1,3,13,11,12,10,6,8,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step144958 : Forces 14 118 14 [1,3,0,11,12,10,6,8,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step144959 : Forces 14 118 14 [1,3,0,11,12,10,6,8,0,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step105039 : Forces 14 118 13 [1,3,0,11,12,10,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144958⟩, True.intro⟩, step144959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105040 : Forces 14 118 13 [1,3,0,11,0,10,6,8,12,9,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x366ad42d692239482c418820c2),(1,p 0x1b356a22394824418820c2),(2,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step144960 : Forces 14 118 14 [1,3,0,11,0,10,6,8,0,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step144961 : Forces 14 118 14 [1,3,13,11,0,10,6,8,0,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144962 : Forces 14 118 14 [1,3,0,11,13,10,6,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step144963 : Forces 14 118 14 [1,3,0,11,0,10,6,8,13,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step105041 : Forces 14 118 13 [1,3,0,11,0,10,6,8,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step144960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144961⟩, True.intro⟩, step144962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60836 : Forces 14 118 12 [1,3,0,11,0,10,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step105037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105038⟩, True.intro⟩, step105039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105040⟩, True.intro⟩, step105041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105042 : Forces 14 118 13 [1,3,0,0,11,10,6,8,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step105043 : Forces 14 118 13 [1,3,12,0,11,10,6,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step144964 : Forces 14 118 14 [1,3,0,12,11,10,6,8,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144965 : Forces 14 118 14 [1,3,13,12,11,10,6,8,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step144966 : Forces 14 118 14 [1,3,0,12,11,10,6,8,13,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144967 : Forces 14 118 14 [1,3,0,12,11,10,6,8,0,9,13,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step105044 : Forces 14 118 13 [1,3,0,12,11,10,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144966⟩, True.intro⟩, step144967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105045 : Forces 14 118 13 [1,3,0,0,11,10,6,8,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step105046 : Forces 14 118 13 [1,3,0,0,11,10,6,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step60837 : Forces 14 118 12 [1,3,0,0,11,10,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step105042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105043⟩, step105044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105045⟩, True.intro⟩, step105046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60838 : Forces 14 118 12 [1,3,0,0,0,10,6,8,11,9,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a85ad244d24418820c2),(834,p 0x3662d444d24418820c2)] ?_
  decide +kernel

theorem step60839 : Forces 14 118 12 [1,3,0,0,0,10,6,8,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32404 : Forces 14 118 11 [1,3,0,0,0,10,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step60834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60835⟩, step60836⟩, step60837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60838⟩, True.intro⟩, step60839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60840 : Forces 14 118 12 [1,3,0,0,0,0,6,8,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41344f34518828c2),(2,p 0xd9ab5113cd24418820c2),(2,p 0x1ab58f3491c318818c2)] ?_
  decide +kernel

theorem step60841 : Forces 14 118 12 [1,3,11,0,0,0,6,8,10,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step105047 : Forces 14 118 13 [1,3,0,11,0,0,6,8,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step105048 : Forces 14 118 13 [1,3,12,11,0,0,6,8,10,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step144968 : Forces 14 118 14 [1,3,0,11,12,0,6,8,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144969 : Forces 14 118 14 [1,3,13,11,12,0,6,8,10,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step144970 : Forces 14 118 14 [1,3,0,11,12,13,6,8,10,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step144971 : Forces 14 118 14 [1,3,0,11,12,0,6,8,10,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step105049 : Forces 14 118 13 [1,3,0,11,12,0,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144969⟩, True.intro⟩, True.intro⟩, step144970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105050 : Forces 14 118 13 [1,3,0,11,0,12,6,8,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step105051 : Forces 14 118 13 [1,3,0,11,0,0,6,8,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60842 : Forces 14 118 12 [1,3,0,11,0,0,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step105047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105048⟩, True.intro⟩, step105049⟩, step105050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105052 : Forces 14 118 13 [1,3,0,0,11,0,6,8,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step144972 : Forces 14 118 14 [1,3,12,0,11,0,6,8,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step144973 : Forces 14 118 14 [1,3,12,13,11,0,6,8,10,9,0,5,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step144974 : Forces 14 118 14 [1,3,12,0,11,13,6,8,10,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step144975 : Forces 14 118 14 [1,3,12,0,11,0,6,8,10,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step105053 : Forces 14 118 13 [1,3,12,0,11,0,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144973⟩, True.intro⟩, step144974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144976 : Forces 14 118 14 [1,3,0,12,11,0,6,8,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144977 : Forces 14 118 14 [1,3,13,12,11,0,6,8,10,9,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xd9ab50d5a45ad04c83143988),(1,p 0x6cd5a85ad24c83143188)] ?_
  decide +kernel

theorem step144978 : Forces 14 118 14 [1,3,0,12,11,13,6,8,10,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step144979 : Forces 14 118 14 [1,3,0,12,11,0,6,8,10,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step105054 : Forces 14 118 13 [1,3,0,12,11,0,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144977⟩, True.intro⟩, True.intro⟩, step144978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105055 : Forces 14 118 13 [1,3,0,0,11,12,6,8,10,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step105056 : Forces 14 118 13 [1,3,0,0,11,0,6,8,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60843 : Forces 14 118 12 [1,3,0,0,11,0,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step105052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105053⟩, step105054⟩, True.intro⟩, step105055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60844 : Forces 14 118 12 [1,3,0,0,0,11,6,8,10,9,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad444d24418820c2)] ?_
  decide +kernel

theorem step60845 : Forces 14 118 12 [1,3,0,0,0,0,6,8,10,9,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32405 : Forces 14 118 11 [1,3,0,0,0,0,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step60840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60841⟩, step60842⟩, step60843⟩, step60844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60846 : Forces 14 118 12 [1,3,0,0,0,0,6,8,0,9,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d2814939344f34518828c2),(2,p 0x1529281293913cd24418820c2),(2,p 0x992940f3491c318818c2)] ?_
  decide +kernel

theorem step60847 : Forces 14 118 12 [1,3,11,0,0,0,6,8,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step105057 : Forces 14 118 13 [1,3,0,11,0,0,6,8,0,9,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step105058 : Forces 14 118 13 [1,3,12,11,0,0,6,8,0,9,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step144980 : Forces 14 118 14 [1,3,0,11,12,0,6,8,0,9,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144981 : Forces 14 118 14 [1,3,13,11,12,0,6,8,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144982 : Forces 14 118 14 [1,3,0,11,12,13,6,8,0,9,10,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step144983 : Forces 14 118 14 [1,3,0,11,12,0,6,8,13,9,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step105059 : Forces 14 118 13 [1,3,0,11,12,0,6,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step144980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144981⟩, True.intro⟩, True.intro⟩, step144982⟩, True.intro⟩, True.intro⟩, step144983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105060 : Forces 14 118 13 [1,3,0,11,0,12,6,8,0,9,10,5,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step105061 : Forces 14 118 13 [1,3,0,11,0,0,6,8,12,9,10,5,2] [] Required := by
  refine collision 6 9 9 13 26 ?_
  decide +kernel

theorem step60848 : Forces 14 118 12 [1,3,0,11,0,0,6,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step105057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105058⟩, True.intro⟩, step105059⟩, step105060⟩, True.intro⟩, True.intro⟩, step105061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105062 : Forces 14 118 13 [1,3,0,0,11,0,6,8,0,9,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step105063 : Forces 14 118 13 [1,3,12,0,11,0,6,8,0,9,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step144984 : Forces 14 118 14 [1,3,0,12,11,0,6,8,0,9,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144985 : Forces 14 118 14 [1,3,13,12,11,0,6,8,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144986 : Forces 14 118 14 [1,3,0,12,11,13,6,8,0,9,10,5,2] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step144987 : Forces 14 118 14 [1,3,0,12,11,0,6,8,13,9,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step105064 : Forces 14 118 13 [1,3,0,12,11,0,6,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step144984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144985⟩, True.intro⟩, True.intro⟩, step144986⟩, True.intro⟩, True.intro⟩, step144987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105065 : Forces 14 118 13 [1,3,0,0,11,12,6,8,0,9,10,5,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step105066 : Forces 14 118 13 [1,3,0,0,11,0,6,8,12,9,10,5,2] [] Required := by
  refine collision 6 9 9 13 26 ?_
  decide +kernel

theorem step60849 : Forces 14 118 12 [1,3,0,0,11,0,6,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step105062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105063⟩, step105064⟩, True.intro⟩, step105065⟩, True.intro⟩, True.intro⟩, step105066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60850 : Forces 14 118 12 [1,3,0,0,0,11,6,8,0,9,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step60851 : Forces 14 118 12 [1,3,0,0,0,0,6,8,11,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step32406 : Forces 14 118 11 [1,3,0,0,0,0,6,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step60846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60847⟩, step60848⟩, step60849⟩, step60850⟩, True.intro⟩, True.intro⟩, step60851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17454 : Forces 14 118 10 [1,3,0,0,0,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32401⟩, step32402⟩, step32403⟩, step32404⟩, True.intro⟩, True.intro⟩, step32405⟩, True.intro⟩, step32406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17455 : Forces 14 118 10 [1,3,0,0,0,0,6,8,0,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step17456 : Forces 14 118 10 [1,3,0,0,0,0,6,0,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
