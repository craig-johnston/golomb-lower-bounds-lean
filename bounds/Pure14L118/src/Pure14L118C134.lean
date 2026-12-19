import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13514 : Forces 14 118 10 [1,6,0,0,0,0,8,4,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step13515 : Forces 14 118 10 [1,6,9,0,0,0,8,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0xdb6a94940a49c9a258a41842082102),(527,p 0xdb6a94940949c89e58a41842082102),(526,p 0xdb2a94940949c89e58a41842082102),(526,p 0x6554c94a07962108)] ?_
  decide +kernel

theorem step25911 : Forces 14 118 11 [1,6,0,9,0,0,8,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step25912 : Forces 14 118 11 [1,6,10,9,0,0,8,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(488,p 0x6db54a4a0524e4cf18a40a51852882942),(162,p 0x6db54a4a04a4e44f18a40a51852882942),(570,p 0xdb6a94940949c89e3148),(162,p 0xdb6a94940949c89a2948),(325,p 0xdaaa94940949c89a2948),(244,p 0x6d54c94a06962948)] ?_
  decide +kernel

theorem step47954 : Forces 14 118 12 [1,6,0,9,10,0,8,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step47955 : Forces 14 118 12 [1,6,11,9,10,0,8,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(263,p 0x6db64a4a0524e4c83143988),(790,p 0x36daa5250292722418a),(263,p 0x36daa5250252722398a),(263,p 0x36aa64a50252722318a),(263,p 0xdaa992940949c398c)] ?_
  decide +kernel

theorem step47956 : Forces 14 118 12 [1,6,0,9,10,11,8,4,0,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step132653 : Forces 14 118 14 [1,6,0,9,10,0,8,4,11,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step132654 : Forces 14 118 14 [1,6,13,9,10,0,8,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step132655 : Forces 14 118 14 [1,6,0,9,10,13,8,4,11,0,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step132656 : Forces 14 118 14 [1,6,0,9,10,0,8,4,11,13,0,2,3] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a46ad04c9314418834518828c2),(2,p 0x6cd5a862d24c831431882c518828c2)] ?_
  decide +kernel

theorem step132657 : Forces 14 118 14 [1,6,0,9,10,0,8,4,11,0,13,2,3] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step86269 : Forces 14 118 13 [1,6,0,9,10,0,8,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step132653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132654⟩, True.intro⟩, True.intro⟩, step132655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132656⟩, step132657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47957 : Forces 14 118 12 [1,6,0,9,10,0,8,4,11,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step86269
  decide +kernel

theorem step47958 : Forces 14 118 12 [1,6,0,9,10,0,8,4,0,11,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad46cc4a0524e4c831441882c518828c2),(176,p 0x366ad454a4a0524e44831431882c518828c2),(351,p 0x366ad454a4a04a4e44831431882c418820c2),(175,p 0x366ad454a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step47959 : Forces 14 118 12 [1,6,0,9,10,0,8,4,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step25913 : Forces 14 118 11 [1,6,0,9,10,0,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47955⟩, True.intro⟩, True.intro⟩, step47956⟩, True.intro⟩, True.intro⟩, step47957⟩, step47958⟩, step47959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25914 : Forces 14 118 11 [1,6,0,9,0,10,8,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step47960 : Forces 14 118 12 [1,6,0,9,0,0,8,4,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step47961 : Forces 14 118 12 [1,6,11,9,0,0,8,4,10,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x6db294914a4113452902946),(1667,p 0x36a94a48a52089a2948)] ?_
  decide +kernel

theorem step132658 : Forces 14 118 14 [1,6,0,9,11,0,8,4,10,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step132659 : Forces 14 118 14 [1,6,13,9,11,0,8,4,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step132660 : Forces 14 118 14 [1,6,0,9,11,13,8,4,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step132661 : Forces 14 118 14 [1,6,0,9,11,0,8,4,10,13,0,2,3] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a46ad04c9314418834518828c2),(2,p 0x6cd5a862d24c831431882c518828c2)] ?_
  decide +kernel

theorem step132662 : Forces 14 118 14 [1,6,0,9,11,0,8,4,10,0,13,2,3] [] Required := by
  refine priced 9999 [(323,p 0xd9aa48d520628e4c9314418834518828c2),(322,p 0xd9aa48c520528e4c931441882c518828c2),(1290,p 0xa528398c1c318818c2)] ?_
  decide +kernel

theorem step86270 : Forces 14 118 13 [1,6,0,9,11,0,8,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step132658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132659⟩, True.intro⟩, True.intro⟩, step132660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132661⟩, step132662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47962 : Forces 14 118 12 [1,6,0,9,11,0,8,4,10,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step86270
  decide +kernel

theorem step47963 : Forces 14 118 12 [1,6,0,9,0,11,8,4,10,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x36d9aa48d520528e294626414834518828c2),(416,p 0xdb6529229481e314824418820c2),(834,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step47964 : Forces 14 118 12 [1,6,0,9,0,0,8,4,10,11,0,2,3] [] Required := by
  refine priced 10004 [(488,p 0x366ad435691ab40b59caa6414834518828c2),(732,p 0x6cc5a889a294824418820c2),(731,p 0x34529418c6)] ?_
  decide +kernel

theorem step47965 : Forces 14 118 12 [1,6,0,9,0,0,8,4,10,0,11,2,3] [] Required := by
  refine priced 9998 [(476,p 0x1b35491aa40d51caa6414834518828c2),(714,p 0xa528796294824318818c2),(1191,p 0x52943c529418c6),(1190,p 0x529418c6)] ?_
  decide +kernel

theorem step25915 : Forces 14 118 11 [1,6,0,9,0,0,8,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47961⟩, True.intro⟩, step47962⟩, step47963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47964⟩, step47965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25916 : Forces 14 118 11 [1,6,0,9,0,0,8,4,0,10,0,2,3] [] Required := by
  refine priced 9999 [(345,p 0x6cd5a8d98940a49c9a241482c518828c2),(345,p 0x6cd5a8a94940a49c8a231482c418820c2),(344,p 0x6cd5a8a94940a49c89e31482c418820c2),(345,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step25917 : Forces 14 118 11 [1,6,0,9,0,0,8,4,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step13516 : Forces 14 118 10 [1,6,0,9,0,0,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25912⟩, True.intro⟩, step25913⟩, step25914⟩, True.intro⟩, True.intro⟩, step25915⟩, step25916⟩, step25917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25918 : Forces 14 118 11 [1,6,0,0,9,0,8,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step47966 : Forces 14 118 12 [1,6,10,0,9,0,8,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step47967 : Forces 14 118 12 [1,6,10,11,9,0,8,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(263,p 0x6db64a4a0524e4c83143988),(790,p 0x36daa5250292722418a),(263,p 0x36daa5250252722398a),(263,p 0x36aa64a50252722318a),(263,p 0xdaa992940949c398c)] ?_
  decide +kernel

theorem step47968 : Forces 14 118 12 [1,6,10,0,9,11,8,4,0,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b6d5292814938949868a41842082102),(1,p 0xdb6a94940949c68a41842082102),(2,p 0x6554c94a02108)] ?_
  decide +kernel

theorem step47969 : Forces 14 118 12 [1,6,10,0,9,0,8,4,11,0,0,2,3] [] Required := by
  refine priced 2 [(1,p 0xc94a5063182108),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step47970 : Forces 14 118 12 [1,6,10,0,9,0,8,4,0,11,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step47971 : Forces 14 118 12 [1,6,10,0,9,0,8,4,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25919 : Forces 14 118 11 [1,6,10,0,9,0,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47967⟩, True.intro⟩, step47968⟩, True.intro⟩, True.intro⟩, step47969⟩, step47970⟩, step47971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47972 : Forces 14 118 12 [1,6,0,10,9,0,8,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step47973 : Forces 14 118 12 [1,6,11,10,9,0,8,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(263,p 0x6db64a4a0524e4c83143988),(790,p 0x36daa5250292722418a),(263,p 0x36daa5250252722398a),(263,p 0x36aa64a50252722318a),(263,p 0xdaa992940949c398c)] ?_
  decide +kernel

theorem step47974 : Forces 14 118 12 [1,6,0,10,9,11,8,4,0,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step132663 : Forces 14 118 14 [1,6,0,10,9,0,8,4,11,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step132664 : Forces 14 118 14 [1,6,13,10,9,0,8,4,11,0,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step132665 : Forces 14 118 14 [1,6,0,10,9,13,8,4,11,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step132666 : Forces 14 118 14 [1,6,0,10,9,0,8,4,11,13,0,2,3] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a46ad04c9314418834518828c2),(2,p 0x6cd5a862d24c831431882c518828c2)] ?_
  decide +kernel

theorem step132667 : Forces 14 118 14 [1,6,0,10,9,0,8,4,11,0,13,2,3] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step86271 : Forces 14 118 13 [1,6,0,10,9,0,8,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step132663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132664⟩, True.intro⟩, True.intro⟩, step132665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132666⟩, step132667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47975 : Forces 14 118 12 [1,6,0,10,9,0,8,4,11,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step86271
  decide +kernel

theorem step132668 : Forces 14 118 14 [1,6,0,10,9,0,8,4,0,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step132669 : Forces 14 118 14 [1,6,13,10,9,0,8,4,0,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step132670 : Forces 14 118 14 [1,6,0,10,9,13,8,4,0,11,0,2,3] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(223,p 0x6cd5a8b94940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step132671 : Forces 14 118 14 [1,6,0,10,9,0,8,4,13,11,0,2,3] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a46ad04c9314418834518828c2),(2,p 0x6cd5a862d24c831431882c518828c2)] ?_
  decide +kernel

theorem step132672 : Forces 14 118 14 [1,6,0,10,9,0,8,4,0,11,13,2,3] [] Required := by
  refine priced 10001 [(513,p 0x6cc4a0524e4c831441882c518828c2),(256,p 0x54a4a04a4e44831431882c418820c2),(513,p 0x54a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step86272 : Forces 14 118 13 [1,6,0,10,9,0,8,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step132668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132669⟩, True.intro⟩, True.intro⟩, step132670⟩, True.intro⟩, True.intro⟩, step132671⟩, True.intro⟩, step132672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47976 : Forces 14 118 12 [1,6,0,10,9,0,8,4,0,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step86272
  decide +kernel

theorem step47977 : Forces 14 118 12 [1,6,0,10,9,0,8,4,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step25920 : Forces 14 118 11 [1,6,0,10,9,0,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47973⟩, True.intro⟩, True.intro⟩, step47974⟩, True.intro⟩, True.intro⟩, step47975⟩, step47976⟩, step47977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25921 : Forces 14 118 11 [1,6,0,0,9,10,8,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(208,p 0x6db6cd4a0524e292612929134518828c2),(417,p 0x36daa5250292712930d2c418820c2),(625,p 0x1b6d5292812938d24418820c2),(417,p 0xdaa992940b1c318818c2)] ?_
  decide +kernel

theorem step47978 : Forces 14 118 12 [1,6,0,0,9,0,8,4,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step47979 : Forces 14 118 12 [1,6,11,0,9,0,8,4,10,0,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x36d98a48a520528e4c831468a41852082902),(769,p 0x6d5294914a41118c5162106),(770,p 0xc94a5063182108)] ?_
  decide +kernel

theorem step47980 : Forces 14 118 12 [1,6,0,11,9,0,8,4,10,0,0,2,3] [] Required := by
  refine priced 10000 [(543,p 0x36d9aa48d520528e4c9314418834518828c2),(218,p 0x36d96a48a520528e4c831431882c518828c2),(543,p 0x6d529491e318a24318818c2),(109,p 0x6ca528318c24318818c2)] ?_
  decide +kernel

theorem step47981 : Forces 14 118 12 [1,6,0,0,9,11,8,4,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step47982 : Forces 14 118 12 [1,6,0,0,9,0,8,4,10,11,0,2,3] [] Required := by
  refine priced 5001 [(58,p 0x366ad435691ab40c59ca92629134518828c2),(291,p 0x1b356a1ab48d5a0a92629134518828c2),(58,p 0x1b356a1ab48d5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step47983 : Forces 14 118 12 [1,6,0,0,9,0,8,4,10,0,11,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa40c51c992629134518828c2),(1,p 0xa52878c62891c318818c2),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step25922 : Forces 14 118 11 [1,6,0,0,9,0,8,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47979⟩, step47980⟩, True.intro⟩, step47981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47982⟩, step47983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47984 : Forces 14 118 12 [1,6,0,0,9,0,8,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step47985 : Forces 14 118 12 [1,6,11,0,9,0,8,4,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step132673 : Forces 14 118 14 [1,6,0,11,9,0,8,4,0,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step132674 : Forces 14 118 14 [1,6,13,11,9,0,8,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step132675 : Forces 14 118 14 [1,6,0,11,9,13,8,4,0,10,0,2,3] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(223,p 0x6cd5a8b94940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step132676 : Forces 14 118 14 [1,6,0,11,9,0,8,4,13,10,0,2,3] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a46ad04c9314418834518828c2),(2,p 0x6cd5a862d24c831431882c518828c2)] ?_
  decide +kernel

theorem step132677 : Forces 14 118 14 [1,6,0,11,9,0,8,4,0,10,13,2,3] [] Required := by
  refine priced 10001 [(513,p 0x6cc4a0524e4c831441882c518828c2),(256,p 0x54a4a04a4e44831431882c418820c2),(513,p 0x54a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step86273 : Forces 14 118 13 [1,6,0,11,9,0,8,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step132673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132674⟩, True.intro⟩, True.intro⟩, step132675⟩, True.intro⟩, True.intro⟩, step132676⟩, True.intro⟩, step132677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47986 : Forces 14 118 12 [1,6,0,11,9,0,8,4,0,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step86273
  decide +kernel

theorem step47987 : Forces 14 118 12 [1,6,0,0,9,11,8,4,0,10,0,2,3] [] Required := by
  refine priced 10004 [(152,p 0x366ad46cd4a0524e292612929134518828c2),(909,p 0xd9ab515292814938d2c418820c2),(151,p 0xd9ab515292812938d24418820c2),(303,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step47988 : Forces 14 118 12 [1,6,0,0,9,0,8,4,11,10,0,2,3] [] Required := by
  refine priced 5001 [(58,p 0x366ad435691ab40c59ca92629134518828c2),(291,p 0x1b356a1ab48d5a0a92629134518828c2),(58,p 0x1b356a1ab48d5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step47989 : Forces 14 118 12 [1,6,0,0,9,0,8,4,0,10,11,2,3] [] Required := by
  refine priced 10000 [(294,p 0xd9a940a49c99062912c518828c2),(882,p 0x5494a088c628b24318818c2),(295,p 0x5494a078c628b24318818c2),(882,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step25923 : Forces 14 118 11 [1,6,0,0,9,0,8,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47985⟩, step47986⟩, True.intro⟩, step47987⟩, True.intro⟩, True.intro⟩, step47988⟩, True.intro⟩, step47989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25924 : Forces 14 118 11 [1,6,0,0,9,0,8,4,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step13517 : Forces 14 118 10 [1,6,0,0,9,0,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25919⟩, step25920⟩, True.intro⟩, step25921⟩, True.intro⟩, True.intro⟩, step25922⟩, step25923⟩, step25924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13518 : Forces 14 118 10 [1,6,0,0,0,9,8,4,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step13519 : Forces 14 118 10 [1,6,0,0,0,0,8,4,9,0,0,2,3] [] Required := by
  refine priced 9998 [(283,p 0xdb66a92354814a3934d134518828c2),(283,p 0xdb66a92314814a3934cf2c518828c2),(94,p 0xdb66292294814a39344d2c518828c2),(189,p 0x6d7294914a41134b24418820c2),(472,p 0x36a94a49134b24318818c2),(188,p 0x36a94a48f2cb24318818c2)] ?_
  decide +kernel

theorem step13520 : Forces 14 118 10 [1,6,0,0,0,0,8,4,0,9,0,2,3] [] Required := by
  refine priced 9998 [(227,p 0xd9ab51b352814939344f2c518828c2),(985,p 0xd9ab515292814939144d2c418820c2),(76,p 0xd9ab51529281293913cb24418820c2),(76,p 0xd9ab51529281293913cb24318818c2),(75,p 0xd9ab515292812939134b24318818c2)] ?_
  decide +kernel

theorem step13521 : Forces 14 118 10 [1,6,0,0,0,0,8,4,0,0,9,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x6d529281293913cd24418820c2),(1428,p 0x55325281a59218c6)] ?_
  decide +kernel

theorem step6404 : Forces 14 118 9 [1,6,0,0,0,0,8,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13515⟩, step13516⟩, step13517⟩, step13518⟩, True.intro⟩, True.intro⟩, step13519⟩, step13520⟩, step13521⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
