import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62754 : Forces 13 101 10 [1,3,0,6,0,0,0,8,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step62755 : Forces 13 101 10 [1,3,9,6,0,0,0,8,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step115936 : Forces 13 101 11 [1,3,0,6,9,0,0,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step115937 : Forces 13 101 11 [1,3,10,6,9,0,0,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step184336 : Forces 13 101 12 [1,3,0,6,9,10,0,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184337 : Forces 13 101 12 [1,3,11,6,9,10,0,8,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step184338 : Forces 13 101 12 [1,3,0,6,9,10,11,8,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step184339 : Forces 13 101 12 [1,3,0,6,9,10,0,8,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step272093 : Forces 13 101 13 [1,3,0,6,9,10,0,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step272094 : Forces 13 101 13 [1,3,12,6,9,10,0,8,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step409417 : Forces 13 101 15 [1,3,0,6,9,10,12,8,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409418 : Forces 13 101 15 [1,3,14,6,9,10,12,8,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409419 : Forces 13 101 15 [1,3,0,6,9,10,12,8,14,11,2,5] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step359695 : Forces 13 101 14 [1,3,0,6,9,10,12,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step409417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272095 : Forces 13 101 13 [1,3,0,6,9,10,12,8,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359695
  decide +kernel

theorem step272096 : Forces 13 101 13 [1,3,0,6,9,10,0,8,12,11,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step184340 : Forces 13 101 12 [1,3,0,6,9,10,0,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step272093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272095⟩, True.intro⟩, step272096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115938 : Forces 13 101 11 [1,3,0,6,9,10,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184338⟩, True.intro⟩, step184339⟩, step184340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184341 : Forces 13 101 12 [1,3,0,6,9,0,10,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step184342 : Forces 13 101 12 [1,3,11,6,9,0,10,8,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272097 : Forces 13 101 13 [1,3,0,6,9,11,10,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272098 : Forces 13 101 13 [1,3,12,6,9,11,10,8,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step272099 : Forces 13 101 13 [1,3,0,6,9,11,10,8,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step359696 : Forces 13 101 14 [1,3,0,6,9,11,10,8,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step359697 : Forces 13 101 14 [1,3,13,6,9,11,10,8,0,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step359698 : Forces 13 101 14 [1,3,0,6,9,11,10,8,13,12,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step272100 : Forces 13 101 13 [1,3,0,6,9,11,10,8,0,12,2,5] [] Required := by
  refine splitGap ?_ step359696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184343 : Forces 13 101 12 [1,3,0,6,9,11,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step272097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272099⟩, step272100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272101 : Forces 13 101 13 [1,3,0,6,9,0,10,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272102 : Forces 13 101 13 [1,3,12,6,9,0,10,8,11,0,2,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step359699 : Forces 13 101 14 [1,3,0,6,9,12,10,8,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359700 : Forces 13 101 14 [1,3,13,6,9,12,10,8,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step359701 : Forces 13 101 14 [1,3,0,6,9,12,10,8,11,13,2,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step272103 : Forces 13 101 13 [1,3,0,6,9,12,10,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step359699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272104 : Forces 13 101 13 [1,3,0,6,9,0,10,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184344 : Forces 13 101 12 [1,3,0,6,9,0,10,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step272101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272102⟩, True.intro⟩, True.intro⟩, step272103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184345 : Forces 13 101 12 [1,3,0,6,9,0,10,8,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step115939 : Forces 13 101 11 [1,3,0,6,9,0,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184342⟩, True.intro⟩, True.intro⟩, step184343⟩, True.intro⟩, True.intro⟩, step184344⟩, step184345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184346 : Forces 13 101 12 [1,3,0,6,9,0,0,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step184347 : Forces 13 101 12 [1,3,11,6,9,0,0,8,10,0,2,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step272105 : Forces 13 101 13 [1,3,0,6,9,11,0,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272106 : Forces 13 101 13 [1,3,12,6,9,11,0,8,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step272107 : Forces 13 101 13 [1,3,0,6,9,11,12,8,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step359702 : Forces 13 101 14 [1,3,0,6,9,11,0,8,10,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step359703 : Forces 13 101 14 [1,3,13,6,9,11,0,8,10,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step359704 : Forces 13 101 14 [1,3,0,6,9,11,13,8,10,12,2,5] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step272108 : Forces 13 101 13 [1,3,0,6,9,11,0,8,10,12,2,5] [] Required := by
  refine splitGap ?_ step359702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184348 : Forces 13 101 12 [1,3,0,6,9,11,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step272105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272107⟩, True.intro⟩, True.intro⟩, step272108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272109 : Forces 13 101 13 [1,3,0,6,9,0,11,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272110 : Forces 13 101 13 [1,3,12,6,9,0,11,8,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step359705 : Forces 13 101 14 [1,3,0,6,9,12,11,8,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359706 : Forces 13 101 14 [1,3,13,6,9,12,11,8,10,0,2,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step359707 : Forces 13 101 14 [1,3,0,6,9,12,11,8,10,13,2,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step272111 : Forces 13 101 13 [1,3,0,6,9,12,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step359705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272112 : Forces 13 101 13 [1,3,0,6,9,0,11,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184349 : Forces 13 101 12 [1,3,0,6,9,0,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step272109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272110⟩, True.intro⟩, True.intro⟩, step272111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184350 : Forces 13 101 12 [1,3,0,6,9,0,0,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step115940 : Forces 13 101 11 [1,3,0,6,9,0,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step184346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184347⟩, True.intro⟩, True.intro⟩, step184348⟩, step184349⟩, True.intro⟩, True.intro⟩, step184350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184351 : Forces 13 101 12 [1,3,0,6,9,0,0,8,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step184352 : Forces 13 101 12 [1,3,11,6,9,0,0,8,0,10,2,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step359708 : Forces 13 101 14 [1,3,0,6,9,11,0,8,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359709 : Forces 13 101 14 [1,3,13,6,9,11,0,8,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409420 : Forces 13 101 15 [1,3,0,6,9,11,13,8,0,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409421 : Forces 13 101 15 [1,3,14,6,9,11,13,8,0,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409422 : Forces 13 101 15 [1,3,0,6,9,11,13,8,14,10,2,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step359710 : Forces 13 101 14 [1,3,0,6,9,11,13,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step409420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359711 : Forces 13 101 14 [1,3,0,6,9,11,0,8,13,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c839839ca2c518828c2)] ?_
  decide +kernel

theorem step272113 : Forces 13 101 13 [1,3,0,6,9,11,0,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step359708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359710⟩, True.intro⟩, step359711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184353 : Forces 13 101 12 [1,3,0,6,9,11,0,8,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272113
  decide +kernel

theorem step359712 : Forces 13 101 14 [1,3,0,6,9,0,11,8,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step359713 : Forces 13 101 14 [1,3,13,6,9,0,11,8,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409423 : Forces 13 101 15 [1,3,0,6,9,13,11,8,0,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409424 : Forces 13 101 15 [1,3,14,6,9,13,11,8,0,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409425 : Forces 13 101 15 [1,3,0,6,9,13,11,8,14,10,2,5] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step359714 : Forces 13 101 14 [1,3,0,6,9,13,11,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step409423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359715 : Forces 13 101 14 [1,3,0,6,9,0,11,8,13,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x44731431882c518828c2)] ?_
  decide +kernel

theorem step272114 : Forces 13 101 13 [1,3,0,6,9,0,11,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step359712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359713⟩, True.intro⟩, True.intro⟩, step359714⟩, True.intro⟩, True.intro⟩, step359715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184354 : Forces 13 101 12 [1,3,0,6,9,0,11,8,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272114
  decide +kernel

theorem step184355 : Forces 13 101 12 [1,3,0,6,9,0,0,8,11,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x318c)] ?_
  decide +kernel

theorem step115941 : Forces 13 101 11 [1,3,0,6,9,0,0,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step184351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184352⟩, True.intro⟩, True.intro⟩, step184353⟩, step184354⟩, True.intro⟩, step184355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62756 : Forces 13 101 10 [1,3,0,6,9,0,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step115936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115937⟩, True.intro⟩, True.intro⟩, step115938⟩, step115939⟩, True.intro⟩, step115940⟩, step115941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115942 : Forces 13 101 11 [1,3,0,6,0,9,0,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step115943 : Forces 13 101 11 [1,3,10,6,0,9,0,8,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step184356 : Forces 13 101 12 [1,3,0,6,10,9,0,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184357 : Forces 13 101 12 [1,3,11,6,10,9,0,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step184358 : Forces 13 101 12 [1,3,0,6,10,9,11,8,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step184359 : Forces 13 101 12 [1,3,0,6,10,9,0,8,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step272115 : Forces 13 101 13 [1,3,0,6,10,9,0,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step272116 : Forces 13 101 13 [1,3,12,6,10,9,0,8,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step409426 : Forces 13 101 15 [1,3,0,6,10,9,12,8,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409427 : Forces 13 101 15 [1,3,14,6,10,9,12,8,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409428 : Forces 13 101 15 [1,3,0,6,10,9,12,8,14,11,2,5] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step359716 : Forces 13 101 14 [1,3,0,6,10,9,12,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step409426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272117 : Forces 13 101 13 [1,3,0,6,10,9,12,8,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359716
  decide +kernel

theorem step272118 : Forces 13 101 13 [1,3,0,6,10,9,0,8,12,11,2,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step184360 : Forces 13 101 12 [1,3,0,6,10,9,0,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step272115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272117⟩, True.intro⟩, step272118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115944 : Forces 13 101 11 [1,3,0,6,10,9,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184358⟩, True.intro⟩, step184359⟩, step184360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184361 : Forces 13 101 12 [1,3,0,6,0,9,10,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step184362 : Forces 13 101 12 [1,3,11,6,0,9,10,8,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step272119 : Forces 13 101 13 [1,3,0,6,11,9,10,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272120 : Forces 13 101 13 [1,3,12,6,11,9,10,8,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step272121 : Forces 13 101 13 [1,3,0,6,11,9,10,8,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step272122 : Forces 13 101 13 [1,3,0,6,11,9,10,8,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184363 : Forces 13 101 12 [1,3,0,6,11,9,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step272119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272121⟩, step272122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184364 : Forces 13 101 12 [1,3,0,6,0,9,10,8,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step184365 : Forces 13 101 12 [1,3,0,6,0,9,10,8,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step115945 : Forces 13 101 11 [1,3,0,6,0,9,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184362⟩, True.intro⟩, step184363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184364⟩, step184365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184366 : Forces 13 101 12 [1,3,0,6,0,9,0,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step184367 : Forces 13 101 12 [1,3,11,6,0,9,0,8,10,0,2,5] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(1379,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step272123 : Forces 13 101 13 [1,3,0,6,11,9,0,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272124 : Forces 13 101 13 [1,3,12,6,11,9,0,8,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step272125 : Forces 13 101 13 [1,3,0,6,11,9,12,8,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step359717 : Forces 13 101 14 [1,3,0,6,11,9,0,8,10,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step359718 : Forces 13 101 14 [1,3,13,6,11,9,0,8,10,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step359719 : Forces 13 101 14 [1,3,0,6,11,9,13,8,10,12,2,5] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step272126 : Forces 13 101 13 [1,3,0,6,11,9,0,8,10,12,2,5] [] Required := by
  refine splitGap ?_ step359717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184368 : Forces 13 101 12 [1,3,0,6,11,9,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step272123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272125⟩, True.intro⟩, True.intro⟩, step272126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272127 : Forces 13 101 13 [1,3,0,6,0,9,11,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272128 : Forces 13 101 13 [1,3,12,6,0,9,11,8,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step272129 : Forces 13 101 13 [1,3,0,6,12,9,11,8,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step272130 : Forces 13 101 13 [1,3,0,6,0,9,11,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184369 : Forces 13 101 12 [1,3,0,6,0,9,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step272127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272128⟩, True.intro⟩, step272129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184370 : Forces 13 101 12 [1,3,0,6,0,9,0,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step115946 : Forces 13 101 11 [1,3,0,6,0,9,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step184366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184367⟩, True.intro⟩, step184368⟩, True.intro⟩, step184369⟩, True.intro⟩, True.intro⟩, step184370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184371 : Forces 13 101 12 [1,3,0,6,0,9,0,8,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step184372 : Forces 13 101 12 [1,3,11,6,0,9,0,8,0,10,2,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step184373 : Forces 13 101 12 [1,3,0,6,11,9,0,8,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step359720 : Forces 13 101 14 [1,3,0,6,0,9,11,8,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359721 : Forces 13 101 14 [1,3,13,6,0,9,11,8,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step359722 : Forces 13 101 14 [1,3,0,6,13,9,11,8,0,10,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step409429 : Forces 13 101 15 [1,3,0,6,0,9,11,8,13,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step409430 : Forces 13 101 15 [1,3,14,6,0,9,11,8,13,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409431 : Forces 13 101 15 [1,3,0,6,14,9,11,8,13,10,2,5] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step359723 : Forces 13 101 14 [1,3,0,6,0,9,11,8,13,10,2,5] [] Required := by
  refine splitGap ?_ step409429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409430⟩, True.intro⟩, step409431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272131 : Forces 13 101 13 [1,3,0,6,0,9,11,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step359720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359721⟩, True.intro⟩, step359722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184374 : Forces 13 101 12 [1,3,0,6,0,9,11,8,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step272131
  decide +kernel

theorem step184375 : Forces 13 101 12 [1,3,0,6,0,9,0,8,11,10,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step115947 : Forces 13 101 11 [1,3,0,6,0,9,0,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step184371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184372⟩, True.intro⟩, step184373⟩, True.intro⟩, step184374⟩, True.intro⟩, step184375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62757 : Forces 13 101 10 [1,3,0,6,0,9,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step115942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115943⟩, True.intro⟩, step115944⟩, True.intro⟩, step115945⟩, True.intro⟩, step115946⟩, step115947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115948 : Forces 13 101 11 [1,3,0,6,0,0,9,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step115949 : Forces 13 101 11 [1,3,10,6,0,0,9,8,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step184376 : Forces 13 101 12 [1,3,0,6,10,0,9,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step184377 : Forces 13 101 12 [1,3,11,6,10,0,9,8,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step272132 : Forces 13 101 13 [1,3,0,6,10,11,9,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step272133 : Forces 13 101 13 [1,3,12,6,10,11,9,8,0,0,2,5] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step272134 : Forces 13 101 13 [1,3,0,6,10,11,9,8,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step359724 : Forces 13 101 14 [1,3,0,6,10,11,9,8,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step359725 : Forces 13 101 14 [1,3,13,6,10,11,9,8,0,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step359726 : Forces 13 101 14 [1,3,0,6,10,11,9,8,13,12,2,5] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step272135 : Forces 13 101 13 [1,3,0,6,10,11,9,8,0,12,2,5] [] Required := by
  refine splitGap ?_ step359724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184378 : Forces 13 101 12 [1,3,0,6,10,11,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step272132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272134⟩, step272135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272136 : Forces 13 101 13 [1,3,0,6,10,0,9,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272137 : Forces 13 101 13 [1,3,12,6,10,0,9,8,11,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step272138 : Forces 13 101 13 [1,3,0,6,10,12,9,8,11,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step272139 : Forces 13 101 13 [1,3,0,6,10,0,9,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184379 : Forces 13 101 12 [1,3,0,6,10,0,9,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step272136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272137⟩, True.intro⟩, True.intro⟩, step272138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272140 : Forces 13 101 13 [1,3,0,6,10,0,9,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step272141 : Forces 13 101 13 [1,3,12,6,10,0,9,8,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step409432 : Forces 13 101 15 [1,3,0,6,10,12,9,8,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409433 : Forces 13 101 15 [1,3,14,6,10,12,9,8,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409434 : Forces 13 101 15 [1,3,0,6,10,12,9,8,14,11,2,5] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step359727 : Forces 13 101 14 [1,3,0,6,10,12,9,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step409432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272142 : Forces 13 101 13 [1,3,0,6,10,12,9,8,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359727
  decide +kernel

theorem step272143 : Forces 13 101 13 [1,3,0,6,10,0,9,8,12,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step184380 : Forces 13 101 12 [1,3,0,6,10,0,9,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step272140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272141⟩, True.intro⟩, True.intro⟩, step272142⟩, True.intro⟩, True.intro⟩, step272143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115950 : Forces 13 101 11 [1,3,0,6,10,0,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184377⟩, True.intro⟩, True.intro⟩, step184378⟩, True.intro⟩, True.intro⟩, step184379⟩, step184380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184381 : Forces 13 101 12 [1,3,0,6,0,10,9,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step184382 : Forces 13 101 12 [1,3,11,6,0,10,9,8,0,0,2,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step184383 : Forces 13 101 12 [1,3,0,6,11,10,9,8,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step184384 : Forces 13 101 12 [1,3,0,6,0,10,9,8,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step272144 : Forces 13 101 13 [1,3,0,6,0,10,9,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step272145 : Forces 13 101 13 [1,3,12,6,0,10,9,8,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step272146 : Forces 13 101 13 [1,3,0,6,12,10,9,8,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step409435 : Forces 13 101 15 [1,3,0,6,0,10,9,8,12,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step409436 : Forces 13 101 15 [1,3,14,6,0,10,9,8,12,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409437 : Forces 13 101 15 [1,3,0,6,14,10,9,8,12,11,2,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step359728 : Forces 13 101 14 [1,3,0,6,0,10,9,8,12,11,2,5] [] Required := by
  refine splitGap ?_ step409435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409436⟩, True.intro⟩, step409437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272147 : Forces 13 101 13 [1,3,0,6,0,10,9,8,12,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359728
  decide +kernel

theorem step184385 : Forces 13 101 12 [1,3,0,6,0,10,9,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step272144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272145⟩, True.intro⟩, step272146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115951 : Forces 13 101 11 [1,3,0,6,0,10,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step184381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184382⟩, True.intro⟩, step184383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184384⟩, step184385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184386 : Forces 13 101 12 [1,3,0,6,0,0,9,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step184387 : Forces 13 101 12 [1,3,11,6,0,0,9,8,10,0,2,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step184388 : Forces 13 101 12 [1,3,0,6,11,0,9,8,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step272148 : Forces 13 101 13 [1,3,0,6,0,11,9,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272149 : Forces 13 101 13 [1,3,12,6,0,11,9,8,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step272150 : Forces 13 101 13 [1,3,0,6,12,11,9,8,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step272151 : Forces 13 101 13 [1,3,0,6,0,11,9,8,10,12,2,5] [] Required := by
  refine priced 10000 [(667,p 0x2239482c518828c2),(666,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step184389 : Forces 13 101 12 [1,3,0,6,0,11,9,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step272148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272149⟩, True.intro⟩, step272150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184390 : Forces 13 101 12 [1,3,0,6,0,0,9,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step115952 : Forces 13 101 11 [1,3,0,6,0,0,9,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step184386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184387⟩, True.intro⟩, step184388⟩, step184389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115953 : Forces 13 101 11 [1,3,0,6,0,0,9,8,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step62758 : Forces 13 101 10 [1,3,0,6,0,0,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step115948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115949⟩, True.intro⟩, step115950⟩, step115951⟩, True.intro⟩, True.intro⟩, step115952⟩, step115953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115954 : Forces 13 101 11 [1,3,0,6,0,0,0,8,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step115955 : Forces 13 101 11 [1,3,10,6,0,0,0,8,9,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step184391 : Forces 13 101 12 [1,3,0,6,10,0,0,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step184392 : Forces 13 101 12 [1,3,11,6,10,0,0,8,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step272152 : Forces 13 101 13 [1,3,0,6,10,11,0,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step272153 : Forces 13 101 13 [1,3,12,6,10,11,0,8,9,0,2,5] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step359729 : Forces 13 101 14 [1,3,0,6,10,11,12,8,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359730 : Forces 13 101 14 [1,3,13,6,10,11,12,8,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step359731 : Forces 13 101 14 [1,3,0,6,10,11,12,8,9,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step272154 : Forces 13 101 13 [1,3,0,6,10,11,12,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step359729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272155 : Forces 13 101 13 [1,3,0,6,10,11,0,8,9,12,2,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step184393 : Forces 13 101 12 [1,3,0,6,10,11,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step272152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272154⟩, True.intro⟩, True.intro⟩, step272155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272156 : Forces 13 101 13 [1,3,0,6,10,0,11,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step272157 : Forces 13 101 13 [1,3,12,6,10,0,11,8,9,0,2,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step272158 : Forces 13 101 13 [1,3,0,6,10,12,11,8,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step272159 : Forces 13 101 13 [1,3,0,6,10,0,11,8,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184394 : Forces 13 101 12 [1,3,0,6,10,0,11,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step272156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272157⟩, True.intro⟩, True.intro⟩, step272158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184395 : Forces 13 101 12 [1,3,0,6,10,0,0,8,9,11,2,5] [] Required := by
  refine priced 9999 [(667,p 0x134c831439882c518828c2),(666,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step115956 : Forces 13 101 11 [1,3,0,6,10,0,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step184391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184392⟩, True.intro⟩, True.intro⟩, step184393⟩, step184394⟩, True.intro⟩, True.intro⟩, step184395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184396 : Forces 13 101 12 [1,3,0,6,0,10,0,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step184397 : Forces 13 101 12 [1,3,11,6,0,10,0,8,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step184398 : Forces 13 101 12 [1,3,0,6,11,10,0,8,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step272160 : Forces 13 101 13 [1,3,0,6,0,10,11,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272161 : Forces 13 101 13 [1,3,12,6,0,10,11,8,9,0,2,5] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step272162 : Forces 13 101 13 [1,3,0,6,12,10,11,8,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step272163 : Forces 13 101 13 [1,3,0,6,0,10,11,8,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184399 : Forces 13 101 12 [1,3,0,6,0,10,11,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step272160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272161⟩, True.intro⟩, step272162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184400 : Forces 13 101 12 [1,3,0,6,0,10,0,8,9,11,2,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step115957 : Forces 13 101 11 [1,3,0,6,0,10,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step184396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184397⟩, True.intro⟩, step184398⟩, True.intro⟩, step184399⟩, True.intro⟩, True.intro⟩, step184400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184401 : Forces 13 101 12 [1,3,0,6,0,0,10,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step184402 : Forces 13 101 12 [1,3,11,6,0,0,10,8,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step184403 : Forces 13 101 12 [1,3,0,6,11,0,10,8,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step272164 : Forces 13 101 13 [1,3,0,6,0,11,10,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step272165 : Forces 13 101 13 [1,3,12,6,0,11,10,8,9,0,2,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step272166 : Forces 13 101 13 [1,3,0,6,12,11,10,8,9,0,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step272167 : Forces 13 101 13 [1,3,0,6,0,11,10,8,9,12,2,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step184404 : Forces 13 101 12 [1,3,0,6,0,11,10,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step272164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272165⟩, True.intro⟩, step272166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step272167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184405 : Forces 13 101 12 [1,3,0,6,0,0,10,8,9,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step115958 : Forces 13 101 11 [1,3,0,6,0,0,10,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step184401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184402⟩, True.intro⟩, step184403⟩, step184404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115959 : Forces 13 101 11 [1,3,0,6,0,0,0,8,9,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step62759 : Forces 13 101 10 [1,3,0,6,0,0,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step115954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115955⟩, True.intro⟩, step115956⟩, step115957⟩, step115958⟩, True.intro⟩, True.intro⟩, step115959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115960 : Forces 13 101 11 [1,3,0,6,0,0,0,8,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step115961 : Forces 13 101 11 [1,3,10,6,0,0,0,8,0,9,2,5] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step115962 : Forces 13 101 11 [1,3,0,6,10,0,0,8,0,9,2,5] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step272168 : Forces 13 101 13 [1,3,0,6,0,10,0,8,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step272169 : Forces 13 101 13 [1,3,12,6,0,10,0,8,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step359732 : Forces 13 101 14 [1,3,0,6,12,10,0,8,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359733 : Forces 13 101 14 [1,3,13,6,12,10,0,8,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409438 : Forces 13 101 15 [1,3,0,6,12,10,13,8,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409439 : Forces 13 101 15 [1,3,14,6,12,10,13,8,0,9,2,5] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step409440 : Forces 13 101 15 [1,3,0,6,12,10,13,8,14,9,2,5] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step359734 : Forces 13 101 14 [1,3,0,6,12,10,13,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step409438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359735 : Forces 13 101 14 [1,3,0,6,12,10,0,8,13,9,2,5] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step272170 : Forces 13 101 13 [1,3,0,6,12,10,0,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step359732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359734⟩, True.intro⟩, step359735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359736 : Forces 13 101 14 [1,3,0,6,0,10,12,8,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359737 : Forces 13 101 14 [1,3,13,6,0,10,12,8,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409441 : Forces 13 101 15 [1,3,0,6,13,10,12,8,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409442 : Forces 13 101 15 [1,3,14,6,13,10,12,8,0,9,2,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step409443 : Forces 13 101 15 [1,3,0,6,13,10,12,8,14,9,2,5] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step359738 : Forces 13 101 14 [1,3,0,6,13,10,12,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step409441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359739 : Forces 13 101 14 [1,3,0,6,0,10,12,8,13,9,2,5] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step272171 : Forces 13 101 13 [1,3,0,6,0,10,12,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step359736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359737⟩, True.intro⟩, step359738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272172 : Forces 13 101 13 [1,3,0,6,0,10,0,8,12,9,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step184406 : Forces 13 101 12 [1,3,0,6,0,10,0,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step272168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272169⟩, True.intro⟩, step272170⟩, True.intro⟩, step272171⟩, True.intro⟩, step272172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115963 : Forces 13 101 11 [1,3,0,6,0,10,0,8,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step184406
  decide +kernel

theorem step272173 : Forces 13 101 13 [1,3,0,6,0,0,10,8,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step272174 : Forces 13 101 13 [1,3,12,6,0,0,10,8,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step272175 : Forces 13 101 13 [1,3,0,6,12,0,10,8,0,9,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step359740 : Forces 13 101 14 [1,3,0,6,0,12,10,8,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359741 : Forces 13 101 14 [1,3,13,6,0,12,10,8,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409444 : Forces 13 101 15 [1,3,0,6,13,12,10,8,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409445 : Forces 13 101 15 [1,3,14,6,13,12,10,8,0,9,2,5] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step409446 : Forces 13 101 15 [1,3,0,6,13,12,10,8,14,9,2,5] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step359742 : Forces 13 101 14 [1,3,0,6,13,12,10,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step409444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359743 : Forces 13 101 14 [1,3,0,6,0,12,10,8,13,9,2,5] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step272176 : Forces 13 101 13 [1,3,0,6,0,12,10,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step359740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359741⟩, True.intro⟩, step359742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step272177 : Forces 13 101 13 [1,3,0,6,0,0,10,8,12,9,2,5] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step184407 : Forces 13 101 12 [1,3,0,6,0,0,10,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step272173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step272174⟩, True.intro⟩, step272175⟩, step272176⟩, True.intro⟩, True.intro⟩, step272177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115964 : Forces 13 101 11 [1,3,0,6,0,0,10,8,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step184407
  decide +kernel

theorem step115965 : Forces 13 101 11 [1,3,0,6,0,0,0,8,10,9,2,5] [] Required := by
  refine priced 10000 [(667,p 0x269a239482c518828c2),(666,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step62760 : Forces 13 101 10 [1,3,0,6,0,0,0,8,0,9,2,5] [] Required := by
  refine splitGap ?_ step115960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115961⟩, True.intro⟩, step115962⟩, step115963⟩, step115964⟩, True.intro⟩, step115965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29497 : Forces 13 101 9 [1,3,0,6,0,0,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step62754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62755⟩, True.intro⟩, step62756⟩, step62757⟩, step62758⟩, True.intro⟩, step62759⟩, step62760⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
