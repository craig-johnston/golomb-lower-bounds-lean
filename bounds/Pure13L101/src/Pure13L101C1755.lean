import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44087 : Forces 13 101 9 [2,1,0,7,0,6,0,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step44088 : Forces 13 101 9 [2,1,8,7,0,6,0,0,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44089 : Forces 13 101 9 [2,1,0,7,8,6,0,0,0,0,4,5] [] Required := by
  refine priced 10002 [(606,p 0x32cb2a92730839441c834618830c2),(152,p 0x32cb2992730839439c834618830c2),(151,p 0x32ca6890730739439c824418820c2),(606,p 0x2e9a239ce),(455,p 0x5494a439ce)] ?_
  decide +kernel

theorem step154368 : Forces 13 101 11 [2,1,0,7,0,6,8,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step154369 : Forces 13 101 11 [2,1,10,7,0,6,8,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step235802 : Forces 13 101 12 [2,1,0,7,10,6,8,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step235803 : Forces 13 101 12 [2,1,11,7,10,6,8,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step331410 : Forces 13 101 13 [2,1,0,7,10,6,8,11,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331411 : Forces 13 101 13 [2,1,12,7,10,6,8,11,0,0,4,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step331412 : Forces 13 101 13 [2,1,0,7,10,6,8,11,12,0,4,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step331413 : Forces 13 101 13 [2,1,0,7,10,6,8,11,0,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step235804 : Forces 13 101 12 [2,1,0,7,10,6,8,11,0,0,4,5] [] Required := by
  refine splitGap ?_ step331410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331412⟩, step331413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331414 : Forces 13 101 13 [2,1,0,7,10,6,8,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331415 : Forces 13 101 13 [2,1,12,7,10,6,8,0,11,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step331416 : Forces 13 101 13 [2,1,0,7,10,6,8,12,11,0,4,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step331417 : Forces 13 101 13 [2,1,0,7,10,6,8,0,11,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step235805 : Forces 13 101 12 [2,1,0,7,10,6,8,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step331414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331416⟩, True.intro⟩, step331417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331418 : Forces 13 101 13 [2,1,0,7,10,6,8,0,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step331419 : Forces 13 101 13 [2,1,12,7,10,6,8,0,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step331420 : Forces 13 101 13 [2,1,0,7,10,6,8,12,0,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step331421 : Forces 13 101 13 [2,1,0,7,10,6,8,0,12,11,4,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step235806 : Forces 13 101 12 [2,1,0,7,10,6,8,0,0,11,4,5] [] Required := by
  refine splitGap ?_ step331418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331420⟩, step331421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154370 : Forces 13 101 11 [2,1,0,7,10,6,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step235802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235804⟩, step235805⟩, step235806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235807 : Forces 13 101 12 [2,1,0,7,0,6,8,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step235808 : Forces 13 101 12 [2,1,11,7,0,6,8,10,0,0,4,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step235809 : Forces 13 101 12 [2,1,0,7,11,6,8,10,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331422 : Forces 13 101 13 [2,1,0,7,0,6,8,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331423 : Forces 13 101 13 [2,1,12,7,0,6,8,10,11,0,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x314a1e2948),(1666,p 0xc528314a)] ?_
  decide +kernel

theorem step331424 : Forces 13 101 13 [2,1,0,7,12,6,8,10,11,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331425 : Forces 13 101 13 [2,1,0,7,0,6,8,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step235810 : Forces 13 101 12 [2,1,0,7,0,6,8,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step331422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331423⟩, True.intro⟩, step331424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331426 : Forces 13 101 13 [2,1,0,7,0,6,8,10,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331427 : Forces 13 101 13 [2,1,12,7,0,6,8,10,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step331428 : Forces 13 101 13 [2,1,0,7,12,6,8,10,0,11,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step395478 : Forces 13 101 14 [2,1,0,7,0,6,8,10,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step395479 : Forces 13 101 14 [2,1,13,7,0,6,8,10,12,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step395480 : Forces 13 101 14 [2,1,0,7,13,6,8,10,12,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step331429 : Forces 13 101 13 [2,1,0,7,0,6,8,10,12,11,4,5] [] Required := by
  refine splitGap ?_ step395478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395479⟩, True.intro⟩, step395480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235811 : Forces 13 101 12 [2,1,0,7,0,6,8,10,0,11,4,5] [] Required := by
  refine splitGap ?_ step331426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331427⟩, True.intro⟩, step331428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154371 : Forces 13 101 11 [2,1,0,7,0,6,8,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step235807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235808⟩, True.intro⟩, step235809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235810⟩, step235811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235812 : Forces 13 101 12 [2,1,0,7,0,6,8,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step235813 : Forces 13 101 12 [2,1,11,7,0,6,8,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step331430 : Forces 13 101 13 [2,1,0,7,11,6,8,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331431 : Forces 13 101 13 [2,1,12,7,11,6,8,0,10,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step395481 : Forces 13 101 14 [2,1,0,7,11,6,8,12,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395482 : Forces 13 101 14 [2,1,13,7,11,6,8,12,10,0,4,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step395483 : Forces 13 101 14 [2,1,0,7,11,6,8,12,10,13,4,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step331432 : Forces 13 101 13 [2,1,0,7,11,6,8,12,10,0,4,5] [] Required := by
  refine splitGap ?_ step395481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331433 : Forces 13 101 13 [2,1,0,7,11,6,8,0,10,12,4,5] [] Required := by
  refine priced 6 [(1,p 0x4c941c420c24418820c2)] ?_
  decide +kernel

theorem step235814 : Forces 13 101 12 [2,1,0,7,11,6,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step331430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331432⟩, True.intro⟩, step331433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331434 : Forces 13 101 13 [2,1,0,7,0,6,8,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331435 : Forces 13 101 13 [2,1,12,7,0,6,8,11,10,0,4,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step331436 : Forces 13 101 13 [2,1,0,7,12,6,8,11,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step331437 : Forces 13 101 13 [2,1,0,7,0,6,8,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step235815 : Forces 13 101 12 [2,1,0,7,0,6,8,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step331434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331435⟩, True.intro⟩, step331436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235816 : Forces 13 101 12 [2,1,0,7,0,6,8,0,10,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step154372 : Forces 13 101 11 [2,1,0,7,0,6,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step235812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235813⟩, True.intro⟩, step235814⟩, True.intro⟩, True.intro⟩, step235815⟩, True.intro⟩, step235816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154373 : Forces 13 101 11 [2,1,0,7,0,6,8,0,0,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step91180 : Forces 13 101 10 [2,1,0,7,0,6,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step154368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154369⟩, True.intro⟩, step154370⟩, True.intro⟩, True.intro⟩, step154371⟩, step154372⟩, step154373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44090 : Forces 13 101 9 [2,1,0,7,0,6,8,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91180
  decide +kernel

theorem step154374 : Forces 13 101 11 [2,1,0,7,0,6,0,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154375 : Forces 13 101 11 [2,1,10,7,0,6,0,8,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step235817 : Forces 13 101 12 [2,1,0,7,10,6,0,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step235818 : Forces 13 101 12 [2,1,11,7,10,6,0,8,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step235819 : Forces 13 101 12 [2,1,0,7,10,6,11,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step235820 : Forces 13 101 12 [2,1,0,7,10,6,0,8,11,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step331438 : Forces 13 101 13 [2,1,0,7,10,6,0,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step331439 : Forces 13 101 13 [2,1,12,7,10,6,0,8,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step331440 : Forces 13 101 13 [2,1,0,7,10,6,12,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step331441 : Forces 13 101 13 [2,1,0,7,10,6,0,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step235821 : Forces 13 101 12 [2,1,0,7,10,6,0,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step331438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331440⟩, True.intro⟩, step331441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154376 : Forces 13 101 11 [2,1,0,7,10,6,0,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step235817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235819⟩, True.intro⟩, step235820⟩, step235821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235822 : Forces 13 101 12 [2,1,0,7,0,6,10,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step235823 : Forces 13 101 12 [2,1,11,7,0,6,10,8,0,0,4,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step235824 : Forces 13 101 12 [2,1,0,7,11,6,10,8,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331442 : Forces 13 101 13 [2,1,0,7,0,6,10,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331443 : Forces 13 101 13 [2,1,12,7,0,6,10,8,11,0,4,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step331444 : Forces 13 101 13 [2,1,0,7,12,6,10,8,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step331445 : Forces 13 101 13 [2,1,0,7,0,6,10,8,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step235825 : Forces 13 101 12 [2,1,0,7,0,6,10,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step331442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331443⟩, True.intro⟩, step331444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331446 : Forces 13 101 13 [2,1,0,7,0,6,10,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331447 : Forces 13 101 13 [2,1,12,7,0,6,10,8,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step331448 : Forces 13 101 13 [2,1,0,7,12,6,10,8,0,11,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331449 : Forces 13 101 13 [2,1,0,7,0,6,10,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step235826 : Forces 13 101 12 [2,1,0,7,0,6,10,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step331446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331447⟩, True.intro⟩, step331448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154377 : Forces 13 101 11 [2,1,0,7,0,6,10,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step235822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235823⟩, True.intro⟩, step235824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235825⟩, step235826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235827 : Forces 13 101 12 [2,1,0,7,0,6,0,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235828 : Forces 13 101 12 [2,1,11,7,0,6,0,8,10,0,4,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step235829 : Forces 13 101 12 [2,1,0,7,11,6,0,8,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step331450 : Forces 13 101 13 [2,1,0,7,0,6,11,8,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331451 : Forces 13 101 13 [2,1,12,7,0,6,11,8,10,0,4,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step331452 : Forces 13 101 13 [2,1,0,7,12,6,11,8,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step331453 : Forces 13 101 13 [2,1,0,7,0,6,11,8,10,12,4,5] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step235830 : Forces 13 101 12 [2,1,0,7,0,6,11,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step331450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331451⟩, True.intro⟩, step331452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235831 : Forces 13 101 12 [2,1,0,7,0,6,0,8,10,11,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154378 : Forces 13 101 11 [2,1,0,7,0,6,0,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step235827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235828⟩, True.intro⟩, step235829⟩, True.intro⟩, step235830⟩, True.intro⟩, True.intro⟩, step235831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235832 : Forces 13 101 12 [2,1,0,7,0,6,0,8,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235833 : Forces 13 101 12 [2,1,11,7,0,6,0,8,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step331454 : Forces 13 101 13 [2,1,0,7,11,6,0,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step331455 : Forces 13 101 13 [2,1,12,7,11,6,0,8,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step331456 : Forces 13 101 13 [2,1,0,7,11,6,12,8,0,10,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step395484 : Forces 13 101 14 [2,1,0,7,11,6,0,8,12,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step395485 : Forces 13 101 14 [2,1,13,7,11,6,0,8,12,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395486 : Forces 13 101 14 [2,1,0,7,11,6,13,8,12,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step331457 : Forces 13 101 13 [2,1,0,7,11,6,0,8,12,10,4,5] [] Required := by
  refine splitGap ?_ step395484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235834 : Forces 13 101 12 [2,1,0,7,11,6,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step331454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331456⟩, True.intro⟩, step331457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235835 : Forces 13 101 12 [2,1,0,7,0,6,11,8,0,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step235836 : Forces 13 101 12 [2,1,0,7,0,6,0,8,11,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step154379 : Forces 13 101 11 [2,1,0,7,0,6,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step235832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235833⟩, True.intro⟩, step235834⟩, True.intro⟩, step235835⟩, True.intro⟩, step235836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91181 : Forces 13 101 10 [2,1,0,7,0,6,0,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step154374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154375⟩, True.intro⟩, step154376⟩, True.intro⟩, step154377⟩, True.intro⟩, step154378⟩, step154379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44091 : Forces 13 101 9 [2,1,0,7,0,6,0,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91181
  decide +kernel

theorem step154380 : Forces 13 101 11 [2,1,0,7,0,6,0,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154381 : Forces 13 101 11 [2,1,10,7,0,6,0,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step235837 : Forces 13 101 12 [2,1,0,7,10,6,0,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step235838 : Forces 13 101 12 [2,1,11,7,10,6,0,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step235839 : Forces 13 101 12 [2,1,0,7,10,6,11,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step331458 : Forces 13 101 13 [2,1,0,7,10,6,0,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step331459 : Forces 13 101 13 [2,1,12,7,10,6,0,11,8,0,4,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step331460 : Forces 13 101 13 [2,1,0,7,10,6,12,11,8,0,4,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step331461 : Forces 13 101 13 [2,1,0,7,10,6,0,11,8,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step235840 : Forces 13 101 12 [2,1,0,7,10,6,0,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step331458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331460⟩, True.intro⟩, True.intro⟩, step331461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235841 : Forces 13 101 12 [2,1,0,7,10,6,0,0,8,11,4,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step154382 : Forces 13 101 11 [2,1,0,7,10,6,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step235837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235839⟩, step235840⟩, True.intro⟩, step235841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235842 : Forces 13 101 12 [2,1,0,7,0,6,10,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step235843 : Forces 13 101 12 [2,1,11,7,0,6,10,0,8,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step331462 : Forces 13 101 13 [2,1,0,7,11,6,10,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331463 : Forces 13 101 13 [2,1,12,7,11,6,10,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step395487 : Forces 13 101 14 [2,1,0,7,11,6,10,12,8,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395488 : Forces 13 101 14 [2,1,13,7,11,6,10,12,8,0,4,5] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step395489 : Forces 13 101 14 [2,1,0,7,11,6,10,12,8,13,4,5] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step331464 : Forces 13 101 13 [2,1,0,7,11,6,10,12,8,0,4,5] [] Required := by
  refine splitGap ?_ step395487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331465 : Forces 13 101 13 [2,1,0,7,11,6,10,0,8,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step235844 : Forces 13 101 12 [2,1,0,7,11,6,10,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step331462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331464⟩, True.intro⟩, step331465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331466 : Forces 13 101 13 [2,1,0,7,0,6,10,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331467 : Forces 13 101 13 [2,1,12,7,0,6,10,11,8,0,4,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step331468 : Forces 13 101 13 [2,1,0,7,12,6,10,11,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step331469 : Forces 13 101 13 [2,1,0,7,0,6,10,11,8,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step235845 : Forces 13 101 12 [2,1,0,7,0,6,10,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step331466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331467⟩, True.intro⟩, step331468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235846 : Forces 13 101 12 [2,1,0,7,0,6,10,0,8,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step154383 : Forces 13 101 11 [2,1,0,7,0,6,10,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step235842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235843⟩, True.intro⟩, step235844⟩, True.intro⟩, True.intro⟩, step235845⟩, True.intro⟩, step235846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235847 : Forces 13 101 12 [2,1,0,7,0,6,0,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235848 : Forces 13 101 12 [2,1,11,7,0,6,0,10,8,0,4,5] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step235849 : Forces 13 101 12 [2,1,0,7,11,6,0,10,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step331470 : Forces 13 101 13 [2,1,0,7,0,6,11,10,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331471 : Forces 13 101 13 [2,1,12,7,0,6,11,10,8,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x325a923462902946)] ?_
  decide +kernel

theorem step331472 : Forces 13 101 13 [2,1,0,7,12,6,11,10,8,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step331473 : Forces 13 101 13 [2,1,0,7,0,6,11,10,8,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step235850 : Forces 13 101 12 [2,1,0,7,0,6,11,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step331470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331471⟩, True.intro⟩, step331472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235851 : Forces 13 101 12 [2,1,0,7,0,6,0,10,8,11,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154384 : Forces 13 101 11 [2,1,0,7,0,6,0,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step235847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235848⟩, True.intro⟩, step235849⟩, True.intro⟩, step235850⟩, True.intro⟩, True.intro⟩, step235851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154385 : Forces 13 101 11 [2,1,0,7,0,6,0,0,8,10,4,5] [] Required := by
  refine priced 10002 [(1250,p 0x5d320e61e394824418820c2),(417,p 0x4d11ce61a314824418820c2)] ?_
  decide +kernel

theorem step91182 : Forces 13 101 10 [2,1,0,7,0,6,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step154380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154381⟩, True.intro⟩, step154382⟩, True.intro⟩, step154383⟩, step154384⟩, True.intro⟩, step154385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44092 : Forces 13 101 9 [2,1,0,7,0,6,0,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91182
  decide +kernel

theorem step44093 : Forces 13 101 9 [2,1,0,7,0,6,0,0,0,8,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(1666,p 0x44739c294a)] ?_
  decide +kernel

theorem step19666 : Forces 13 101 8 [2,1,0,7,0,6,0,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step44087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44088⟩, True.intro⟩, step44089⟩, True.intro⟩, step44090⟩, step44091⟩, step44092⟩, step44093⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
