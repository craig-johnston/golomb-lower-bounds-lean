import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44108 : Forces 13 101 9 [2,1,0,0,0,6,0,7,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44109 : Forces 13 101 9 [2,1,8,0,0,6,0,7,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step154434 : Forces 13 101 11 [2,1,0,8,0,6,0,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154435 : Forces 13 101 11 [2,1,10,8,0,6,0,7,0,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step235952 : Forces 13 101 12 [2,1,0,8,10,6,0,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step235953 : Forces 13 101 12 [2,1,11,8,10,6,0,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step235954 : Forces 13 101 12 [2,1,0,8,10,6,11,7,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step235955 : Forces 13 101 12 [2,1,0,8,10,6,0,7,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step331559 : Forces 13 101 13 [2,1,0,8,10,6,0,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step331560 : Forces 13 101 13 [2,1,12,8,10,6,0,7,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step331561 : Forces 13 101 13 [2,1,0,8,10,6,12,7,0,11,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step395493 : Forces 13 101 14 [2,1,0,8,10,6,0,7,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step395494 : Forces 13 101 14 [2,1,13,8,10,6,0,7,12,11,4,5] [] Required := by
  refine collision 1 5 8 12 32 ?_
  decide +kernel

theorem step395495 : Forces 13 101 14 [2,1,0,8,10,6,13,7,12,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step331562 : Forces 13 101 13 [2,1,0,8,10,6,0,7,12,11,4,5] [] Required := by
  refine splitGap ?_ step395493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235956 : Forces 13 101 12 [2,1,0,8,10,6,0,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step331559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331561⟩, True.intro⟩, step331562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154436 : Forces 13 101 11 [2,1,0,8,10,6,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step235952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235954⟩, True.intro⟩, step235955⟩, step235956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235957 : Forces 13 101 12 [2,1,0,8,0,6,10,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step235958 : Forces 13 101 12 [2,1,11,8,0,6,10,7,0,0,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(3334,p 0x94a4294a)] ?_
  decide +kernel

theorem step235959 : Forces 13 101 12 [2,1,0,8,11,6,10,7,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step331563 : Forces 13 101 13 [2,1,0,8,0,6,10,7,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331564 : Forces 13 101 13 [2,1,12,8,0,6,10,7,11,0,4,5] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step331565 : Forces 13 101 13 [2,1,0,8,12,6,10,7,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step331566 : Forces 13 101 13 [2,1,0,8,0,6,10,7,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step235960 : Forces 13 101 12 [2,1,0,8,0,6,10,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step331563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331564⟩, True.intro⟩, step331565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331567 : Forces 13 101 13 [2,1,0,8,0,6,10,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331568 : Forces 13 101 13 [2,1,12,8,0,6,10,7,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step331569 : Forces 13 101 13 [2,1,0,8,12,6,10,7,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step331570 : Forces 13 101 13 [2,1,0,8,0,6,10,7,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step235961 : Forces 13 101 12 [2,1,0,8,0,6,10,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step331567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331568⟩, True.intro⟩, step331569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154437 : Forces 13 101 11 [2,1,0,8,0,6,10,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step235957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235958⟩, True.intro⟩, step235959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235960⟩, step235961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235962 : Forces 13 101 12 [2,1,0,8,0,6,0,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235963 : Forces 13 101 12 [2,1,11,8,0,6,0,7,10,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step235964 : Forces 13 101 12 [2,1,0,8,11,6,0,7,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step235965 : Forces 13 101 12 [2,1,0,8,0,6,11,7,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step235966 : Forces 13 101 12 [2,1,0,8,0,6,0,7,10,11,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154438 : Forces 13 101 11 [2,1,0,8,0,6,0,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step235962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235963⟩, True.intro⟩, step235964⟩, True.intro⟩, step235965⟩, True.intro⟩, True.intro⟩, step235966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235967 : Forces 13 101 12 [2,1,0,8,0,6,0,7,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235968 : Forces 13 101 12 [2,1,11,8,0,6,0,7,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step235969 : Forces 13 101 12 [2,1,0,8,11,6,0,7,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step331571 : Forces 13 101 13 [2,1,0,8,0,6,11,7,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331572 : Forces 13 101 13 [2,1,12,8,0,6,11,7,0,10,4,5] [] Required := by
  refine priced 16 [(1,p 0x3262503462902946),(4,p 0x4c94a0314a),(3,p 0x294a)] ?_
  decide +kernel

theorem step331573 : Forces 13 101 13 [2,1,0,8,12,6,11,7,0,10,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331574 : Forces 13 101 13 [2,1,0,8,0,6,11,7,12,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step235970 : Forces 13 101 12 [2,1,0,8,0,6,11,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step331571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331572⟩, True.intro⟩, step331573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235971 : Forces 13 101 12 [2,1,0,8,0,6,0,7,11,10,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154439 : Forces 13 101 11 [2,1,0,8,0,6,0,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step235967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235968⟩, True.intro⟩, step235969⟩, True.intro⟩, step235970⟩, True.intro⟩, step235971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91191 : Forces 13 101 10 [2,1,0,8,0,6,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step154434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154435⟩, True.intro⟩, step154436⟩, True.intro⟩, step154437⟩, True.intro⟩, step154438⟩, step154439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44110 : Forces 13 101 9 [2,1,0,8,0,6,0,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91191
  decide +kernel

theorem step154440 : Forces 13 101 11 [2,1,0,0,8,6,0,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step154441 : Forces 13 101 11 [2,1,10,0,8,6,0,7,0,0,4,5] [] Required := by
  refine priced 10002 [(513,p 0x1964c4a0992730939478c41862083102),(1282,p 0xca64a504473982908),(769,p 0x2e992940739c2108),(257,p 0x94a439ce)] ?_
  decide +kernel

theorem step235972 : Forces 13 101 12 [2,1,0,10,8,6,0,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step235973 : Forces 13 101 12 [2,1,11,10,8,6,0,7,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step235974 : Forces 13 101 12 [2,1,0,10,8,6,11,7,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step235975 : Forces 13 101 12 [2,1,0,10,8,6,0,7,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step331575 : Forces 13 101 13 [2,1,0,10,8,6,0,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step331576 : Forces 13 101 13 [2,1,12,10,8,6,0,7,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331577 : Forces 13 101 13 [2,1,0,10,8,6,12,7,0,11,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step395496 : Forces 13 101 14 [2,1,0,10,8,6,0,7,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step395497 : Forces 13 101 14 [2,1,13,10,8,6,0,7,12,11,4,5] [] Required := by
  refine collision 1 5 8 12 32 ?_
  decide +kernel

theorem step395498 : Forces 13 101 14 [2,1,0,10,8,6,13,7,12,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step331578 : Forces 13 101 13 [2,1,0,10,8,6,0,7,12,11,4,5] [] Required := by
  refine splitGap ?_ step395496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235976 : Forces 13 101 12 [2,1,0,10,8,6,0,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step331575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331577⟩, True.intro⟩, step331578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154442 : Forces 13 101 11 [2,1,0,10,8,6,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step235972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235974⟩, True.intro⟩, step235975⟩, step235976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235977 : Forces 13 101 12 [2,1,0,0,8,6,10,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step235978 : Forces 13 101 12 [2,1,11,0,8,6,10,7,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step235979 : Forces 13 101 12 [2,1,0,11,8,6,10,7,0,0,4,5] [] Required := by
  refine priced 10005 [(556,p 0x65931281693894984a4a34618830c2),(555,p 0xcaa4a501c318818c2),(556,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331579 : Forces 13 101 13 [2,1,0,0,8,6,10,7,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331580 : Forces 13 101 13 [2,1,12,0,8,6,10,7,11,0,4,5] [] Required := by
  refine priced 10004 [(667,p 0x19314918a40b51c78c41862083102),(1333,p 0xb5282108)] ?_
  decide +kernel

theorem step331581 : Forces 13 101 13 [2,1,0,12,8,6,10,7,11,0,4,5] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c3c718830c2)] ?_
  decide +kernel

theorem step331582 : Forces 13 101 13 [2,1,0,0,8,6,10,7,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step235980 : Forces 13 101 12 [2,1,0,0,8,6,10,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step331579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331580⟩, step331581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235981 : Forces 13 101 12 [2,1,0,0,8,6,10,7,0,11,4,5] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step154443 : Forces 13 101 11 [2,1,0,0,8,6,10,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step235977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235978⟩, step235979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235980⟩, step235981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235982 : Forces 13 101 12 [2,1,0,0,8,6,0,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step235983 : Forces 13 101 12 [2,1,11,0,8,6,0,7,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step331583 : Forces 13 101 13 [2,1,0,11,8,6,0,7,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step331584 : Forces 13 101 13 [2,1,12,11,8,6,0,7,10,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step331585 : Forces 13 101 13 [2,1,0,11,8,6,12,7,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step395499 : Forces 13 101 14 [2,1,0,11,8,6,0,7,10,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step395500 : Forces 13 101 14 [2,1,13,11,8,6,0,7,10,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step395501 : Forces 13 101 14 [2,1,0,11,8,6,13,7,10,12,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step331586 : Forces 13 101 13 [2,1,0,11,8,6,0,7,10,12,4,5] [] Required := by
  refine splitGap ?_ step395499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235984 : Forces 13 101 12 [2,1,0,11,8,6,0,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step331583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331585⟩, True.intro⟩, True.intro⟩, step331586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235985 : Forces 13 101 12 [2,1,0,0,8,6,11,7,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step331587 : Forces 13 101 13 [2,1,0,0,8,6,0,7,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step331588 : Forces 13 101 13 [2,1,12,0,8,6,0,7,10,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331589 : Forces 13 101 13 [2,1,0,12,8,6,0,7,10,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step331590 : Forces 13 101 13 [2,1,0,0,8,6,12,7,10,11,4,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step235986 : Forces 13 101 12 [2,1,0,0,8,6,0,7,10,11,4,5] [] Required := by
  refine splitGap ?_ step331587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331588⟩, step331589⟩, True.intro⟩, True.intro⟩, step331590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154444 : Forces 13 101 11 [2,1,0,0,8,6,0,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step235982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235983⟩, step235984⟩, True.intro⟩, True.intro⟩, step235985⟩, True.intro⟩, True.intro⟩, step235986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154445 : Forces 13 101 11 [2,1,0,0,8,6,0,7,0,10,4,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step91192 : Forces 13 101 10 [2,1,0,0,8,6,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step154440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154441⟩, step154442⟩, True.intro⟩, True.intro⟩, step154443⟩, True.intro⟩, step154444⟩, step154445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44111 : Forces 13 101 9 [2,1,0,0,8,6,0,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91192
  decide +kernel

theorem step154446 : Forces 13 101 11 [2,1,0,0,0,6,8,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step154447 : Forces 13 101 11 [2,1,10,0,0,6,8,7,0,0,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x32992940949c6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step235987 : Forces 13 101 12 [2,1,0,10,0,6,8,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step235988 : Forces 13 101 12 [2,1,11,10,0,6,8,7,0,0,4,5] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step235989 : Forces 13 101 12 [2,1,0,10,11,6,8,7,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step331591 : Forces 13 101 13 [2,1,0,10,0,6,8,7,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331592 : Forces 13 101 13 [2,1,12,10,0,6,8,7,11,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step331593 : Forces 13 101 13 [2,1,0,10,12,6,8,7,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step331594 : Forces 13 101 13 [2,1,0,10,0,6,8,7,11,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step235990 : Forces 13 101 12 [2,1,0,10,0,6,8,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step331591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331592⟩, True.intro⟩, step331593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235991 : Forces 13 101 12 [2,1,0,10,0,6,8,7,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step154448 : Forces 13 101 11 [2,1,0,10,0,6,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step235987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235988⟩, True.intro⟩, step235989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235990⟩, step235991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154449 : Forces 13 101 11 [2,1,0,0,10,6,8,7,0,0,4,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step154450 : Forces 13 101 11 [2,1,0,0,0,6,8,7,10,0,4,5] [] Required := by
  refine priced 10002 [(833,p 0x64c524529044d24418820c2),(834,p 0x325a9244d24418820c2)] ?_
  decide +kernel

theorem step154451 : Forces 13 101 11 [2,1,0,0,0,6,8,7,0,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step91193 : Forces 13 101 10 [2,1,0,0,0,6,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step154446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154447⟩, step154448⟩, step154449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154450⟩, step154451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44112 : Forces 13 101 9 [2,1,0,0,0,6,8,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91193
  decide +kernel

theorem step154452 : Forces 13 101 11 [2,1,0,0,0,6,0,7,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step154453 : Forces 13 101 11 [2,1,10,0,0,6,0,7,8,0,4,5] [] Required := by
  refine priced 20 [(1,p 0x19314916a41324e61e68a41852082102),(1,p 0x19314916a41324e61e68841842082102),(2,p 0x5a941ce71a2108),(4,p 0x1ce7162108)] ?_
  decide +kernel

theorem step235992 : Forces 13 101 12 [2,1,0,10,0,6,0,7,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235993 : Forces 13 101 12 [2,1,11,10,0,6,0,7,8,0,4,5] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step331595 : Forces 13 101 13 [2,1,0,10,11,6,0,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step331596 : Forces 13 101 13 [2,1,12,10,11,6,0,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step331597 : Forces 13 101 13 [2,1,0,10,11,6,12,7,8,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331598 : Forces 13 101 13 [2,1,0,10,11,6,0,7,8,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step235994 : Forces 13 101 12 [2,1,0,10,11,6,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step331595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331597⟩, True.intro⟩, True.intro⟩, step331598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331599 : Forces 13 101 13 [2,1,0,10,0,6,11,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331600 : Forces 13 101 13 [2,1,12,10,0,6,11,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step331601 : Forces 13 101 13 [2,1,0,10,12,6,11,7,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331602 : Forces 13 101 13 [2,1,0,10,0,6,11,7,8,12,4,5] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step235995 : Forces 13 101 12 [2,1,0,10,0,6,11,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step331599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331600⟩, True.intro⟩, step331601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235996 : Forces 13 101 12 [2,1,0,10,0,6,0,7,8,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step154454 : Forces 13 101 11 [2,1,0,10,0,6,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step235992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235993⟩, True.intro⟩, step235994⟩, True.intro⟩, step235995⟩, True.intro⟩, True.intro⟩, step235996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235997 : Forces 13 101 12 [2,1,0,0,10,6,0,7,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step235998 : Forces 13 101 12 [2,1,11,0,10,6,0,7,8,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step331603 : Forces 13 101 13 [2,1,0,11,10,6,0,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step331604 : Forces 13 101 13 [2,1,12,11,10,6,0,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step331605 : Forces 13 101 13 [2,1,0,11,10,6,12,7,8,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331606 : Forces 13 101 13 [2,1,0,11,10,6,0,7,8,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step235999 : Forces 13 101 12 [2,1,0,11,10,6,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step331603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331605⟩, True.intro⟩, True.intro⟩, step331606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331607 : Forces 13 101 13 [2,1,0,0,10,6,11,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331608 : Forces 13 101 13 [2,1,12,0,10,6,11,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step331609 : Forces 13 101 13 [2,1,0,12,10,6,11,7,8,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step331610 : Forces 13 101 13 [2,1,0,0,10,6,11,7,8,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step236000 : Forces 13 101 12 [2,1,0,0,10,6,11,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step331607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331608⟩, step331609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236001 : Forces 13 101 12 [2,1,0,0,10,6,0,7,8,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step154455 : Forces 13 101 11 [2,1,0,0,10,6,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step235997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235998⟩, step235999⟩, True.intro⟩, True.intro⟩, step236000⟩, True.intro⟩, True.intro⟩, step236001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236002 : Forces 13 101 12 [2,1,0,0,0,6,10,7,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step236003 : Forces 13 101 12 [2,1,11,0,0,6,10,7,8,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step331611 : Forces 13 101 13 [2,1,0,11,0,6,10,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331612 : Forces 13 101 13 [2,1,12,11,0,6,10,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step331613 : Forces 13 101 13 [2,1,0,11,12,6,10,7,8,0,4,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step331614 : Forces 13 101 13 [2,1,0,11,0,6,10,7,8,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236004 : Forces 13 101 12 [2,1,0,11,0,6,10,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step331611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331612⟩, True.intro⟩, step331613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236005 : Forces 13 101 12 [2,1,0,0,11,6,10,7,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step236006 : Forces 13 101 12 [2,1,0,0,0,6,10,7,8,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step154456 : Forces 13 101 11 [2,1,0,0,0,6,10,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step236002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236003⟩, step236004⟩, step236005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154457 : Forces 13 101 11 [2,1,0,0,0,6,0,7,8,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step91194 : Forces 13 101 10 [2,1,0,0,0,6,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step154452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154453⟩, step154454⟩, step154455⟩, True.intro⟩, step154456⟩, True.intro⟩, True.intro⟩, step154457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44113 : Forces 13 101 9 [2,1,0,0,0,6,0,7,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91194
  decide +kernel

theorem step154458 : Forces 13 101 11 [2,1,0,0,0,6,0,7,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step154459 : Forces 13 101 11 [2,1,10,0,0,6,0,7,0,8,4,5] [] Required := by
  refine priced 10000 [(333,p 0xc96941120e61a68841842082102),(334,p 0xc9694111ce61a68841842082102),(333,p 0xc9494111ce61a48841842082102),(3333,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step236007 : Forces 13 101 12 [2,1,0,10,0,6,0,7,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236008 : Forces 13 101 12 [2,1,11,10,0,6,0,7,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step236009 : Forces 13 101 12 [2,1,0,10,11,6,0,7,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step236010 : Forces 13 101 12 [2,1,0,10,0,6,11,7,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step236011 : Forces 13 101 12 [2,1,0,10,0,6,0,7,11,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154460 : Forces 13 101 11 [2,1,0,10,0,6,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step236007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236008⟩, True.intro⟩, step236009⟩, True.intro⟩, step236010⟩, True.intro⟩, step236011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236012 : Forces 13 101 12 [2,1,0,0,10,6,0,7,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step236013 : Forces 13 101 12 [2,1,11,0,10,6,0,7,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step395502 : Forces 13 101 14 [2,1,0,11,10,6,0,7,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step395503 : Forces 13 101 14 [2,1,13,11,10,6,0,7,0,8,4,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step428872 : Forces 13 101 15 [2,1,0,11,10,6,13,7,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428873 : Forces 13 101 15 [2,1,14,11,10,6,13,7,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428874 : Forces 13 101 15 [2,1,0,11,10,6,13,7,14,8,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step395504 : Forces 13 101 14 [2,1,0,11,10,6,13,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step428872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395505 : Forces 13 101 14 [2,1,0,11,10,6,0,7,13,8,4,5] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step331615 : Forces 13 101 13 [2,1,0,11,10,6,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step395502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395504⟩, True.intro⟩, step395505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236014 : Forces 13 101 12 [2,1,0,11,10,6,0,7,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step331615
  decide +kernel

theorem step236015 : Forces 13 101 12 [2,1,0,0,10,6,11,7,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step236016 : Forces 13 101 12 [2,1,0,0,10,6,0,7,11,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step154461 : Forces 13 101 11 [2,1,0,0,10,6,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step236012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236013⟩, step236014⟩, True.intro⟩, True.intro⟩, step236015⟩, True.intro⟩, step236016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154462 : Forces 13 101 11 [2,1,0,0,0,6,10,7,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step154463 : Forces 13 101 11 [2,1,0,0,0,6,0,7,10,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step91195 : Forces 13 101 10 [2,1,0,0,0,6,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step154458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154459⟩, step154460⟩, step154461⟩, True.intro⟩, step154462⟩, True.intro⟩, step154463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44114 : Forces 13 101 9 [2,1,0,0,0,6,0,7,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step91195
  decide +kernel

theorem step19669 : Forces 13 101 8 [2,1,0,0,0,6,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step44108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44109⟩, step44110⟩, step44111⟩, True.intro⟩, step44112⟩, True.intro⟩, step44113⟩, step44114⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
