import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step150336 : Forces 13 101 11 [1,6,0,0,0,4,0,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step150337 : Forces 13 101 11 [1,6,10,0,0,4,0,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step229547 : Forces 13 101 12 [1,6,0,10,0,4,0,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229548 : Forces 13 101 12 [1,6,11,10,0,4,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step323302 : Forces 13 101 13 [1,6,0,10,11,4,0,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step390556 : Forces 13 101 14 [1,6,12,10,11,4,0,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step390557 : Forces 13 101 14 [1,6,12,10,11,4,13,8,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step390558 : Forces 13 101 14 [1,6,12,10,11,4,0,8,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step323303 : Forces 13 101 13 [1,6,12,10,11,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step390556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390557⟩, True.intro⟩, True.intro⟩, step390558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390559 : Forces 13 101 14 [1,6,0,10,11,4,12,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390560 : Forces 13 101 14 [1,6,13,10,11,4,12,8,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step390561 : Forces 13 101 14 [1,6,0,10,11,4,12,8,9,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step323304 : Forces 13 101 13 [1,6,0,10,11,4,12,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step390559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323305 : Forces 13 101 13 [1,6,0,10,11,4,0,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229549 : Forces 13 101 12 [1,6,0,10,11,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step323302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323304⟩, True.intro⟩, True.intro⟩, step323305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323306 : Forces 13 101 13 [1,6,0,10,0,4,11,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323307 : Forces 13 101 13 [1,6,12,10,0,4,11,8,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step390562 : Forces 13 101 14 [1,6,0,10,12,4,11,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390563 : Forces 13 101 14 [1,6,13,10,12,4,11,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step390564 : Forces 13 101 14 [1,6,0,10,12,4,11,8,9,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step323308 : Forces 13 101 13 [1,6,0,10,12,4,11,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step390562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323309 : Forces 13 101 13 [1,6,0,10,0,4,11,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229550 : Forces 13 101 12 [1,6,0,10,0,4,11,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step323306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323307⟩, True.intro⟩, step323308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323310 : Forces 13 101 13 [1,6,0,10,0,4,0,8,9,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323311 : Forces 13 101 13 [1,6,12,10,0,4,0,8,9,11,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step323312 : Forces 13 101 13 [1,6,0,10,12,4,0,8,9,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step323313 : Forces 13 101 13 [1,6,0,10,0,4,12,8,9,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step229551 : Forces 13 101 12 [1,6,0,10,0,4,0,8,9,11,3,2] [] Required := by
  refine splitGap ?_ step323310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323311⟩, True.intro⟩, step323312⟩, True.intro⟩, step323313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150338 : Forces 13 101 11 [1,6,0,10,0,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step229547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229548⟩, True.intro⟩, step229549⟩, True.intro⟩, step229550⟩, True.intro⟩, True.intro⟩, step229551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229552 : Forces 13 101 12 [1,6,0,0,10,4,0,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step229553 : Forces 13 101 12 [1,6,11,0,10,4,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step323314 : Forces 13 101 13 [1,6,0,11,10,4,0,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step390565 : Forces 13 101 14 [1,6,12,11,10,4,0,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step390566 : Forces 13 101 14 [1,6,12,11,10,4,13,8,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step390567 : Forces 13 101 14 [1,6,12,11,10,4,0,8,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step323315 : Forces 13 101 13 [1,6,12,11,10,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step390565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390566⟩, True.intro⟩, True.intro⟩, step390567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390568 : Forces 13 101 14 [1,6,0,11,10,4,12,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390569 : Forces 13 101 14 [1,6,13,11,10,4,12,8,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step390570 : Forces 13 101 14 [1,6,0,11,10,4,12,8,9,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step323316 : Forces 13 101 13 [1,6,0,11,10,4,12,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step390568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323317 : Forces 13 101 13 [1,6,0,11,10,4,0,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229554 : Forces 13 101 12 [1,6,0,11,10,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step323314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323316⟩, True.intro⟩, True.intro⟩, step323317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323318 : Forces 13 101 13 [1,6,0,0,10,4,11,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step323319 : Forces 13 101 13 [1,6,12,0,10,4,11,8,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step390571 : Forces 13 101 14 [1,6,0,12,10,4,11,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390572 : Forces 13 101 14 [1,6,13,12,10,4,11,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step390573 : Forces 13 101 14 [1,6,0,12,10,4,11,8,9,13,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step323320 : Forces 13 101 13 [1,6,0,12,10,4,11,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step390571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323321 : Forces 13 101 13 [1,6,0,0,10,4,11,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229555 : Forces 13 101 12 [1,6,0,0,10,4,11,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step323318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323319⟩, step323320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229556 : Forces 13 101 12 [1,6,0,0,10,4,0,8,9,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150339 : Forces 13 101 11 [1,6,0,0,10,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step229552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229553⟩, step229554⟩, True.intro⟩, True.intro⟩, step229555⟩, True.intro⟩, True.intro⟩, step229556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229557 : Forces 13 101 12 [1,6,0,0,0,4,10,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step229558 : Forces 13 101 12 [1,6,11,0,0,4,10,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step323322 : Forces 13 101 13 [1,6,0,11,0,4,10,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323323 : Forces 13 101 13 [1,6,12,11,0,4,10,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step323324 : Forces 13 101 13 [1,6,0,11,12,4,10,8,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step323325 : Forces 13 101 13 [1,6,0,11,0,4,10,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229559 : Forces 13 101 12 [1,6,0,11,0,4,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step323322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323323⟩, True.intro⟩, step323324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323326 : Forces 13 101 13 [1,6,0,0,11,4,10,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step323327 : Forces 13 101 13 [1,6,12,0,11,4,10,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step323328 : Forces 13 101 13 [1,6,0,12,11,4,10,8,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step323329 : Forces 13 101 13 [1,6,0,0,11,4,10,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229560 : Forces 13 101 12 [1,6,0,0,11,4,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step323326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323327⟩, step323328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229561 : Forces 13 101 12 [1,6,0,0,0,4,10,8,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150340 : Forces 13 101 11 [1,6,0,0,0,4,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step229557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229558⟩, step229559⟩, step229560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150341 : Forces 13 101 11 [1,6,0,0,0,4,0,8,9,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step88052 : Forces 13 101 10 [1,6,0,0,0,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step150336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150337⟩, step150338⟩, step150339⟩, True.intro⟩, step150340⟩, True.intro⟩, True.intro⟩, step150341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150342 : Forces 13 101 11 [1,6,0,0,0,4,0,8,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step229562 : Forces 13 101 12 [1,6,10,0,0,4,0,8,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step390574 : Forces 13 101 14 [1,6,10,11,0,4,0,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step390575 : Forces 13 101 14 [1,6,10,11,13,4,0,8,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step390576 : Forces 13 101 14 [1,6,10,11,0,4,13,8,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step390577 : Forces 13 101 14 [1,6,10,11,0,4,0,8,13,9,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step323330 : Forces 13 101 13 [1,6,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step390574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390575⟩, True.intro⟩, step390576⟩, True.intro⟩, step390577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229563 : Forces 13 101 12 [1,6,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step323330
  decide +kernel

theorem step229564 : Forces 13 101 12 [1,6,10,0,11,4,0,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step229565 : Forces 13 101 12 [1,6,10,0,0,4,11,8,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x6494a06922106),(3,p 0x94a46922106)] ?_
  decide +kernel

theorem step229566 : Forces 13 101 12 [1,6,10,0,0,4,0,8,11,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step150343 : Forces 13 101 11 [1,6,10,0,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step229562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229563⟩, step229564⟩, True.intro⟩, step229565⟩, True.intro⟩, step229566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229567 : Forces 13 101 12 [1,6,0,10,0,4,0,8,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step390578 : Forces 13 101 14 [1,6,11,10,0,4,0,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step390579 : Forces 13 101 14 [1,6,11,10,13,4,0,8,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step390580 : Forces 13 101 14 [1,6,11,10,0,4,13,8,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step390581 : Forces 13 101 14 [1,6,11,10,0,4,0,8,13,9,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step323331 : Forces 13 101 13 [1,6,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step390578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390579⟩, True.intro⟩, step390580⟩, True.intro⟩, step390581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229568 : Forces 13 101 12 [1,6,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step323331
  decide +kernel

theorem step390582 : Forces 13 101 14 [1,6,0,10,11,4,0,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step448617 : Forces 13 101 17 [1,6,13,10,11,4,0,8,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step448618 : Forces 13 101 17 [1,6,13,10,11,4,16,8,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step448619 : Forces 13 101 17 [1,6,13,10,11,4,0,8,16,9,3,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step442239 : Forces 13 101 16 [1,6,13,10,11,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step448617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448618⟩, True.intro⟩, step448619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426206 : Forces 13 101 15 [1,6,13,10,11,4,0,8,0,9,3,2] [] Required := by
  refine advance 4 6 ?_ step442239
  decide +kernel

theorem step390583 : Forces 13 101 14 [1,6,13,10,11,4,0,8,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step426206
  decide +kernel

theorem step390584 : Forces 13 101 14 [1,6,0,10,11,4,13,8,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step390585 : Forces 13 101 14 [1,6,0,10,11,4,0,8,13,9,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step323332 : Forces 13 101 13 [1,6,0,10,11,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step390582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390584⟩, True.intro⟩, step390585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229569 : Forces 13 101 12 [1,6,0,10,11,4,0,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step323332
  decide +kernel

theorem step390586 : Forces 13 101 14 [1,6,0,10,0,4,11,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step390587 : Forces 13 101 14 [1,6,13,10,0,4,11,8,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step390588 : Forces 13 101 14 [1,6,0,10,13,4,11,8,0,9,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step448620 : Forces 13 101 17 [1,6,0,10,0,4,11,8,13,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step448621 : Forces 13 101 17 [1,6,16,10,0,4,11,8,13,9,3,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step448622 : Forces 13 101 17 [1,6,0,10,16,4,11,8,13,9,3,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step442240 : Forces 13 101 16 [1,6,0,10,0,4,11,8,13,9,3,2] [] Required := by
  refine splitGap ?_ step448620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448621⟩, True.intro⟩, step448622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426207 : Forces 13 101 15 [1,6,0,10,0,4,11,8,13,9,3,2] [] Required := by
  refine advance 5 7 ?_ step442240
  decide +kernel

theorem step390589 : Forces 13 101 14 [1,6,0,10,0,4,11,8,13,9,3,2] [] Required := by
  refine advance 9 12 ?_ step426207
  decide +kernel

theorem step323333 : Forces 13 101 13 [1,6,0,10,0,4,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step390586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390587⟩, True.intro⟩, step390588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229570 : Forces 13 101 12 [1,6,0,10,0,4,11,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step323333
  decide +kernel

theorem step229571 : Forces 13 101 12 [1,6,0,10,0,4,0,8,11,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step150344 : Forces 13 101 11 [1,6,0,10,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step229567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229568⟩, True.intro⟩, step229569⟩, True.intro⟩, step229570⟩, True.intro⟩, step229571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150345 : Forces 13 101 11 [1,6,0,0,10,4,0,8,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step150346 : Forces 13 101 11 [1,6,0,0,0,4,10,8,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step150347 : Forces 13 101 11 [1,6,0,0,0,4,0,8,10,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step88053 : Forces 13 101 10 [1,6,0,0,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step150342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150343⟩, step150344⟩, step150345⟩, True.intro⟩, step150346⟩, True.intro⟩, step150347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88054 : Forces 13 101 10 [1,6,0,0,0,4,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step150348 : Forces 13 101 11 [1,6,9,0,0,4,0,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step229572 : Forces 13 101 12 [1,6,9,10,0,4,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step229573 : Forces 13 101 12 [1,6,9,10,11,4,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step229574 : Forces 13 101 12 [1,6,9,10,0,4,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step229575 : Forces 13 101 12 [1,6,9,10,0,4,0,11,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step229576 : Forces 13 101 12 [1,6,9,10,0,4,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150349 : Forces 13 101 11 [1,6,9,10,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step229572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229573⟩, True.intro⟩, step229574⟩, step229575⟩, True.intro⟩, step229576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229577 : Forces 13 101 12 [1,6,9,0,10,4,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step323334 : Forces 13 101 13 [1,6,9,11,10,4,0,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step323335 : Forces 13 101 13 [1,6,9,11,10,4,12,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step323336 : Forces 13 101 13 [1,6,9,11,10,4,0,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step323337 : Forces 13 101 13 [1,6,9,11,10,4,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229578 : Forces 13 101 12 [1,6,9,11,10,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323335⟩, step323336⟩, True.intro⟩, step323337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229579 : Forces 13 101 12 [1,6,9,0,10,4,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step323338 : Forces 13 101 13 [1,6,9,0,10,4,0,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390590 : Forces 13 101 14 [1,6,9,12,10,4,0,11,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step390591 : Forces 13 101 14 [1,6,9,12,10,4,13,11,8,0,3,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step390592 : Forces 13 101 14 [1,6,9,12,10,4,0,11,8,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step323339 : Forces 13 101 13 [1,6,9,12,10,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step390590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390591⟩, True.intro⟩, True.intro⟩, step390592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323340 : Forces 13 101 13 [1,6,9,0,10,4,12,11,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step323341 : Forces 13 101 13 [1,6,9,0,10,4,0,11,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229580 : Forces 13 101 12 [1,6,9,0,10,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step323338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323339⟩, True.intro⟩, True.intro⟩, step323340⟩, True.intro⟩, True.intro⟩, step323341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229581 : Forces 13 101 12 [1,6,9,0,10,4,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150350 : Forces 13 101 11 [1,6,9,0,10,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step229577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229578⟩, True.intro⟩, True.intro⟩, step229579⟩, step229580⟩, True.intro⟩, step229581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229582 : Forces 13 101 12 [1,6,9,0,0,4,10,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step323342 : Forces 13 101 13 [1,6,9,11,0,4,10,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323343 : Forces 13 101 13 [1,6,9,11,12,4,10,0,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step323344 : Forces 13 101 13 [1,6,9,11,0,4,10,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step323345 : Forces 13 101 13 [1,6,9,11,0,4,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229583 : Forces 13 101 12 [1,6,9,11,0,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323343⟩, True.intro⟩, True.intro⟩, step323344⟩, True.intro⟩, step323345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229584 : Forces 13 101 12 [1,6,9,0,11,4,10,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step323346 : Forces 13 101 13 [1,6,9,0,0,4,10,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step323347 : Forces 13 101 13 [1,6,9,12,0,4,10,11,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step323348 : Forces 13 101 13 [1,6,9,0,12,4,10,11,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step323349 : Forces 13 101 13 [1,6,9,0,0,4,10,11,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229585 : Forces 13 101 12 [1,6,9,0,0,4,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step323346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323347⟩, step323348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229586 : Forces 13 101 12 [1,6,9,0,0,4,10,0,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150351 : Forces 13 101 11 [1,6,9,0,0,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step229582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229583⟩, step229584⟩, True.intro⟩, True.intro⟩, step229585⟩, True.intro⟩, step229586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229587 : Forces 13 101 12 [1,6,9,0,0,4,0,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step323350 : Forces 13 101 13 [1,6,9,11,0,4,0,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323351 : Forces 13 101 13 [1,6,9,11,12,4,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step323352 : Forces 13 101 13 [1,6,9,11,0,4,12,10,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step323353 : Forces 13 101 13 [1,6,9,11,0,4,0,10,8,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229588 : Forces 13 101 12 [1,6,9,11,0,4,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step323350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323351⟩, True.intro⟩, step323352⟩, True.intro⟩, True.intro⟩, step323353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229589 : Forces 13 101 12 [1,6,9,0,11,4,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step229590 : Forces 13 101 12 [1,6,9,0,0,4,11,10,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step229591 : Forces 13 101 12 [1,6,9,0,0,4,0,10,8,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150352 : Forces 13 101 11 [1,6,9,0,0,4,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step229587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229588⟩, step229589⟩, True.intro⟩, step229590⟩, True.intro⟩, True.intro⟩, step229591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150353 : Forces 13 101 11 [1,6,9,0,0,4,0,0,8,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step88055 : Forces 13 101 10 [1,6,9,0,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step150348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150349⟩, step150350⟩, True.intro⟩, step150351⟩, step150352⟩, True.intro⟩, step150353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150354 : Forces 13 101 11 [1,6,0,9,0,4,0,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229592 : Forces 13 101 12 [1,6,10,9,0,4,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step323354 : Forces 13 101 13 [1,6,10,9,11,4,0,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step323355 : Forces 13 101 13 [1,6,10,9,11,4,12,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step323356 : Forces 13 101 13 [1,6,10,9,11,4,0,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step323357 : Forces 13 101 13 [1,6,10,9,11,4,0,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229593 : Forces 13 101 12 [1,6,10,9,11,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323355⟩, step323356⟩, True.intro⟩, step323357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323358 : Forces 13 101 13 [1,6,10,9,0,4,11,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323359 : Forces 13 101 13 [1,6,10,9,12,4,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step390593 : Forces 13 101 14 [1,6,10,9,0,4,11,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step390594 : Forces 13 101 14 [1,6,10,9,13,4,11,12,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step390595 : Forces 13 101 14 [1,6,10,9,0,4,11,12,8,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step323360 : Forces 13 101 13 [1,6,10,9,0,4,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step390593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323361 : Forces 13 101 13 [1,6,10,9,0,4,11,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229594 : Forces 13 101 12 [1,6,10,9,0,4,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323359⟩, True.intro⟩, True.intro⟩, step323360⟩, True.intro⟩, step323361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229595 : Forces 13 101 12 [1,6,10,9,0,4,0,11,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step229596 : Forces 13 101 12 [1,6,10,9,0,4,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150355 : Forces 13 101 11 [1,6,10,9,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step229592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229593⟩, True.intro⟩, step229594⟩, step229595⟩, True.intro⟩, step229596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229597 : Forces 13 101 12 [1,6,0,9,10,4,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step323362 : Forces 13 101 13 [1,6,11,9,10,4,0,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step323363 : Forces 13 101 13 [1,6,11,9,10,4,12,0,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step323364 : Forces 13 101 13 [1,6,11,9,10,4,0,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step323365 : Forces 13 101 13 [1,6,11,9,10,4,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229598 : Forces 13 101 12 [1,6,11,9,10,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323363⟩, step323364⟩, True.intro⟩, step323365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323366 : Forces 13 101 13 [1,6,0,9,10,4,11,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323367 : Forces 13 101 13 [1,6,12,9,10,4,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step323368 : Forces 13 101 13 [1,6,0,9,10,4,11,12,8,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step323369 : Forces 13 101 13 [1,6,0,9,10,4,11,0,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229599 : Forces 13 101 12 [1,6,0,9,10,4,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323368⟩, True.intro⟩, step323369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229600 : Forces 13 101 12 [1,6,0,9,10,4,0,11,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step229601 : Forces 13 101 12 [1,6,0,9,10,4,0,0,8,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150356 : Forces 13 101 11 [1,6,0,9,10,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step229597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229599⟩, step229600⟩, True.intro⟩, step229601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229602 : Forces 13 101 12 [1,6,0,9,0,4,10,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step323370 : Forces 13 101 13 [1,6,11,9,0,4,10,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323371 : Forces 13 101 13 [1,6,11,9,12,4,10,0,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step323372 : Forces 13 101 13 [1,6,11,9,0,4,10,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step323373 : Forces 13 101 13 [1,6,11,9,0,4,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229603 : Forces 13 101 12 [1,6,11,9,0,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323371⟩, True.intro⟩, True.intro⟩, step323372⟩, True.intro⟩, step323373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323374 : Forces 13 101 13 [1,6,0,9,11,4,10,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390596 : Forces 13 101 14 [1,6,12,9,11,4,10,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step390597 : Forces 13 101 14 [1,6,12,9,11,4,10,13,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step390598 : Forces 13 101 14 [1,6,12,9,11,4,10,0,8,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step323375 : Forces 13 101 13 [1,6,12,9,11,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step390596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390597⟩, True.intro⟩, step390598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323376 : Forces 13 101 13 [1,6,0,9,11,4,10,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step323377 : Forces 13 101 13 [1,6,0,9,11,4,10,0,8,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step229604 : Forces 13 101 12 [1,6,0,9,11,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323376⟩, True.intro⟩, step323377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323378 : Forces 13 101 13 [1,6,0,9,0,4,10,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323379 : Forces 13 101 13 [1,6,12,9,0,4,10,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step323380 : Forces 13 101 13 [1,6,0,9,12,4,10,11,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step323381 : Forces 13 101 13 [1,6,0,9,0,4,10,11,8,12,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step229605 : Forces 13 101 12 [1,6,0,9,0,4,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step323378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323379⟩, True.intro⟩, step323380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229606 : Forces 13 101 12 [1,6,0,9,0,4,10,0,8,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150357 : Forces 13 101 11 [1,6,0,9,0,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step229602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229603⟩, True.intro⟩, step229604⟩, True.intro⟩, True.intro⟩, step229605⟩, True.intro⟩, step229606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229607 : Forces 13 101 12 [1,6,0,9,0,4,0,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229608 : Forces 13 101 12 [1,6,11,9,0,4,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step323382 : Forces 13 101 13 [1,6,0,9,11,4,0,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step323383 : Forces 13 101 13 [1,6,12,9,11,4,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step390599 : Forces 13 101 14 [1,6,0,9,11,4,12,10,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step390600 : Forces 13 101 14 [1,6,13,9,11,4,12,10,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step390601 : Forces 13 101 14 [1,6,0,9,11,4,12,10,8,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step323384 : Forces 13 101 13 [1,6,0,9,11,4,12,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step390599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323385 : Forces 13 101 13 [1,6,0,9,11,4,0,10,8,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step229609 : Forces 13 101 12 [1,6,0,9,11,4,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step323382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323384⟩, True.intro⟩, True.intro⟩, step323385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323386 : Forces 13 101 13 [1,6,0,9,0,4,11,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step323387 : Forces 13 101 13 [1,6,12,9,0,4,11,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step323388 : Forces 13 101 13 [1,6,0,9,12,4,11,10,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step323389 : Forces 13 101 13 [1,6,0,9,0,4,11,10,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229610 : Forces 13 101 12 [1,6,0,9,0,4,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step323386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323387⟩, True.intro⟩, step323388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323390 : Forces 13 101 13 [1,6,0,9,0,4,0,10,8,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323391 : Forces 13 101 13 [1,6,12,9,0,4,0,10,8,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step323392 : Forces 13 101 13 [1,6,0,9,12,4,0,10,8,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step323393 : Forces 13 101 13 [1,6,0,9,0,4,12,10,8,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step229611 : Forces 13 101 12 [1,6,0,9,0,4,0,10,8,11,3,2] [] Required := by
  refine splitGap ?_ step323390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323391⟩, True.intro⟩, step323392⟩, True.intro⟩, step323393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150358 : Forces 13 101 11 [1,6,0,9,0,4,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step229607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229608⟩, True.intro⟩, step229609⟩, True.intro⟩, step229610⟩, True.intro⟩, True.intro⟩, step229611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229612 : Forces 13 101 12 [1,6,0,9,0,4,0,0,8,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step229613 : Forces 13 101 12 [1,6,11,9,0,4,0,0,8,10,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step229614 : Forces 13 101 12 [1,6,0,9,11,4,0,0,8,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step229615 : Forces 13 101 12 [1,6,0,9,0,4,11,0,8,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step323394 : Forces 13 101 13 [1,6,0,9,0,4,0,11,8,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step323395 : Forces 13 101 13 [1,6,12,9,0,4,0,11,8,10,3,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step323396 : Forces 13 101 13 [1,6,0,9,12,4,0,11,8,10,3,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step323397 : Forces 13 101 13 [1,6,0,9,0,4,12,11,8,10,3,2] [] Required := by
  refine collision 6 8 8 12 23 ?_
  decide +kernel

theorem step229616 : Forces 13 101 12 [1,6,0,9,0,4,0,11,8,10,3,2] [] Required := by
  refine splitGap ?_ step323394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323395⟩, True.intro⟩, step323396⟩, True.intro⟩, step323397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150359 : Forces 13 101 11 [1,6,0,9,0,4,0,0,8,10,3,2] [] Required := by
  refine splitGap ?_ step229612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229613⟩, True.intro⟩, step229614⟩, True.intro⟩, step229615⟩, step229616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88056 : Forces 13 101 10 [1,6,0,9,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step150354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150355⟩, True.intro⟩, step150356⟩, True.intro⟩, step150357⟩, step150358⟩, True.intro⟩, step150359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150360 : Forces 13 101 11 [1,6,0,0,9,4,0,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step229617 : Forces 13 101 12 [1,6,10,0,9,4,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step323398 : Forces 13 101 13 [1,6,10,11,9,4,0,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step323399 : Forces 13 101 13 [1,6,10,11,9,4,12,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step323400 : Forces 13 101 13 [1,6,10,11,9,4,0,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step323401 : Forces 13 101 13 [1,6,10,11,9,4,0,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229618 : Forces 13 101 12 [1,6,10,11,9,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323399⟩, step323400⟩, True.intro⟩, step323401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323402 : Forces 13 101 13 [1,6,10,0,9,4,11,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426208 : Forces 13 101 15 [1,6,10,12,9,4,11,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426209 : Forces 13 101 15 [1,6,10,12,9,4,11,14,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step426210 : Forces 13 101 15 [1,6,10,12,9,4,11,0,8,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step390602 : Forces 13 101 14 [1,6,10,12,9,4,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step426208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426209⟩, True.intro⟩, step426210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323403 : Forces 13 101 13 [1,6,10,12,9,4,11,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390602
  decide +kernel

theorem step426211 : Forces 13 101 15 [1,6,10,0,9,4,11,12,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426212 : Forces 13 101 15 [1,6,10,14,9,4,11,12,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step426213 : Forces 13 101 15 [1,6,10,0,9,4,11,12,8,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step390603 : Forces 13 101 14 [1,6,10,0,9,4,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step426211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323404 : Forces 13 101 13 [1,6,10,0,9,4,11,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390603
  decide +kernel

theorem step323405 : Forces 13 101 13 [1,6,10,0,9,4,11,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229619 : Forces 13 101 12 [1,6,10,0,9,4,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323404⟩, True.intro⟩, step323405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323406 : Forces 13 101 13 [1,6,10,0,9,4,0,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step426214 : Forces 13 101 15 [1,6,10,12,9,4,0,11,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step426215 : Forces 13 101 15 [1,6,10,12,9,4,14,11,8,0,3,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step426216 : Forces 13 101 15 [1,6,10,12,9,4,0,11,8,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step390604 : Forces 13 101 14 [1,6,10,12,9,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step426214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426215⟩, True.intro⟩, True.intro⟩, step426216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323407 : Forces 13 101 13 [1,6,10,12,9,4,0,11,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390604
  decide +kernel

theorem step323408 : Forces 13 101 13 [1,6,10,0,9,4,12,11,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step323409 : Forces 13 101 13 [1,6,10,0,9,4,0,11,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229620 : Forces 13 101 12 [1,6,10,0,9,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step323406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323407⟩, True.intro⟩, True.intro⟩, step323408⟩, True.intro⟩, True.intro⟩, step323409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229621 : Forces 13 101 12 [1,6,10,0,9,4,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150361 : Forces 13 101 11 [1,6,10,0,9,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step229617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229618⟩, True.intro⟩, True.intro⟩, step229619⟩, step229620⟩, True.intro⟩, step229621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229622 : Forces 13 101 12 [1,6,0,10,9,4,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step323410 : Forces 13 101 13 [1,6,11,10,9,4,0,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step323411 : Forces 13 101 13 [1,6,11,10,9,4,12,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a),(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step323412 : Forces 13 101 13 [1,6,11,10,9,4,0,12,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step323413 : Forces 13 101 13 [1,6,11,10,9,4,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229623 : Forces 13 101 12 [1,6,11,10,9,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323411⟩, step323412⟩, True.intro⟩, step323413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323414 : Forces 13 101 13 [1,6,0,10,9,4,11,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323415 : Forces 13 101 13 [1,6,12,10,9,4,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step323416 : Forces 13 101 13 [1,6,0,10,9,4,11,12,8,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step323417 : Forces 13 101 13 [1,6,0,10,9,4,11,0,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229624 : Forces 13 101 12 [1,6,0,10,9,4,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323416⟩, True.intro⟩, step323417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229625 : Forces 13 101 12 [1,6,0,10,9,4,0,11,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step229626 : Forces 13 101 12 [1,6,0,10,9,4,0,0,8,11,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step150362 : Forces 13 101 11 [1,6,0,10,9,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step229622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229624⟩, step229625⟩, True.intro⟩, step229626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229627 : Forces 13 101 12 [1,6,0,0,9,4,10,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step323418 : Forces 13 101 13 [1,6,11,0,9,4,10,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step323419 : Forces 13 101 13 [1,6,11,12,9,4,10,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step442241 : Forces 13 101 16 [1,6,11,0,9,4,10,12,8,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442242 : Forces 13 101 16 [1,6,11,15,9,4,10,12,8,0,3,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step442243 : Forces 13 101 16 [1,6,11,0,9,4,10,12,8,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step426217 : Forces 13 101 15 [1,6,11,0,9,4,10,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step442241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390605 : Forces 13 101 14 [1,6,11,0,9,4,10,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step426217
  decide +kernel

theorem step323420 : Forces 13 101 13 [1,6,11,0,9,4,10,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390605
  decide +kernel

theorem step323421 : Forces 13 101 13 [1,6,11,0,9,4,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229628 : Forces 13 101 12 [1,6,11,0,9,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323420⟩, True.intro⟩, step323421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323422 : Forces 13 101 13 [1,6,0,11,9,4,10,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step323423 : Forces 13 101 13 [1,6,12,11,9,4,10,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step323424 : Forces 13 101 13 [1,6,0,11,9,4,10,12,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step323425 : Forces 13 101 13 [1,6,0,11,9,4,10,0,8,12,3,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step229629 : Forces 13 101 12 [1,6,0,11,9,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323424⟩, True.intro⟩, step323425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323426 : Forces 13 101 13 [1,6,0,0,9,4,10,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step323427 : Forces 13 101 13 [1,6,12,0,9,4,10,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step323428 : Forces 13 101 13 [1,6,0,12,9,4,10,11,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step323429 : Forces 13 101 13 [1,6,0,0,9,4,10,11,8,12,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step229630 : Forces 13 101 12 [1,6,0,0,9,4,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step323426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323427⟩, step323428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229631 : Forces 13 101 12 [1,6,0,0,9,4,10,0,8,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150363 : Forces 13 101 11 [1,6,0,0,9,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step229627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229628⟩, step229629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229630⟩, True.intro⟩, step229631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229632 : Forces 13 101 12 [1,6,0,0,9,4,0,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step229633 : Forces 13 101 12 [1,6,11,0,9,4,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step323430 : Forces 13 101 13 [1,6,0,11,9,4,0,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step323431 : Forces 13 101 13 [1,6,12,11,9,4,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step426218 : Forces 13 101 15 [1,6,0,11,9,4,12,10,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426219 : Forces 13 101 15 [1,6,14,11,9,4,12,10,8,0,3,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step426220 : Forces 13 101 15 [1,6,0,11,9,4,12,10,8,14,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step390606 : Forces 13 101 14 [1,6,0,11,9,4,12,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step426218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323432 : Forces 13 101 13 [1,6,0,11,9,4,12,10,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390606
  decide +kernel

theorem step323433 : Forces 13 101 13 [1,6,0,11,9,4,0,10,8,12,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step229634 : Forces 13 101 12 [1,6,0,11,9,4,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step323430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323432⟩, True.intro⟩, True.intro⟩, step323433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323434 : Forces 13 101 13 [1,6,0,0,9,4,11,10,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step323435 : Forces 13 101 13 [1,6,12,0,9,4,11,10,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step323436 : Forces 13 101 13 [1,6,0,12,9,4,11,10,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step323437 : Forces 13 101 13 [1,6,0,0,9,4,11,10,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229635 : Forces 13 101 12 [1,6,0,0,9,4,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step323434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323435⟩, step323436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323438 : Forces 13 101 13 [1,6,0,0,9,4,0,10,8,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step323439 : Forces 13 101 13 [1,6,12,0,9,4,0,10,8,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step442244 : Forces 13 101 16 [1,6,0,12,9,4,0,10,8,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step442245 : Forces 13 101 16 [1,6,15,12,9,4,0,10,8,11,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step442246 : Forces 13 101 16 [1,6,0,12,9,4,15,10,8,11,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step426221 : Forces 13 101 15 [1,6,0,12,9,4,0,10,8,11,3,2] [] Required := by
  refine splitGap ?_ step442244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390607 : Forces 13 101 14 [1,6,0,12,9,4,0,10,8,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426221
  decide +kernel

theorem step323440 : Forces 13 101 13 [1,6,0,12,9,4,0,10,8,11,3,2] [] Required := by
  refine advance 4 6 ?_ step390607
  decide +kernel

theorem step323441 : Forces 13 101 13 [1,6,0,0,9,4,12,10,8,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step229636 : Forces 13 101 12 [1,6,0,0,9,4,0,10,8,11,3,2] [] Required := by
  refine splitGap ?_ step323438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323439⟩, step323440⟩, True.intro⟩, True.intro⟩, step323441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150364 : Forces 13 101 11 [1,6,0,0,9,4,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step229632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229633⟩, step229634⟩, True.intro⟩, True.intro⟩, step229635⟩, True.intro⟩, True.intro⟩, step229636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150365 : Forces 13 101 11 [1,6,0,0,9,4,0,0,8,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step88057 : Forces 13 101 10 [1,6,0,0,9,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step150360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150361⟩, step150362⟩, True.intro⟩, True.intro⟩, step150363⟩, step150364⟩, True.intro⟩, step150365⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
