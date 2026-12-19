import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22865 : Forces 13 101 9 [1,2,0,0,0,6,0,7,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22866 : Forces 13 101 9 [1,2,8,0,0,6,0,7,0,0,4,5] [] Required := by
  refine priced 10002 [(1429,p 0x32a92941120e61a58841842082102),(1428,p 0x2e992940f1ce61a2108),(1429,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step101750 : Forces 13 101 11 [1,2,0,8,0,6,0,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101751 : Forces 13 101 11 [1,2,10,8,0,6,0,7,0,0,4,5] [] Required := by
  refine priced 10000 [(256,p 0x1964c4a0992730f1ca40c51862883142),(770,p 0x32c92941320e61e3148),(1025,p 0x3299294111ce61a2948),(770,p 0x4a52)] ?_
  decide +kernel

theorem step167294 : Forces 13 101 12 [1,2,0,8,10,6,0,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step167295 : Forces 13 101 12 [1,2,11,8,10,6,0,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step167296 : Forces 13 101 12 [1,2,0,8,10,6,11,7,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step167297 : Forces 13 101 12 [1,2,0,8,10,6,0,7,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step254467 : Forces 13 101 13 [1,2,0,8,10,6,0,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step254468 : Forces 13 101 13 [1,2,12,8,10,6,0,7,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step254469 : Forces 13 101 13 [1,2,0,8,10,6,12,7,0,11,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step349714 : Forces 13 101 14 [1,2,0,8,10,6,0,7,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step349715 : Forces 13 101 14 [1,2,13,8,10,6,0,7,12,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349716 : Forces 13 101 14 [1,2,0,8,10,6,13,7,12,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step254470 : Forces 13 101 13 [1,2,0,8,10,6,0,7,12,11,4,5] [] Required := by
  refine splitGap ?_ step349714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167298 : Forces 13 101 12 [1,2,0,8,10,6,0,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step254467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254469⟩, True.intro⟩, step254470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101752 : Forces 13 101 11 [1,2,0,8,10,6,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step167294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167296⟩, True.intro⟩, step167297⟩, step167298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167299 : Forces 13 101 12 [1,2,0,8,0,6,10,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167300 : Forces 13 101 12 [1,2,11,8,0,6,10,7,0,0,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(1667,p 0x94a4314a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step167301 : Forces 13 101 12 [1,2,0,8,11,6,10,7,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step254471 : Forces 13 101 13 [1,2,0,8,0,6,10,7,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254472 : Forces 13 101 13 [1,2,12,8,0,6,10,7,11,0,4,5] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step254473 : Forces 13 101 13 [1,2,0,8,12,6,10,7,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step254474 : Forces 13 101 13 [1,2,0,8,0,6,10,7,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167302 : Forces 13 101 12 [1,2,0,8,0,6,10,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step254471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254472⟩, True.intro⟩, step254473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254475 : Forces 13 101 13 [1,2,0,8,0,6,10,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254476 : Forces 13 101 13 [1,2,12,8,0,6,10,7,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step254477 : Forces 13 101 13 [1,2,0,8,12,6,10,7,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step254478 : Forces 13 101 13 [1,2,0,8,0,6,10,7,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step167303 : Forces 13 101 12 [1,2,0,8,0,6,10,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step254475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254476⟩, True.intro⟩, step254477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101753 : Forces 13 101 11 [1,2,0,8,0,6,10,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step167299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167300⟩, True.intro⟩, step167301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167302⟩, step167303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167304 : Forces 13 101 12 [1,2,0,8,0,6,0,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167305 : Forces 13 101 12 [1,2,11,8,0,6,0,7,10,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step167306 : Forces 13 101 12 [1,2,0,8,11,6,0,7,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step167307 : Forces 13 101 12 [1,2,0,8,0,6,11,7,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step167308 : Forces 13 101 12 [1,2,0,8,0,6,0,7,10,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step101754 : Forces 13 101 11 [1,2,0,8,0,6,0,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step167304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167305⟩, True.intro⟩, step167306⟩, True.intro⟩, step167307⟩, True.intro⟩, True.intro⟩, step167308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167309 : Forces 13 101 12 [1,2,0,8,0,6,0,7,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167310 : Forces 13 101 12 [1,2,11,8,0,6,0,7,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step167311 : Forces 13 101 12 [1,2,0,8,11,6,0,7,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step254479 : Forces 13 101 13 [1,2,0,8,0,6,11,7,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254480 : Forces 13 101 13 [1,2,12,8,0,6,11,7,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step254481 : Forces 13 101 13 [1,2,0,8,12,6,11,7,0,10,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254482 : Forces 13 101 13 [1,2,0,8,0,6,11,7,12,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step167312 : Forces 13 101 12 [1,2,0,8,0,6,11,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step254479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254480⟩, True.intro⟩, step254481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167313 : Forces 13 101 12 [1,2,0,8,0,6,0,7,11,10,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step101755 : Forces 13 101 11 [1,2,0,8,0,6,0,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step167309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167310⟩, True.intro⟩, step167311⟩, True.intro⟩, step167312⟩, True.intro⟩, step167313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51290 : Forces 13 101 10 [1,2,0,8,0,6,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step101750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101751⟩, True.intro⟩, step101752⟩, True.intro⟩, step101753⟩, True.intro⟩, step101754⟩, step101755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22867 : Forces 13 101 9 [1,2,0,8,0,6,0,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51290
  decide +kernel

theorem step101756 : Forces 13 101 11 [1,2,0,0,8,6,0,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101757 : Forces 13 101 11 [1,2,10,0,8,6,0,7,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step167314 : Forces 13 101 12 [1,2,0,10,8,6,0,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step167315 : Forces 13 101 12 [1,2,11,10,8,6,0,7,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step167316 : Forces 13 101 12 [1,2,0,10,8,6,11,7,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step167317 : Forces 13 101 12 [1,2,0,10,8,6,0,7,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step254483 : Forces 13 101 13 [1,2,0,10,8,6,0,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step254484 : Forces 13 101 13 [1,2,12,10,8,6,0,7,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254485 : Forces 13 101 13 [1,2,0,10,8,6,12,7,0,11,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step349717 : Forces 13 101 14 [1,2,0,10,8,6,0,7,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step349718 : Forces 13 101 14 [1,2,13,10,8,6,0,7,12,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349719 : Forces 13 101 14 [1,2,0,10,8,6,13,7,12,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step254486 : Forces 13 101 13 [1,2,0,10,8,6,0,7,12,11,4,5] [] Required := by
  refine splitGap ?_ step349717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167318 : Forces 13 101 12 [1,2,0,10,8,6,0,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step254483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254485⟩, True.intro⟩, step254486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101758 : Forces 13 101 11 [1,2,0,10,8,6,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step167314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167316⟩, True.intro⟩, step167317⟩, step167318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167319 : Forces 13 101 12 [1,2,0,0,8,6,10,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167320 : Forces 13 101 12 [1,2,11,0,8,6,10,7,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step254487 : Forces 13 101 13 [1,2,0,11,8,6,10,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254488 : Forces 13 101 13 [1,2,12,11,8,6,10,7,0,0,4,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step254489 : Forces 13 101 13 [1,2,0,11,8,6,10,7,12,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step254490 : Forces 13 101 13 [1,2,0,11,8,6,10,7,0,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167321 : Forces 13 101 12 [1,2,0,11,8,6,10,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step254487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254489⟩, step254490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254491 : Forces 13 101 13 [1,2,0,0,8,6,10,7,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254492 : Forces 13 101 13 [1,2,12,0,8,6,10,7,11,0,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step254493 : Forces 13 101 13 [1,2,0,12,8,6,10,7,11,0,4,5] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step254494 : Forces 13 101 13 [1,2,0,0,8,6,10,7,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167322 : Forces 13 101 12 [1,2,0,0,8,6,10,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step254491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254492⟩, step254493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254495 : Forces 13 101 13 [1,2,0,0,8,6,10,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step254496 : Forces 13 101 13 [1,2,12,0,8,6,10,7,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254497 : Forces 13 101 13 [1,2,0,12,8,6,10,7,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step254498 : Forces 13 101 13 [1,2,0,0,8,6,10,7,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step167323 : Forces 13 101 12 [1,2,0,0,8,6,10,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step254495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254496⟩, step254497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101759 : Forces 13 101 11 [1,2,0,0,8,6,10,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step167319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167320⟩, step167321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167322⟩, step167323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167324 : Forces 13 101 12 [1,2,0,0,8,6,0,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step167325 : Forces 13 101 12 [1,2,11,0,8,6,0,7,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step254499 : Forces 13 101 13 [1,2,0,11,8,6,0,7,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step254500 : Forces 13 101 13 [1,2,12,11,8,6,0,7,10,0,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step254501 : Forces 13 101 13 [1,2,0,11,8,6,12,7,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step349720 : Forces 13 101 14 [1,2,0,11,8,6,0,7,10,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step349721 : Forces 13 101 14 [1,2,13,11,8,6,0,7,10,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step349722 : Forces 13 101 14 [1,2,0,11,8,6,13,7,10,12,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step254502 : Forces 13 101 13 [1,2,0,11,8,6,0,7,10,12,4,5] [] Required := by
  refine splitGap ?_ step349720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167326 : Forces 13 101 12 [1,2,0,11,8,6,0,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step254499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254501⟩, True.intro⟩, True.intro⟩, step254502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167327 : Forces 13 101 12 [1,2,0,0,8,6,11,7,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step254503 : Forces 13 101 13 [1,2,0,0,8,6,0,7,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step254504 : Forces 13 101 13 [1,2,12,0,8,6,0,7,10,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254505 : Forces 13 101 13 [1,2,0,12,8,6,0,7,10,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step254506 : Forces 13 101 13 [1,2,0,0,8,6,12,7,10,11,4,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step167328 : Forces 13 101 12 [1,2,0,0,8,6,0,7,10,11,4,5] [] Required := by
  refine splitGap ?_ step254503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254504⟩, step254505⟩, True.intro⟩, True.intro⟩, step254506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101760 : Forces 13 101 11 [1,2,0,0,8,6,0,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step167324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167325⟩, step167326⟩, True.intro⟩, True.intro⟩, step167327⟩, True.intro⟩, True.intro⟩, step167328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101761 : Forces 13 101 11 [1,2,0,0,8,6,0,7,0,10,4,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step51291 : Forces 13 101 10 [1,2,0,0,8,6,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step101756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101757⟩, step101758⟩, True.intro⟩, True.intro⟩, step101759⟩, True.intro⟩, step101760⟩, step101761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22868 : Forces 13 101 9 [1,2,0,0,8,6,0,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51291
  decide +kernel

theorem step101762 : Forces 13 101 11 [1,2,0,0,0,6,8,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step101763 : Forces 13 101 11 [1,2,10,0,0,6,8,7,0,0,4,5] [] Required := by
  refine priced 2 [(1,p 0x1725291a2108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step167329 : Forces 13 101 12 [1,2,0,10,0,6,8,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167330 : Forces 13 101 12 [1,2,11,10,0,6,8,7,0,0,4,5] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step167331 : Forces 13 101 12 [1,2,0,10,11,6,8,7,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step254507 : Forces 13 101 13 [1,2,0,10,0,6,8,7,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254508 : Forces 13 101 13 [1,2,12,10,0,6,8,7,11,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step254509 : Forces 13 101 13 [1,2,0,10,12,6,8,7,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step254510 : Forces 13 101 13 [1,2,0,10,0,6,8,7,11,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step167332 : Forces 13 101 12 [1,2,0,10,0,6,8,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step254507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254508⟩, True.intro⟩, step254509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167333 : Forces 13 101 12 [1,2,0,10,0,6,8,7,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101764 : Forces 13 101 11 [1,2,0,10,0,6,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step167329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167330⟩, True.intro⟩, step167331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167332⟩, step167333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167334 : Forces 13 101 12 [1,2,0,0,10,6,8,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167335 : Forces 13 101 12 [1,2,11,0,10,6,8,7,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step167336 : Forces 13 101 12 [1,2,0,11,10,6,8,7,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step254511 : Forces 13 101 13 [1,2,0,0,10,6,8,7,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254512 : Forces 13 101 13 [1,2,12,0,10,6,8,7,11,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step254513 : Forces 13 101 13 [1,2,0,12,10,6,8,7,11,0,4,5] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step254514 : Forces 13 101 13 [1,2,0,0,10,6,8,7,11,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step167337 : Forces 13 101 12 [1,2,0,0,10,6,8,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step254511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254512⟩, step254513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167338 : Forces 13 101 12 [1,2,0,0,10,6,8,7,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101765 : Forces 13 101 11 [1,2,0,0,10,6,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step167334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167335⟩, step167336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167337⟩, step167338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167339 : Forces 13 101 12 [1,2,0,0,0,6,8,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step167340 : Forces 13 101 12 [1,2,11,0,0,6,8,7,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step254515 : Forces 13 101 13 [1,2,0,11,0,6,8,7,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254516 : Forces 13 101 13 [1,2,12,11,0,6,8,7,10,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step349723 : Forces 13 101 14 [1,2,0,11,12,6,8,7,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349724 : Forces 13 101 14 [1,2,13,11,12,6,8,7,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step349725 : Forces 13 101 14 [1,2,0,11,12,6,8,7,10,13,4,5] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step254517 : Forces 13 101 13 [1,2,0,11,12,6,8,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step349723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254518 : Forces 13 101 13 [1,2,0,11,0,6,8,7,10,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step167341 : Forces 13 101 12 [1,2,0,11,0,6,8,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step254515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254516⟩, True.intro⟩, step254517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167342 : Forces 13 101 12 [1,2,0,0,11,6,8,7,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step167343 : Forces 13 101 12 [1,2,0,0,0,6,8,7,10,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101766 : Forces 13 101 11 [1,2,0,0,0,6,8,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step167339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167340⟩, step167341⟩, step167342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101767 : Forces 13 101 11 [1,2,0,0,0,6,8,7,0,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step51292 : Forces 13 101 10 [1,2,0,0,0,6,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step101762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101763⟩, step101764⟩, step101765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101766⟩, step101767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22869 : Forces 13 101 9 [1,2,0,0,0,6,8,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51292
  decide +kernel

theorem step101768 : Forces 13 101 11 [1,2,0,0,0,6,0,7,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step101769 : Forces 13 101 11 [1,2,10,0,0,6,0,7,8,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step167344 : Forces 13 101 12 [1,2,0,10,0,6,0,7,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step254519 : Forces 13 101 13 [1,2,11,10,0,6,0,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step254520 : Forces 13 101 13 [1,2,11,10,12,6,0,7,8,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939841ca)] ?_
  decide +kernel

theorem step254521 : Forces 13 101 13 [1,2,11,10,0,6,12,7,8,0,4,5] [] Required := by
  refine priced 4 [(1,p 0x1929491a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step254522 : Forces 13 101 13 [1,2,11,10,0,6,0,7,8,12,4,5] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step167345 : Forces 13 101 12 [1,2,11,10,0,6,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step254519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254520⟩, True.intro⟩, step254521⟩, True.intro⟩, True.intro⟩, step254522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254523 : Forces 13 101 13 [1,2,0,10,11,6,0,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step254524 : Forces 13 101 13 [1,2,12,10,11,6,0,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step254525 : Forces 13 101 13 [1,2,0,10,11,6,12,7,8,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254526 : Forces 13 101 13 [1,2,0,10,11,6,0,7,8,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step167346 : Forces 13 101 12 [1,2,0,10,11,6,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step254523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254525⟩, True.intro⟩, True.intro⟩, step254526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254527 : Forces 13 101 13 [1,2,0,10,0,6,11,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254528 : Forces 13 101 13 [1,2,12,10,0,6,11,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step254529 : Forces 13 101 13 [1,2,0,10,12,6,11,7,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254530 : Forces 13 101 13 [1,2,0,10,0,6,11,7,8,12,4,5] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step167347 : Forces 13 101 12 [1,2,0,10,0,6,11,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step254527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254528⟩, True.intro⟩, step254529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167348 : Forces 13 101 12 [1,2,0,10,0,6,0,7,8,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101770 : Forces 13 101 11 [1,2,0,10,0,6,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step167344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167345⟩, True.intro⟩, step167346⟩, True.intro⟩, step167347⟩, True.intro⟩, True.intro⟩, step167348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167349 : Forces 13 101 12 [1,2,0,0,10,6,0,7,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step167350 : Forces 13 101 12 [1,2,11,0,10,6,0,7,8,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step254531 : Forces 13 101 13 [1,2,0,11,10,6,0,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step254532 : Forces 13 101 13 [1,2,12,11,10,6,0,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step254533 : Forces 13 101 13 [1,2,0,11,10,6,12,7,8,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254534 : Forces 13 101 13 [1,2,0,11,10,6,0,7,8,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step167351 : Forces 13 101 12 [1,2,0,11,10,6,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step254531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254533⟩, True.intro⟩, True.intro⟩, step254534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254535 : Forces 13 101 13 [1,2,0,0,10,6,11,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254536 : Forces 13 101 13 [1,2,12,0,10,6,11,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step254537 : Forces 13 101 13 [1,2,0,12,10,6,11,7,8,0,4,5] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step254538 : Forces 13 101 13 [1,2,0,0,10,6,11,7,8,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step167352 : Forces 13 101 12 [1,2,0,0,10,6,11,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step254535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254536⟩, step254537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167353 : Forces 13 101 12 [1,2,0,0,10,6,0,7,8,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101771 : Forces 13 101 11 [1,2,0,0,10,6,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step167349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167350⟩, step167351⟩, True.intro⟩, True.intro⟩, step167352⟩, True.intro⟩, True.intro⟩, step167353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167354 : Forces 13 101 12 [1,2,0,0,0,6,10,7,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step167355 : Forces 13 101 12 [1,2,11,0,0,6,10,7,8,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step254539 : Forces 13 101 13 [1,2,0,11,0,6,10,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254540 : Forces 13 101 13 [1,2,12,11,0,6,10,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step254541 : Forces 13 101 13 [1,2,0,11,12,6,10,7,8,0,4,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step254542 : Forces 13 101 13 [1,2,0,11,0,6,10,7,8,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167356 : Forces 13 101 12 [1,2,0,11,0,6,10,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step254539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254540⟩, True.intro⟩, step254541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167357 : Forces 13 101 12 [1,2,0,0,11,6,10,7,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step167358 : Forces 13 101 12 [1,2,0,0,0,6,10,7,8,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101772 : Forces 13 101 11 [1,2,0,0,0,6,10,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step167354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167355⟩, step167356⟩, step167357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101773 : Forces 13 101 11 [1,2,0,0,0,6,0,7,8,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step51293 : Forces 13 101 10 [1,2,0,0,0,6,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step101768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101769⟩, step101770⟩, step101771⟩, True.intro⟩, step101772⟩, True.intro⟩, True.intro⟩, step101773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22870 : Forces 13 101 9 [1,2,0,0,0,6,0,7,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51293
  decide +kernel

theorem step101774 : Forces 13 101 11 [1,2,0,0,0,6,0,7,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step101775 : Forces 13 101 11 [1,2,10,0,0,6,0,7,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step167359 : Forces 13 101 12 [1,2,0,10,0,6,0,7,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step167360 : Forces 13 101 12 [1,2,11,10,0,6,0,7,0,8,4,5] [] Required := by
  refine priced 9998 [(1034,p 0xc96941120e61e3148),(345,p 0xa92941120e61a3148),(1724,p 0x4a523c7398314a)] ?_
  decide +kernel

theorem step167361 : Forces 13 101 12 [1,2,0,10,11,6,0,7,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step167362 : Forces 13 101 12 [1,2,0,10,0,6,11,7,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step167363 : Forces 13 101 12 [1,2,0,10,0,6,0,7,11,8,4,5] [] Required := by
  refine priced 10 [(1,p 0x1120e61e314824418820c2),(1,p 0x1120e61e314824318818c2)] ?_
  decide +kernel

theorem step101776 : Forces 13 101 11 [1,2,0,10,0,6,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step167359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167360⟩, True.intro⟩, step167361⟩, True.intro⟩, step167362⟩, True.intro⟩, step167363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167364 : Forces 13 101 12 [1,2,0,0,10,6,0,7,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step167365 : Forces 13 101 12 [1,2,11,0,10,6,0,7,0,8,4,5] [] Required := by
  refine priced 9998 [(1034,p 0x64b4a0890730739468841842082102),(345,p 0x2a4a5044839868841842082102),(1724,p 0x4a523c73982108)] ?_
  decide +kernel

theorem step349726 : Forces 13 101 14 [1,2,0,11,10,6,0,7,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349727 : Forces 13 101 14 [1,2,13,11,10,6,0,7,0,8,4,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step404272 : Forces 13 101 15 [1,2,0,11,10,6,13,7,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404273 : Forces 13 101 15 [1,2,14,11,10,6,13,7,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404274 : Forces 13 101 15 [1,2,0,11,10,6,13,7,14,8,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step349728 : Forces 13 101 14 [1,2,0,11,10,6,13,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step404272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349729 : Forces 13 101 14 [1,2,0,11,10,6,0,7,13,8,4,5] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step254543 : Forces 13 101 13 [1,2,0,11,10,6,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step349726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349728⟩, True.intro⟩, step349729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167366 : Forces 13 101 12 [1,2,0,11,10,6,0,7,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step254543
  decide +kernel

theorem step167367 : Forces 13 101 12 [1,2,0,0,10,6,11,7,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step167368 : Forces 13 101 12 [1,2,0,0,10,6,0,7,11,8,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step101777 : Forces 13 101 11 [1,2,0,0,10,6,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step167364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167365⟩, step167366⟩, True.intro⟩, True.intro⟩, step167367⟩, True.intro⟩, step167368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101778 : Forces 13 101 11 [1,2,0,0,0,6,10,7,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step101779 : Forces 13 101 11 [1,2,0,0,0,6,0,7,10,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step51294 : Forces 13 101 10 [1,2,0,0,0,6,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step101774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101775⟩, step101776⟩, step101777⟩, True.intro⟩, step101778⟩, True.intro⟩, step101779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22871 : Forces 13 101 9 [1,2,0,0,0,6,0,7,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51294
  decide +kernel

theorem step10642 : Forces 13 101 8 [1,2,0,0,0,6,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step22865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22866⟩, step22867⟩, step22868⟩, True.intro⟩, step22869⟩, True.intro⟩, step22870⟩, step22871⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
