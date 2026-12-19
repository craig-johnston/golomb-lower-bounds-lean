import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44185 : Forces 13 101 9 [2,1,0,0,0,7,0,6,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44186 : Forces 13 101 9 [2,1,8,0,0,7,0,6,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step154662 : Forces 13 101 11 [2,1,0,8,0,7,0,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154663 : Forces 13 101 11 [2,1,10,8,0,7,0,6,0,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step236441 : Forces 13 101 12 [2,1,0,8,10,7,0,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step236442 : Forces 13 101 12 [2,1,11,8,10,7,0,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step236443 : Forces 13 101 12 [2,1,0,8,10,7,11,6,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step236444 : Forces 13 101 12 [2,1,0,8,10,7,0,6,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step332044 : Forces 13 101 13 [2,1,0,8,10,7,0,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332045 : Forces 13 101 13 [2,1,12,8,10,7,0,6,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step332046 : Forces 13 101 13 [2,1,0,8,10,7,12,6,0,11,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step332047 : Forces 13 101 13 [2,1,0,8,10,7,0,6,12,11,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step236445 : Forces 13 101 12 [2,1,0,8,10,7,0,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step332044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332046⟩, True.intro⟩, step332047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154664 : Forces 13 101 11 [2,1,0,8,10,7,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236443⟩, True.intro⟩, step236444⟩, step236445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236446 : Forces 13 101 12 [2,1,0,8,0,7,10,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236447 : Forces 13 101 12 [2,1,11,8,0,7,10,6,0,0,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(3334,p 0x94a4294a)] ?_
  decide +kernel

theorem step332048 : Forces 13 101 13 [2,1,0,8,11,7,10,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step332049 : Forces 13 101 13 [2,1,12,8,11,7,10,6,0,0,4,5] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step332050 : Forces 13 101 13 [2,1,0,8,11,7,10,6,12,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step332051 : Forces 13 101 13 [2,1,0,8,11,7,10,6,0,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step236448 : Forces 13 101 12 [2,1,0,8,11,7,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step332048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332050⟩, step332051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236449 : Forces 13 101 12 [2,1,0,8,0,7,10,6,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step332052 : Forces 13 101 13 [2,1,0,8,0,7,10,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332053 : Forces 13 101 13 [2,1,12,8,0,7,10,6,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step332054 : Forces 13 101 13 [2,1,0,8,12,7,10,6,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step332055 : Forces 13 101 13 [2,1,0,8,0,7,10,6,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step236450 : Forces 13 101 12 [2,1,0,8,0,7,10,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step332052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332053⟩, True.intro⟩, step332054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154665 : Forces 13 101 11 [2,1,0,8,0,7,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236447⟩, True.intro⟩, step236448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236449⟩, step236450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236451 : Forces 13 101 12 [2,1,0,8,0,7,0,6,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236452 : Forces 13 101 12 [2,1,11,8,0,7,0,6,10,0,4,5] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step236453 : Forces 13 101 12 [2,1,0,8,11,7,0,6,10,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step332056 : Forces 13 101 13 [2,1,0,8,0,7,11,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332057 : Forces 13 101 13 [2,1,12,8,0,7,11,6,10,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step332058 : Forces 13 101 13 [2,1,0,8,12,7,11,6,10,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step332059 : Forces 13 101 13 [2,1,0,8,0,7,11,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step236454 : Forces 13 101 12 [2,1,0,8,0,7,11,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step332056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332057⟩, True.intro⟩, step332058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236455 : Forces 13 101 12 [2,1,0,8,0,7,0,6,10,11,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154666 : Forces 13 101 11 [2,1,0,8,0,7,0,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step236451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236452⟩, True.intro⟩, step236453⟩, True.intro⟩, step236454⟩, True.intro⟩, True.intro⟩, step236455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236456 : Forces 13 101 12 [2,1,0,8,0,7,0,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236457 : Forces 13 101 12 [2,1,11,8,0,7,0,6,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step236458 : Forces 13 101 12 [2,1,0,8,11,7,0,6,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step332060 : Forces 13 101 13 [2,1,0,8,0,7,11,6,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332061 : Forces 13 101 13 [2,1,12,8,0,7,11,6,0,10,4,5] [] Required := by
  refine priced 16 [(1,p 0x3262503462902946),(4,p 0x4c94a0314a),(3,p 0x294a)] ?_
  decide +kernel

theorem step332062 : Forces 13 101 13 [2,1,0,8,12,7,11,6,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step332063 : Forces 13 101 13 [2,1,0,8,0,7,11,6,12,10,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step236459 : Forces 13 101 12 [2,1,0,8,0,7,11,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step332060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332061⟩, True.intro⟩, step332062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236460 : Forces 13 101 12 [2,1,0,8,0,7,0,6,11,10,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154667 : Forces 13 101 11 [2,1,0,8,0,7,0,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step236456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236457⟩, True.intro⟩, step236458⟩, True.intro⟩, step236459⟩, True.intro⟩, step236460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91229 : Forces 13 101 10 [2,1,0,8,0,7,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step154662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154663⟩, True.intro⟩, step154664⟩, True.intro⟩, step154665⟩, True.intro⟩, step154666⟩, step154667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44187 : Forces 13 101 9 [2,1,0,8,0,7,0,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91229
  decide +kernel

theorem step154668 : Forces 13 101 11 [2,1,0,0,8,7,0,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step154669 : Forces 13 101 11 [2,1,10,0,8,7,0,6,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step236461 : Forces 13 101 12 [2,1,0,10,8,7,0,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step236462 : Forces 13 101 12 [2,1,11,10,8,7,0,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step236463 : Forces 13 101 12 [2,1,0,10,8,7,11,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step236464 : Forces 13 101 12 [2,1,0,10,8,7,0,6,11,0,4,5] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step236465 : Forces 13 101 12 [2,1,0,10,8,7,0,6,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154670 : Forces 13 101 11 [2,1,0,10,8,7,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236463⟩, True.intro⟩, step236464⟩, step236465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236466 : Forces 13 101 12 [2,1,0,0,8,7,10,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step236467 : Forces 13 101 12 [2,1,11,0,8,7,10,6,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step332064 : Forces 13 101 13 [2,1,0,11,8,7,10,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step332065 : Forces 13 101 13 [2,1,12,11,8,7,10,6,0,0,4,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step332066 : Forces 13 101 13 [2,1,0,11,8,7,10,6,12,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332067 : Forces 13 101 13 [2,1,0,11,8,7,10,6,0,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step236468 : Forces 13 101 12 [2,1,0,11,8,7,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step332064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332066⟩, step332067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236469 : Forces 13 101 12 [2,1,0,0,8,7,10,6,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step236470 : Forces 13 101 12 [2,1,0,0,8,7,10,6,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154671 : Forces 13 101 11 [2,1,0,0,8,7,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236467⟩, step236468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236469⟩, step236470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236471 : Forces 13 101 12 [2,1,0,0,8,7,0,6,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step236472 : Forces 13 101 12 [2,1,11,0,8,7,0,6,10,0,4,5] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520a92730939478c41862083102),(1111,p 0x16a50839c2108),(555,p 0x16a50739c2108),(1111,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step236473 : Forces 13 101 12 [2,1,0,11,8,7,0,6,10,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step332068 : Forces 13 101 13 [2,1,0,0,8,7,11,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332069 : Forces 13 101 13 [2,1,12,0,8,7,11,6,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step332070 : Forces 13 101 13 [2,1,0,12,8,7,11,6,10,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step332071 : Forces 13 101 13 [2,1,0,0,8,7,11,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step236474 : Forces 13 101 12 [2,1,0,0,8,7,11,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step332068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332069⟩, step332070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236475 : Forces 13 101 12 [2,1,0,0,8,7,0,6,10,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154672 : Forces 13 101 11 [2,1,0,0,8,7,0,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step236471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236472⟩, step236473⟩, True.intro⟩, True.intro⟩, step236474⟩, True.intro⟩, True.intro⟩, step236475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236476 : Forces 13 101 12 [2,1,0,0,8,7,0,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step236477 : Forces 13 101 12 [2,1,11,0,8,7,0,6,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step236478 : Forces 13 101 12 [2,1,0,11,8,7,0,6,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step332072 : Forces 13 101 13 [2,1,0,0,8,7,11,6,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step332073 : Forces 13 101 13 [2,1,12,0,8,7,11,6,0,10,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step395607 : Forces 13 101 14 [2,1,0,12,8,7,11,6,0,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395608 : Forces 13 101 14 [2,1,13,12,8,7,11,6,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395609 : Forces 13 101 14 [2,1,0,12,8,7,11,6,13,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step332074 : Forces 13 101 13 [2,1,0,12,8,7,11,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step395607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332075 : Forces 13 101 13 [2,1,0,0,8,7,11,6,12,10,4,5] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step236479 : Forces 13 101 12 [2,1,0,0,8,7,11,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step332072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332073⟩, step332074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332076 : Forces 13 101 13 [2,1,0,0,8,7,0,6,11,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step332077 : Forces 13 101 13 [2,1,12,0,8,7,0,6,11,10,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step332078 : Forces 13 101 13 [2,1,0,12,8,7,0,6,11,10,4,5] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step332079 : Forces 13 101 13 [2,1,0,0,8,7,12,6,11,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step236480 : Forces 13 101 12 [2,1,0,0,8,7,0,6,11,10,4,5] [] Required := by
  refine splitGap ?_ step332076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332077⟩, step332078⟩, True.intro⟩, True.intro⟩, step332079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154673 : Forces 13 101 11 [2,1,0,0,8,7,0,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step236476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236477⟩, step236478⟩, True.intro⟩, True.intro⟩, step236479⟩, True.intro⟩, step236480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91230 : Forces 13 101 10 [2,1,0,0,8,7,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step154668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154669⟩, step154670⟩, True.intro⟩, True.intro⟩, step154671⟩, True.intro⟩, step154672⟩, step154673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44188 : Forces 13 101 9 [2,1,0,0,8,7,0,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91230
  decide +kernel

theorem step154674 : Forces 13 101 11 [2,1,0,0,0,7,8,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step154675 : Forces 13 101 11 [2,1,10,0,0,7,8,6,0,0,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x32992940949c6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step236481 : Forces 13 101 12 [2,1,0,10,0,7,8,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236482 : Forces 13 101 12 [2,1,11,10,0,7,8,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step236483 : Forces 13 101 12 [2,1,0,10,11,7,8,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step332080 : Forces 13 101 13 [2,1,0,10,0,7,8,6,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332081 : Forces 13 101 13 [2,1,12,10,0,7,8,6,11,0,4,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step332082 : Forces 13 101 13 [2,1,0,10,12,7,8,6,11,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332083 : Forces 13 101 13 [2,1,0,10,0,7,8,6,11,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step236484 : Forces 13 101 12 [2,1,0,10,0,7,8,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step332080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332081⟩, True.intro⟩, step332082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236485 : Forces 13 101 12 [2,1,0,10,0,7,8,6,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154676 : Forces 13 101 11 [2,1,0,10,0,7,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236482⟩, True.intro⟩, step236483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236484⟩, step236485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236486 : Forces 13 101 12 [2,1,0,0,10,7,8,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step236487 : Forces 13 101 12 [2,1,11,0,10,7,8,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step236488 : Forces 13 101 12 [2,1,0,11,10,7,8,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step236489 : Forces 13 101 12 [2,1,0,0,10,7,8,6,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step236490 : Forces 13 101 12 [2,1,0,0,10,7,8,6,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154677 : Forces 13 101 11 [2,1,0,0,10,7,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236487⟩, step236488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236489⟩, step236490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154678 : Forces 13 101 11 [2,1,0,0,0,7,8,6,10,0,4,5] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step154679 : Forces 13 101 11 [2,1,0,0,0,7,8,6,0,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step91231 : Forces 13 101 10 [2,1,0,0,0,7,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step154674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154675⟩, step154676⟩, step154677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154678⟩, step154679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44189 : Forces 13 101 9 [2,1,0,0,0,7,8,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91231
  decide +kernel

theorem step154680 : Forces 13 101 11 [2,1,0,0,0,7,0,6,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step154681 : Forces 13 101 11 [2,1,10,0,0,7,0,6,8,0,4,5] [] Required := by
  refine priced 20 [(1,p 0x19314916a41324e61e68a41852082102),(1,p 0x19314916a41324e61e68841842082102),(2,p 0x5a941ce71a2108),(4,p 0x1ce7162108)] ?_
  decide +kernel

theorem step236491 : Forces 13 101 12 [2,1,0,10,0,7,0,6,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236492 : Forces 13 101 12 [2,1,11,10,0,7,0,6,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step236493 : Forces 13 101 12 [2,1,0,10,11,7,0,6,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step332084 : Forces 13 101 13 [2,1,0,10,0,7,11,6,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332085 : Forces 13 101 13 [2,1,12,10,0,7,11,6,8,0,4,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step332086 : Forces 13 101 13 [2,1,0,10,12,7,11,6,8,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332087 : Forces 13 101 13 [2,1,0,10,0,7,11,6,8,12,4,5] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step236494 : Forces 13 101 12 [2,1,0,10,0,7,11,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step332084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332085⟩, True.intro⟩, step332086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236495 : Forces 13 101 12 [2,1,0,10,0,7,0,6,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154682 : Forces 13 101 11 [2,1,0,10,0,7,0,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step236491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236492⟩, True.intro⟩, step236493⟩, True.intro⟩, step236494⟩, True.intro⟩, True.intro⟩, step236495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236496 : Forces 13 101 12 [2,1,0,0,10,7,0,6,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step236497 : Forces 13 101 12 [2,1,11,0,10,7,0,6,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step236498 : Forces 13 101 12 [2,1,0,11,10,7,0,6,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step236499 : Forces 13 101 12 [2,1,0,0,10,7,11,6,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step236500 : Forces 13 101 12 [2,1,0,0,10,7,0,6,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step154683 : Forces 13 101 11 [2,1,0,0,10,7,0,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step236496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236497⟩, step236498⟩, True.intro⟩, True.intro⟩, step236499⟩, True.intro⟩, True.intro⟩, step236500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236501 : Forces 13 101 12 [2,1,0,0,0,7,10,6,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step236502 : Forces 13 101 12 [2,1,11,0,0,7,10,6,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step332088 : Forces 13 101 13 [2,1,0,11,0,7,10,6,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332089 : Forces 13 101 13 [2,1,12,11,0,7,10,6,8,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step332090 : Forces 13 101 13 [2,1,0,11,12,7,10,6,8,0,4,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step332091 : Forces 13 101 13 [2,1,0,11,0,7,10,6,8,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step236503 : Forces 13 101 12 [2,1,0,11,0,7,10,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step332088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332089⟩, True.intro⟩, step332090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236504 : Forces 13 101 12 [2,1,0,0,11,7,10,6,8,0,4,5] [] Required := by
  refine priced 10002 [(556,p 0x64c5246290314714a31134618830c2),(277,p 0x19314916a40d24418820c2),(556,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step236505 : Forces 13 101 12 [2,1,0,0,0,7,10,6,8,11,4,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step154684 : Forces 13 101 11 [2,1,0,0,0,7,10,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step236501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236502⟩, step236503⟩, step236504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154685 : Forces 13 101 11 [2,1,0,0,0,7,0,6,8,10,4,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step91232 : Forces 13 101 10 [2,1,0,0,0,7,0,6,8,0,4,5] [] Required := by
  refine splitGap ?_ step154680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154681⟩, step154682⟩, step154683⟩, True.intro⟩, step154684⟩, True.intro⟩, True.intro⟩, step154685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44190 : Forces 13 101 9 [2,1,0,0,0,7,0,6,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91232
  decide +kernel

theorem step154686 : Forces 13 101 11 [2,1,0,0,0,7,0,6,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step154687 : Forces 13 101 11 [2,1,10,0,0,7,0,6,0,8,4,5] [] Required := by
  refine priced 10000 [(333,p 0xc96941120e61a68841842082102),(334,p 0xc9694111ce61a68841842082102),(333,p 0xc9494111ce61a48841842082102),(3333,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step236506 : Forces 13 101 12 [2,1,0,10,0,7,0,6,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236507 : Forces 13 101 12 [2,1,11,10,0,7,0,6,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step395610 : Forces 13 101 14 [2,1,0,10,11,7,0,6,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step395611 : Forces 13 101 14 [2,1,13,10,11,7,0,6,0,8,4,5] [] Required := by
  refine priced 16 [(1,p 0x192d282241cc),(3,p 0x1525282241cc)] ?_
  decide +kernel

theorem step428924 : Forces 13 101 15 [2,1,0,10,11,7,13,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428925 : Forces 13 101 15 [2,1,14,10,11,7,13,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428926 : Forces 13 101 15 [2,1,0,10,11,7,13,6,14,8,4,5] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step395612 : Forces 13 101 14 [2,1,0,10,11,7,13,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step428924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395613 : Forces 13 101 14 [2,1,0,10,11,7,0,6,13,8,4,5] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step332092 : Forces 13 101 13 [2,1,0,10,11,7,0,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step395610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395612⟩, True.intro⟩, step395613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236508 : Forces 13 101 12 [2,1,0,10,11,7,0,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step332092
  decide +kernel

theorem step236509 : Forces 13 101 12 [2,1,0,10,0,7,11,6,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step236510 : Forces 13 101 12 [2,1,0,10,0,7,0,6,11,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step154688 : Forces 13 101 11 [2,1,0,10,0,7,0,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step236506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236507⟩, True.intro⟩, step236508⟩, True.intro⟩, step236509⟩, True.intro⟩, step236510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154689 : Forces 13 101 11 [2,1,0,0,10,7,0,6,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step154690 : Forces 13 101 11 [2,1,0,0,0,7,10,6,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step154691 : Forces 13 101 11 [2,1,0,0,0,7,0,6,10,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step91233 : Forces 13 101 10 [2,1,0,0,0,7,0,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step154686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154687⟩, step154688⟩, step154689⟩, True.intro⟩, step154690⟩, True.intro⟩, step154691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44191 : Forces 13 101 9 [2,1,0,0,0,7,0,6,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step91233
  decide +kernel

theorem step19684 : Forces 13 101 8 [2,1,0,0,0,7,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step44185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44186⟩, step44187⟩, step44188⟩, True.intro⟩, step44189⟩, True.intro⟩, step44190⟩, step44191⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
