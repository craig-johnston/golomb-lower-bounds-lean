import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30567 : Forces 14 118 11 [1,3,0,0,7,9,0,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step56556 : Forces 14 118 12 [1,3,10,0,7,9,0,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step56557 : Forces 14 118 12 [1,3,10,11,7,9,0,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step97080 : Forces 14 118 13 [1,3,10,0,7,9,11,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step97081 : Forces 14 118 13 [1,3,10,12,7,9,11,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step175110 : Forces 14 118 16 [1,3,10,0,7,9,11,12,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175111 : Forces 14 118 16 [1,3,10,15,7,9,11,12,0,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step175112 : Forces 14 118 16 [1,3,10,0,7,9,11,12,15,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step175113 : Forces 14 118 16 [1,3,10,0,7,9,11,12,0,5,15,6,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step164400 : Forces 14 118 15 [1,3,10,0,7,9,11,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175112⟩, True.intro⟩, step175113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138489 : Forces 14 118 14 [1,3,10,0,7,9,11,12,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164400
  decide +kernel

theorem step97082 : Forces 14 118 13 [1,3,10,0,7,9,11,12,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138489
  decide +kernel

theorem step97083 : Forces 14 118 13 [1,3,10,0,7,9,11,0,12,5,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab495290712830841478c41862083102),(3077,p 0xb5ac4210)] ?_
  decide +kernel

theorem step97084 : Forces 14 118 13 [1,3,10,0,7,9,11,0,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step56558 : Forces 14 118 12 [1,3,10,0,7,9,11,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97082⟩, step97083⟩, True.intro⟩, step97084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97085 : Forces 14 118 13 [1,3,10,0,7,9,0,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step97086 : Forces 14 118 13 [1,3,10,12,7,9,0,11,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step175114 : Forces 14 118 16 [1,3,10,0,7,9,12,11,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175115 : Forces 14 118 16 [1,3,10,15,7,9,12,11,0,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step185270 : Forces 14 118 18 [1,3,10,0,7,9,12,11,15,5,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185271 : Forces 14 118 18 [1,3,10,17,7,9,12,11,15,5,0,6,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step185272 : Forces 14 118 18 [1,3,10,0,7,9,12,11,15,5,17,6,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step181685 : Forces 14 118 17 [1,3,10,0,7,9,12,11,15,5,0,6,2] [] Required := by
  refine splitGap ?_ step185270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175116 : Forces 14 118 16 [1,3,10,0,7,9,12,11,15,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step181685
  decide +kernel

theorem step175117 : Forces 14 118 16 [1,3,10,0,7,9,12,11,0,5,15,6,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step164401 : Forces 14 118 15 [1,3,10,0,7,9,12,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175116⟩, True.intro⟩, step175117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138490 : Forces 14 118 14 [1,3,10,0,7,9,12,11,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164401
  decide +kernel

theorem step97087 : Forces 14 118 13 [1,3,10,0,7,9,12,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138490
  decide +kernel

theorem step97088 : Forces 14 118 13 [1,3,10,0,7,9,0,11,12,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step97089 : Forces 14 118 13 [1,3,10,0,7,9,0,11,0,5,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x5ca4a0890730739468841842082102),(1,p 0xa94941120e6162106)] ?_
  decide +kernel

theorem step56559 : Forces 14 118 12 [1,3,10,0,7,9,0,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97086⟩, True.intro⟩, True.intro⟩, step97087⟩, True.intro⟩, step97088⟩, True.intro⟩, step97089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56560 : Forces 14 118 12 [1,3,10,0,7,9,0,0,11,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56561 : Forces 14 118 12 [1,3,10,0,7,9,0,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30568 : Forces 14 118 11 [1,3,10,0,7,9,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56557⟩, True.intro⟩, True.intro⟩, step56558⟩, step56559⟩, step56560⟩, True.intro⟩, step56561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30569 : Forces 14 118 11 [1,3,0,10,7,9,0,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(351,p 0x6cd5a8daea92730839441c834618830c2),(526,p 0x6cd5a8daea90730839439c82c518828c2),(176,p 0x366ad45d544839839ca24418820c2),(526,p 0x2239ce)] ?_
  decide +kernel

theorem step56562 : Forces 14 118 12 [1,3,0,0,7,9,10,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step97090 : Forces 14 118 13 [1,3,11,0,7,9,10,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step97091 : Forces 14 118 13 [1,3,11,12,7,9,10,0,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step138491 : Forces 14 118 14 [1,3,11,0,7,9,10,12,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138492 : Forces 14 118 14 [1,3,11,13,7,9,10,12,0,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step185273 : Forces 14 118 18 [1,3,11,0,7,9,10,12,13,5,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185274 : Forces 14 118 18 [1,3,11,17,7,9,10,12,13,5,0,6,2] [] Required := by
  refine collision 2 5 6 9 35 ?_
  decide +kernel

theorem step185275 : Forces 14 118 18 [1,3,11,0,7,9,10,12,13,5,17,6,2] [] Required := by
  refine collision 7 9 10 13 25 ?_
  decide +kernel

theorem step181686 : Forces 14 118 17 [1,3,11,0,7,9,10,12,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step185273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175118 : Forces 14 118 16 [1,3,11,0,7,9,10,12,13,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step181686
  decide +kernel

theorem step164402 : Forces 14 118 15 [1,3,11,0,7,9,10,12,13,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step175118
  decide +kernel

theorem step138493 : Forces 14 118 14 [1,3,11,0,7,9,10,12,13,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step164402
  decide +kernel

theorem step138494 : Forces 14 118 14 [1,3,11,0,7,9,10,12,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step97092 : Forces 14 118 13 [1,3,11,0,7,9,10,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138493⟩, True.intro⟩, step138494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138495 : Forces 14 118 14 [1,3,11,0,7,9,10,0,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step138496 : Forces 14 118 14 [1,3,11,13,7,9,10,0,12,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step186506 : Forces 14 118 19 [1,3,11,0,7,9,10,13,12,5,0,6,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186507 : Forces 14 118 19 [1,3,11,18,7,9,10,13,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step186508 : Forces 14 118 19 [1,3,11,0,7,9,10,13,12,5,18,6,2] [] Required := by
  refine collision 4 7 10 13 26 ?_
  decide +kernel

theorem step185276 : Forces 14 118 18 [1,3,11,0,7,9,10,13,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step186506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181687 : Forces 14 118 17 [1,3,11,0,7,9,10,13,12,5,0,6,2] [] Required := by
  refine advance 8 10 ?_ step185276
  decide +kernel

theorem step175119 : Forces 14 118 16 [1,3,11,0,7,9,10,13,12,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step181687
  decide +kernel

theorem step164403 : Forces 14 118 15 [1,3,11,0,7,9,10,13,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step175119
  decide +kernel

theorem step138497 : Forces 14 118 14 [1,3,11,0,7,9,10,13,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step164403
  decide +kernel

theorem step138498 : Forces 14 118 14 [1,3,11,0,7,9,10,0,12,5,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step97093 : Forces 14 118 13 [1,3,11,0,7,9,10,0,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138497⟩, True.intro⟩, True.intro⟩, step138498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97094 : Forces 14 118 13 [1,3,11,0,7,9,10,0,0,5,12,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x5532107162106),(1428,p 0x5512107162106),(1429,p 0x1344841c2108)] ?_
  decide +kernel

theorem step56563 : Forces 14 118 12 [1,3,11,0,7,9,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97092⟩, step97093⟩, True.intro⟩, step97094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56564 : Forces 14 118 12 [1,3,0,11,7,9,10,0,0,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a36a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step97095 : Forces 14 118 13 [1,3,0,0,7,9,10,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step97096 : Forces 14 118 13 [1,3,12,0,7,9,10,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step97097 : Forces 14 118 13 [1,3,0,12,7,9,10,11,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step138499 : Forces 14 118 14 [1,3,0,0,7,9,10,11,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step138500 : Forces 14 118 14 [1,3,13,0,7,9,10,11,12,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step138501 : Forces 14 118 14 [1,3,0,13,7,9,10,11,12,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step138502 : Forces 14 118 14 [1,3,0,0,7,9,10,11,12,5,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step97098 : Forces 14 118 13 [1,3,0,0,7,9,10,11,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138500⟩, step138501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97099 : Forces 14 118 13 [1,3,0,0,7,9,10,11,0,5,12,6,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step56565 : Forces 14 118 12 [1,3,0,0,7,9,10,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97096⟩, step97097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97098⟩, True.intro⟩, step97099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56566 : Forces 14 118 12 [1,3,0,0,7,9,10,0,11,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56567 : Forces 14 118 12 [1,3,0,0,7,9,10,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step30570 : Forces 14 118 11 [1,3,0,0,7,9,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56563⟩, step56564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56565⟩, step56566⟩, True.intro⟩, step56567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56568 : Forces 14 118 12 [1,3,0,0,7,9,0,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step97100 : Forces 14 118 13 [1,3,11,0,7,9,0,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step97101 : Forces 14 118 13 [1,3,11,12,7,9,0,10,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step138503 : Forces 14 118 14 [1,3,11,0,7,9,12,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138504 : Forces 14 118 14 [1,3,11,13,7,9,12,10,0,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step138505 : Forces 14 118 14 [1,3,11,0,7,9,12,10,13,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step138506 : Forces 14 118 14 [1,3,11,0,7,9,12,10,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step97102 : Forces 14 118 13 [1,3,11,0,7,9,12,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138505⟩, True.intro⟩, step138506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138507 : Forces 14 118 14 [1,3,11,0,7,9,0,10,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step138508 : Forces 14 118 14 [1,3,11,13,7,9,0,10,12,5,0,6,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step138509 : Forces 14 118 14 [1,3,11,0,7,9,13,10,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step138510 : Forces 14 118 14 [1,3,11,0,7,9,0,10,12,5,13,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step97103 : Forces 14 118 13 [1,3,11,0,7,9,0,10,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138508⟩, True.intro⟩, True.intro⟩, step138509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97104 : Forces 14 118 13 [1,3,11,0,7,9,0,10,0,5,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x5ca4a0890730739468841842082102),(1,p 0xa94941120e6162106)] ?_
  decide +kernel

theorem step56569 : Forces 14 118 12 [1,3,11,0,7,9,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97101⟩, True.intro⟩, True.intro⟩, step97102⟩, True.intro⟩, step97103⟩, True.intro⟩, step97104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97105 : Forces 14 118 13 [1,3,0,11,7,9,0,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97106 : Forces 14 118 13 [1,3,12,11,7,9,0,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step138511 : Forces 14 118 14 [1,3,0,11,7,9,12,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138512 : Forces 14 118 14 [1,3,13,11,7,9,12,10,0,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step138513 : Forces 14 118 14 [1,3,0,11,7,9,12,10,13,5,0,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step138514 : Forces 14 118 14 [1,3,0,11,7,9,12,10,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step97107 : Forces 14 118 13 [1,3,0,11,7,9,12,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138513⟩, True.intro⟩, step138514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97108 : Forces 14 118 13 [1,3,0,11,7,9,0,10,12,5,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step97109 : Forces 14 118 13 [1,3,0,11,7,9,0,10,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step56570 : Forces 14 118 12 [1,3,0,11,7,9,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97107⟩, True.intro⟩, step97108⟩, True.intro⟩, step97109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97110 : Forces 14 118 13 [1,3,0,0,7,9,11,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step97111 : Forces 14 118 13 [1,3,12,0,7,9,11,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step138515 : Forces 14 118 14 [1,3,0,12,7,9,11,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138516 : Forces 14 118 14 [1,3,13,12,7,9,11,10,0,5,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step138517 : Forces 14 118 14 [1,3,0,12,7,9,11,10,13,5,0,6,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step138518 : Forces 14 118 14 [1,3,0,12,7,9,11,10,0,5,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step97112 : Forces 14 118 13 [1,3,0,12,7,9,11,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138517⟩, True.intro⟩, step138518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97113 : Forces 14 118 13 [1,3,0,0,7,9,11,10,12,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step97114 : Forces 14 118 13 [1,3,0,0,7,9,11,10,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step56571 : Forces 14 118 12 [1,3,0,0,7,9,11,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97111⟩, step97112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97113⟩, True.intro⟩, step97114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56572 : Forces 14 118 12 [1,3,0,0,7,9,0,10,11,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56573 : Forces 14 118 12 [1,3,0,0,7,9,0,10,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30571 : Forces 14 118 11 [1,3,0,0,7,9,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56569⟩, step56570⟩, True.intro⟩, True.intro⟩, step56571⟩, True.intro⟩, step56572⟩, True.intro⟩, step56573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56574 : Forces 14 118 12 [1,3,0,0,7,9,0,0,10,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step56575 : Forces 14 118 12 [1,3,11,0,7,9,0,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step56576 : Forces 14 118 12 [1,3,0,11,7,9,0,0,10,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step97115 : Forces 14 118 13 [1,3,0,0,7,9,11,0,10,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step97116 : Forces 14 118 13 [1,3,12,0,7,9,11,0,10,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step97117 : Forces 14 118 13 [1,3,0,12,7,9,11,0,10,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97118 : Forces 14 118 13 [1,3,0,0,7,9,11,12,10,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step97119 : Forces 14 118 13 [1,3,0,0,7,9,11,0,10,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step56577 : Forces 14 118 12 [1,3,0,0,7,9,11,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step97115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97116⟩, step97117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97118⟩, True.intro⟩, True.intro⟩, step97119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56578 : Forces 14 118 12 [1,3,0,0,7,9,0,11,10,5,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0x366ad435691ab41728e614728f34618830c2),(417,p 0x366ad435691ab41528e612728f34618830c2),(208,p 0x366ad4356916b41524e610728d2c518828c2),(209,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step56579 : Forces 14 118 12 [1,3,0,0,7,9,0,0,10,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30572 : Forces 14 118 11 [1,3,0,0,7,9,0,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step56574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56575⟩, step56576⟩, True.intro⟩, True.intro⟩, step56577⟩, step56578⟩, True.intro⟩, True.intro⟩, step56579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30573 : Forces 14 118 11 [1,3,0,0,7,9,0,0,0,5,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step16580 : Forces 14 118 10 [1,3,0,0,7,9,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30568⟩, step30569⟩, True.intro⟩, True.intro⟩, step30570⟩, step30571⟩, step30572⟩, True.intro⟩, step30573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30574 : Forces 14 118 11 [1,3,0,0,7,0,9,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step56580 : Forces 14 118 12 [1,3,10,0,7,0,9,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step56581 : Forces 14 118 12 [1,3,10,11,7,0,9,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step97120 : Forces 14 118 13 [1,3,10,0,7,11,9,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step97121 : Forces 14 118 13 [1,3,10,12,7,11,9,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step175120 : Forces 14 118 16 [1,3,10,0,7,11,9,12,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175121 : Forces 14 118 16 [1,3,10,15,7,11,9,12,0,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step175122 : Forces 14 118 16 [1,3,10,0,7,11,9,12,15,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step175123 : Forces 14 118 16 [1,3,10,0,7,11,9,12,0,5,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step164404 : Forces 14 118 15 [1,3,10,0,7,11,9,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175122⟩, True.intro⟩, step175123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138519 : Forces 14 118 14 [1,3,10,0,7,11,9,12,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164404
  decide +kernel

theorem step97122 : Forces 14 118 13 [1,3,10,0,7,11,9,12,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138519
  decide +kernel

theorem step175124 : Forces 14 118 16 [1,3,10,0,7,11,9,0,12,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step175125 : Forces 14 118 16 [1,3,10,15,7,11,9,0,12,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c)] ?_
  decide +kernel

theorem step175126 : Forces 14 118 16 [1,3,10,0,7,11,9,15,12,5,0,6,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step175127 : Forces 14 118 16 [1,3,10,0,7,11,9,0,12,5,15,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step164405 : Forces 14 118 15 [1,3,10,0,7,11,9,0,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step175124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175126⟩, True.intro⟩, True.intro⟩, step175127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138520 : Forces 14 118 14 [1,3,10,0,7,11,9,0,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164405
  decide +kernel

theorem step97123 : Forces 14 118 13 [1,3,10,0,7,11,9,0,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138520
  decide +kernel

theorem step97124 : Forces 14 118 13 [1,3,10,0,7,11,9,0,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step56582 : Forces 14 118 12 [1,3,10,0,7,11,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97122⟩, step97123⟩, True.intro⟩, step97124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97125 : Forces 14 118 13 [1,3,10,0,7,0,9,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step97126 : Forces 14 118 13 [1,3,10,12,7,0,9,11,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x1b356a366a502d272a518a1cc40c61863083182),(32,p 0x1b356a3662502d272a518a1cc40c61863083182),(21,p 0xd9ab51b312816939528c50e620630c3184),(9,p 0xd9ab51b312814939520c50e620630c3184),(22,p 0xd9ab51b2d2814939520c50e620630c3184),(9,p 0xd9ab51b2d2814939320c50e620630c3184),(459,p 0x6cd5a8d96940a49c99062873103186),(22,p 0x6cd5a8d94940a49c99062873103186),(9,p 0x6cd5a8d94940a49c99062863103186),(70,p 0x366ad45ca4a0524e4483143188),(168,p 0x366ad454a4a04a4e4473143188),(69,p 0x1b356a2a5250252722398a),(343,p 0xd9ab515292822398a),(57,p 0x29291e318a)] ?_
  decide +kernel

theorem step175128 : Forces 14 118 16 [1,3,10,0,7,12,9,11,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175129 : Forces 14 118 16 [1,3,10,15,7,12,9,11,0,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step175130 : Forces 14 118 16 [1,3,10,0,7,12,9,11,15,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step175131 : Forces 14 118 16 [1,3,10,0,7,12,9,11,0,5,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step164406 : Forces 14 118 15 [1,3,10,0,7,12,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175130⟩, True.intro⟩, step175131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138521 : Forces 14 118 14 [1,3,10,0,7,12,9,11,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164406
  decide +kernel

theorem step97127 : Forces 14 118 13 [1,3,10,0,7,12,9,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138521
  decide +kernel

theorem step97128 : Forces 14 118 13 [1,3,10,0,7,0,9,11,12,5,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831468a41852082902),(555,p 0x6cd5a862d244831468a41852082902),(1667,p 0x318c)] ?_
  decide +kernel

theorem step97129 : Forces 14 118 13 [1,3,10,0,7,0,9,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step56583 : Forces 14 118 12 [1,3,10,0,7,0,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97126⟩, True.intro⟩, step97127⟩, True.intro⟩, True.intro⟩, step97128⟩, True.intro⟩, step97129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56584 : Forces 14 118 12 [1,3,10,0,7,0,9,0,11,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e44831468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step56585 : Forces 14 118 12 [1,3,10,0,7,0,9,0,0,5,11,6,2] [] Required := by
  refine priced 10000 [(714,p 0xdae520e44831458a41852082902),(1429,p 0x2a890838f1cc5162106)] ?_
  decide +kernel

theorem step30575 : Forces 14 118 11 [1,3,10,0,7,0,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56581⟩, True.intro⟩, step56582⟩, True.intro⟩, step56583⟩, step56584⟩, True.intro⟩, step56585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30576 : Forces 14 118 11 [1,3,0,10,7,0,9,0,0,5,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a8daa520e4c831441882c518828c2),(371,p 0x6cd5a8daa520e44831439882c518828c2),(370,p 0x6cd5a8caa520e44831439882c518828c2),(370,p 0x16b588420318c)] ?_
  decide +kernel

theorem step56586 : Forces 14 118 12 [1,3,0,0,7,10,9,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step97130 : Forces 14 118 13 [1,3,11,0,7,10,9,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step97131 : Forces 14 118 13 [1,3,11,12,7,10,9,0,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step138522 : Forces 14 118 14 [1,3,11,0,7,10,9,12,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138523 : Forces 14 118 14 [1,3,11,13,7,10,9,12,0,5,0,6,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step181688 : Forces 14 118 17 [1,3,11,0,7,10,9,12,13,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181689 : Forces 14 118 17 [1,3,11,16,7,10,9,12,13,5,0,6,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step181690 : Forces 14 118 17 [1,3,11,0,7,10,9,12,13,5,16,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step175132 : Forces 14 118 16 [1,3,11,0,7,10,9,12,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step181688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164407 : Forces 14 118 15 [1,3,11,0,7,10,9,12,13,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step175132
  decide +kernel

theorem step138524 : Forces 14 118 14 [1,3,11,0,7,10,9,12,13,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step164407
  decide +kernel

theorem step138525 : Forces 14 118 14 [1,3,11,0,7,10,9,12,0,5,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step97132 : Forces 14 118 13 [1,3,11,0,7,10,9,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138524⟩, True.intro⟩, step138525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97133 : Forces 14 118 13 [1,3,11,0,7,10,9,0,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step97134 : Forces 14 118 13 [1,3,11,0,7,10,9,0,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step56587 : Forces 14 118 12 [1,3,11,0,7,10,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97132⟩, step97133⟩, True.intro⟩, step97134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56588 : Forces 14 118 12 [1,3,0,11,7,10,9,0,0,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a36a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step97135 : Forces 14 118 13 [1,3,0,0,7,10,9,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138526 : Forces 14 118 14 [1,3,12,0,7,10,9,11,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138527 : Forces 14 118 14 [1,3,12,13,7,10,9,11,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step164408 : Forces 14 118 15 [1,3,12,0,7,10,9,11,13,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step164409 : Forces 14 118 15 [1,3,12,14,7,10,9,11,13,5,0,6,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step164410 : Forces 14 118 15 [1,3,12,0,7,10,9,11,13,5,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step138528 : Forces 14 118 14 [1,3,12,0,7,10,9,11,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step164408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138529 : Forces 14 118 14 [1,3,12,0,7,10,9,11,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step97136 : Forces 14 118 13 [1,3,12,0,7,10,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138528⟩, True.intro⟩, step138529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97137 : Forces 14 118 13 [1,3,0,12,7,10,9,11,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step97138 : Forces 14 118 13 [1,3,0,0,7,10,9,11,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step97139 : Forces 14 118 13 [1,3,0,0,7,10,9,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step56589 : Forces 14 118 12 [1,3,0,0,7,10,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97136⟩, step97137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97138⟩, True.intro⟩, step97139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97140 : Forces 14 118 13 [1,3,0,0,7,10,9,0,11,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step97141 : Forces 14 118 13 [1,3,12,0,7,10,9,0,11,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step97142 : Forces 14 118 13 [1,3,0,12,7,10,9,0,11,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step138530 : Forces 14 118 14 [1,3,0,0,7,10,9,12,11,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step138531 : Forces 14 118 14 [1,3,13,0,7,10,9,12,11,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step138532 : Forces 14 118 14 [1,3,0,13,7,10,9,12,11,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step138533 : Forces 14 118 14 [1,3,0,0,7,10,9,12,11,5,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step97143 : Forces 14 118 13 [1,3,0,0,7,10,9,12,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step138530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138531⟩, step138532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97144 : Forces 14 118 13 [1,3,0,0,7,10,9,0,11,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step56590 : Forces 14 118 12 [1,3,0,0,7,10,9,0,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step97140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97141⟩, step97142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97143⟩, True.intro⟩, True.intro⟩, step97144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56591 : Forces 14 118 12 [1,3,0,0,7,10,9,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step30577 : Forces 14 118 11 [1,3,0,0,7,10,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56587⟩, step56588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56589⟩, step56590⟩, True.intro⟩, step56591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56592 : Forces 14 118 12 [1,3,0,0,7,0,9,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step97145 : Forces 14 118 13 [1,3,11,0,7,0,9,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step97146 : Forces 14 118 13 [1,3,11,12,7,0,9,10,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step97147 : Forces 14 118 13 [1,3,11,0,7,12,9,10,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step138534 : Forces 14 118 14 [1,3,11,0,7,0,9,10,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step138535 : Forces 14 118 14 [1,3,11,13,7,0,9,10,12,5,0,6,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step138536 : Forces 14 118 14 [1,3,11,0,7,13,9,10,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step138537 : Forces 14 118 14 [1,3,11,0,7,0,9,10,12,5,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step97148 : Forces 14 118 13 [1,3,11,0,7,0,9,10,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138535⟩, True.intro⟩, step138536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97149 : Forces 14 118 13 [1,3,11,0,7,0,9,10,0,5,12,6,2] [] Required := by
  refine priced 10000 [(192,p 0x6cb4a0524e44831468a41852082902),(577,p 0x5ca4a04a4e44831468a41852082902),(1539,p 0x2a4a503c63142908)] ?_
  decide +kernel

theorem step56593 : Forces 14 118 12 [1,3,11,0,7,0,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97146⟩, True.intro⟩, step97147⟩, True.intro⟩, True.intro⟩, step97148⟩, True.intro⟩, step97149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56594 : Forces 14 118 12 [1,3,0,11,7,0,9,10,0,5,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad46cb4a0524e44831439882c518828c2),(555,p 0x366ad464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step97150 : Forces 14 118 13 [1,3,0,0,7,11,9,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138538 : Forces 14 118 14 [1,3,12,0,7,11,9,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138539 : Forces 14 118 14 [1,3,12,13,7,11,9,10,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step138540 : Forces 14 118 14 [1,3,12,0,7,11,9,10,13,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step138541 : Forces 14 118 14 [1,3,12,0,7,11,9,10,0,5,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step97151 : Forces 14 118 13 [1,3,12,0,7,11,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138540⟩, True.intro⟩, step138541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97152 : Forces 14 118 13 [1,3,0,12,7,11,9,10,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step97153 : Forces 14 118 13 [1,3,0,0,7,11,9,10,12,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step97154 : Forces 14 118 13 [1,3,0,0,7,11,9,10,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step56595 : Forces 14 118 12 [1,3,0,0,7,11,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97151⟩, step97152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97153⟩, True.intro⟩, step97154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97155 : Forces 14 118 13 [1,3,0,0,7,0,9,10,11,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step97156 : Forces 14 118 13 [1,3,12,0,7,0,9,10,11,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step97157 : Forces 14 118 13 [1,3,0,12,7,0,9,10,11,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step97158 : Forces 14 118 13 [1,3,0,0,7,12,9,10,11,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step97159 : Forces 14 118 13 [1,3,0,0,7,0,9,10,11,5,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step56596 : Forces 14 118 12 [1,3,0,0,7,0,9,10,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step97155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97156⟩, step97157⟩, True.intro⟩, step97158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56597 : Forces 14 118 12 [1,3,0,0,7,0,9,10,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step30578 : Forces 14 118 11 [1,3,0,0,7,0,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56593⟩, step56594⟩, True.intro⟩, step56595⟩, True.intro⟩, True.intro⟩, step56596⟩, True.intro⟩, step56597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56598 : Forces 14 118 12 [1,3,0,0,7,0,9,0,10,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step56599 : Forces 14 118 12 [1,3,11,0,7,0,9,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step56600 : Forces 14 118 12 [1,3,0,11,7,0,9,0,10,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step97160 : Forces 14 118 13 [1,3,0,0,7,11,9,0,10,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step97161 : Forces 14 118 13 [1,3,12,0,7,11,9,0,10,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step97162 : Forces 14 118 13 [1,3,0,12,7,11,9,0,10,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97163 : Forces 14 118 13 [1,3,0,0,7,11,9,12,10,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step97164 : Forces 14 118 13 [1,3,0,0,7,11,9,0,10,5,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step56601 : Forces 14 118 12 [1,3,0,0,7,11,9,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step97160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97161⟩, step97162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97163⟩, True.intro⟩, True.intro⟩, step97164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56602 : Forces 14 118 12 [1,3,0,0,7,0,9,11,10,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a90628f2c518828c2)] ?_
  decide +kernel

theorem step56603 : Forces 14 118 12 [1,3,0,0,7,0,9,0,10,5,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30579 : Forces 14 118 11 [1,3,0,0,7,0,9,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step56598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56599⟩, step56600⟩, True.intro⟩, step56601⟩, True.intro⟩, step56602⟩, True.intro⟩, True.intro⟩, step56603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30580 : Forces 14 118 11 [1,3,0,0,7,0,9,0,0,5,10,6,2] [] Required := by
  refine priced 9999 [(526,p 0x1b5ca41c990628f2c518828c2),(351,p 0x1754941c890628d2c518828c2),(702,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step16581 : Forces 14 118 10 [1,3,0,0,7,0,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30575⟩, step30576⟩, True.intro⟩, step30577⟩, True.intro⟩, step30578⟩, step30579⟩, True.intro⟩, step30580⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
