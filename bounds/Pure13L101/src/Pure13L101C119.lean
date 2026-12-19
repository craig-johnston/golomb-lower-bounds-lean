import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23621 : Forces 13 101 9 [1,2,0,0,7,5,0,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step23622 : Forces 13 101 9 [1,2,8,0,7,5,0,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step52770 : Forces 13 101 10 [1,2,0,8,7,5,0,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step52771 : Forces 13 101 10 [1,2,9,8,7,5,0,0,0,0,6,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52772 : Forces 13 101 10 [1,2,0,8,7,5,9,0,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step52773 : Forces 13 101 10 [1,2,0,8,7,5,0,9,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step169398 : Forces 13 101 12 [1,2,0,8,7,5,0,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step169399 : Forces 13 101 12 [1,2,11,8,7,5,0,0,9,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step169400 : Forces 13 101 12 [1,2,0,8,7,5,11,0,9,0,6,4] [] Required := by
  refine priced 9998 [(625,p 0xc98a4992907128309414420834618830c2),(208,p 0x64c524b928389418420a34618830c2),(2084,p 0x5294)] ?_
  decide +kernel

theorem step169401 : Forces 13 101 12 [1,2,0,8,7,5,0,11,9,0,6,4] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step169402 : Forces 13 101 12 [1,2,0,8,7,5,0,0,9,11,6,4] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step103773 : Forces 13 101 11 [1,2,0,8,7,5,0,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step169398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169400⟩, step169401⟩, True.intro⟩, step169402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52774 : Forces 13 101 10 [1,2,0,8,7,5,0,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103773
  decide +kernel

theorem step52775 : Forces 13 101 10 [1,2,0,8,7,5,0,0,0,9,6,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step23623 : Forces 13 101 9 [1,2,0,8,7,5,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step52770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52772⟩, step52773⟩, step52774⟩, step52775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52776 : Forces 13 101 10 [1,2,0,0,7,5,8,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step52777 : Forces 13 101 10 [1,2,9,0,7,5,8,0,0,0,6,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52778 : Forces 13 101 10 [1,2,0,9,7,5,8,0,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step52779 : Forces 13 101 10 [1,2,0,0,7,5,8,9,0,0,6,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step169403 : Forces 13 101 12 [1,2,0,0,7,5,8,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169404 : Forces 13 101 12 [1,2,11,0,7,5,8,0,9,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step404606 : Forces 13 101 15 [1,2,0,11,7,5,8,0,9,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step404607 : Forces 13 101 15 [1,2,14,11,7,5,8,0,9,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step404608 : Forces 13 101 15 [1,2,0,11,7,5,8,14,9,0,6,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step404609 : Forces 13 101 15 [1,2,0,11,7,5,8,0,9,14,6,4] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step350472 : Forces 13 101 14 [1,2,0,11,7,5,8,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step404606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404608⟩, True.intro⟩, step404609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257018 : Forces 13 101 13 [1,2,0,11,7,5,8,0,9,0,6,4] [] Required := by
  refine advance 5 7 ?_ step350472
  decide +kernel

theorem step169405 : Forces 13 101 12 [1,2,0,11,7,5,8,0,9,0,6,4] [] Required := by
  refine advance 4 6 ?_ step257018
  decide +kernel

theorem step169406 : Forces 13 101 12 [1,2,0,0,7,5,8,11,9,0,6,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step169407 : Forces 13 101 12 [1,2,0,0,7,5,8,0,9,11,6,4] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step103774 : Forces 13 101 11 [1,2,0,0,7,5,8,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step169403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169404⟩, step169405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169406⟩, True.intro⟩, step169407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52780 : Forces 13 101 10 [1,2,0,0,7,5,8,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103774
  decide +kernel

theorem step52781 : Forces 13 101 10 [1,2,0,0,7,5,8,0,0,9,6,4] [] Required := by
  refine priced 9 [(1,p 0x5d3210710830d1c318818c2),(1,p 0x2a990838d1c318818c2),(1,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step23624 : Forces 13 101 9 [1,2,0,0,7,5,8,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step52776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52777⟩, step52778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52779⟩, step52780⟩, step52781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52782 : Forces 13 101 10 [1,2,0,0,7,5,0,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step52783 : Forces 13 101 10 [1,2,9,0,7,5,0,8,0,0,6,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step52784 : Forces 13 101 10 [1,2,0,9,7,5,0,8,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step52785 : Forces 13 101 10 [1,2,0,0,7,5,9,8,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step169408 : Forces 13 101 12 [1,2,0,0,7,5,0,8,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step169409 : Forces 13 101 12 [1,2,11,0,7,5,0,8,9,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step169410 : Forces 13 101 12 [1,2,0,11,7,5,0,8,9,0,6,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step350473 : Forces 13 101 14 [1,2,0,0,7,5,11,8,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step350474 : Forces 13 101 14 [1,2,13,0,7,5,11,8,9,0,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step350475 : Forces 13 101 14 [1,2,0,13,7,5,11,8,9,0,6,4] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c528c34618830c2),(416,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step350476 : Forces 13 101 14 [1,2,0,0,7,5,11,8,9,13,6,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step257019 : Forces 13 101 13 [1,2,0,0,7,5,11,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step350473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350474⟩, step350475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169411 : Forces 13 101 12 [1,2,0,0,7,5,11,8,9,0,6,4] [] Required := by
  refine advance 4 6 ?_ step257019
  decide +kernel

theorem step169412 : Forces 13 101 12 [1,2,0,0,7,5,0,8,9,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step103775 : Forces 13 101 11 [1,2,0,0,7,5,0,8,9,0,6,4] [] Required := by
  refine splitGap ?_ step169408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169409⟩, step169410⟩, True.intro⟩, True.intro⟩, step169411⟩, True.intro⟩, True.intro⟩, step169412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52786 : Forces 13 101 10 [1,2,0,0,7,5,0,8,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103775
  decide +kernel

theorem step169413 : Forces 13 101 12 [1,2,0,0,7,5,0,8,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step169414 : Forces 13 101 12 [1,2,11,0,7,5,0,8,0,9,6,4] [] Required := by
  refine priced 9998 [(588,p 0x64c4a0992730839478c41862083102),(1765,p 0x264a503c73982108),(588,p 0x4a523c73982108)] ?_
  decide +kernel

theorem step350477 : Forces 13 101 14 [1,2,0,11,7,5,0,8,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350478 : Forces 13 101 14 [1,2,13,11,7,5,0,8,0,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350479 : Forces 13 101 14 [1,2,0,11,7,5,13,8,0,9,6,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step404610 : Forces 13 101 15 [1,2,0,11,7,5,0,8,13,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step404611 : Forces 13 101 15 [1,2,14,11,7,5,0,8,13,9,6,4] [] Required := by
  refine collision 2 5 8 12 32 ?_
  decide +kernel

theorem step404612 : Forces 13 101 15 [1,2,0,11,7,5,14,8,13,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step350480 : Forces 13 101 14 [1,2,0,11,7,5,0,8,13,9,6,4] [] Required := by
  refine splitGap ?_ step404610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257020 : Forces 13 101 13 [1,2,0,11,7,5,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step350477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350479⟩, True.intro⟩, step350480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169415 : Forces 13 101 12 [1,2,0,11,7,5,0,8,0,9,6,4] [] Required := by
  refine advance 4 6 ?_ step257020
  decide +kernel

theorem step169416 : Forces 13 101 12 [1,2,0,0,7,5,11,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step169417 : Forces 13 101 12 [1,2,0,0,7,5,0,8,11,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step103776 : Forces 13 101 11 [1,2,0,0,7,5,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step169413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169414⟩, step169415⟩, True.intro⟩, True.intro⟩, step169416⟩, True.intro⟩, step169417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52787 : Forces 13 101 10 [1,2,0,0,7,5,0,8,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103776
  decide +kernel

theorem step23625 : Forces 13 101 9 [1,2,0,0,7,5,0,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step52782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52783⟩, step52784⟩, True.intro⟩, True.intro⟩, step52785⟩, True.intro⟩, step52786⟩, step52787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52788 : Forces 13 101 10 [1,2,0,0,7,5,0,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step52789 : Forces 13 101 10 [1,2,9,0,7,5,0,0,8,0,6,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step169418 : Forces 13 101 12 [1,2,0,9,7,5,0,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step169419 : Forces 13 101 12 [1,2,11,9,7,5,0,0,8,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step169420 : Forces 13 101 12 [1,2,0,9,7,5,11,0,8,0,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step169421 : Forces 13 101 12 [1,2,0,9,7,5,0,11,8,0,6,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step169422 : Forces 13 101 12 [1,2,0,9,7,5,0,0,8,11,6,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step103777 : Forces 13 101 11 [1,2,0,9,7,5,0,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169420⟩, step169421⟩, True.intro⟩, step169422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52790 : Forces 13 101 10 [1,2,0,9,7,5,0,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103777
  decide +kernel

theorem step169423 : Forces 13 101 12 [1,2,0,0,7,5,9,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169424 : Forces 13 101 12 [1,2,11,0,7,5,9,0,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step350481 : Forces 13 101 14 [1,2,0,11,7,5,9,0,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step350482 : Forces 13 101 14 [1,2,13,11,7,5,9,0,8,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step350483 : Forces 13 101 14 [1,2,0,11,7,5,9,13,8,0,6,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step350484 : Forces 13 101 14 [1,2,0,11,7,5,9,0,8,13,6,4] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step257021 : Forces 13 101 13 [1,2,0,11,7,5,9,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step350481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350483⟩, True.intro⟩, step350484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169425 : Forces 13 101 12 [1,2,0,11,7,5,9,0,8,0,6,4] [] Required := by
  refine advance 4 6 ?_ step257021
  decide +kernel

theorem step350485 : Forces 13 101 14 [1,2,0,0,7,5,9,11,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step350486 : Forces 13 101 14 [1,2,13,0,7,5,9,11,8,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step350487 : Forces 13 101 14 [1,2,0,13,7,5,9,11,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step350488 : Forces 13 101 14 [1,2,0,0,7,5,9,11,8,13,6,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step257022 : Forces 13 101 13 [1,2,0,0,7,5,9,11,8,0,6,4] [] Required := by
  refine splitGap ?_ step350485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350486⟩, step350487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169426 : Forces 13 101 12 [1,2,0,0,7,5,9,11,8,0,6,4] [] Required := by
  refine advance 4 6 ?_ step257022
  decide +kernel

theorem step169427 : Forces 13 101 12 [1,2,0,0,7,5,9,0,8,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103778 : Forces 13 101 11 [1,2,0,0,7,5,9,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step169423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169424⟩, step169425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169426⟩, True.intro⟩, step169427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52791 : Forces 13 101 10 [1,2,0,0,7,5,9,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103778
  decide +kernel

theorem step169428 : Forces 13 101 12 [1,2,0,0,7,5,0,9,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step169429 : Forces 13 101 12 [1,2,11,0,7,5,0,9,8,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step169430 : Forces 13 101 12 [1,2,0,11,7,5,0,9,8,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step350489 : Forces 13 101 14 [1,2,0,0,7,5,11,9,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step350490 : Forces 13 101 14 [1,2,13,0,7,5,11,9,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step350491 : Forces 13 101 14 [1,2,0,13,7,5,11,9,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step350492 : Forces 13 101 14 [1,2,0,0,7,5,11,9,8,13,6,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step257023 : Forces 13 101 13 [1,2,0,0,7,5,11,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step350489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350490⟩, step350491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169431 : Forces 13 101 12 [1,2,0,0,7,5,11,9,8,0,6,4] [] Required := by
  refine advance 4 6 ?_ step257023
  decide +kernel

theorem step169432 : Forces 13 101 12 [1,2,0,0,7,5,0,9,8,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step103779 : Forces 13 101 11 [1,2,0,0,7,5,0,9,8,0,6,4] [] Required := by
  refine splitGap ?_ step169428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169429⟩, step169430⟩, True.intro⟩, True.intro⟩, step169431⟩, True.intro⟩, True.intro⟩, step169432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52792 : Forces 13 101 10 [1,2,0,0,7,5,0,9,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103779
  decide +kernel

theorem step169433 : Forces 13 101 12 [1,2,0,0,7,5,0,0,8,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step169434 : Forces 13 101 12 [1,2,11,0,7,5,0,0,8,9,6,4] [] Required := by
  refine priced 10000 [(625,p 0x32992730939478c41862083102),(1250,p 0x133c73982108),(625,p 0x113c73982108)] ?_
  decide +kernel

theorem step169435 : Forces 13 101 12 [1,2,0,11,7,5,0,0,8,9,6,4] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step169436 : Forces 13 101 12 [1,2,0,0,7,5,11,0,8,9,6,4] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step169437 : Forces 13 101 12 [1,2,0,0,7,5,0,11,8,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step103780 : Forces 13 101 11 [1,2,0,0,7,5,0,0,8,9,6,4] [] Required := by
  refine splitGap ?_ step169433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169434⟩, step169435⟩, True.intro⟩, True.intro⟩, step169436⟩, step169437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52793 : Forces 13 101 10 [1,2,0,0,7,5,0,0,8,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103780
  decide +kernel

theorem step23626 : Forces 13 101 9 [1,2,0,0,7,5,0,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step52788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52789⟩, step52790⟩, True.intro⟩, True.intro⟩, step52791⟩, step52792⟩, True.intro⟩, step52793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52794 : Forces 13 101 10 [1,2,0,0,7,5,0,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step52795 : Forces 13 101 10 [1,2,9,0,7,5,0,0,0,8,6,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step169438 : Forces 13 101 12 [1,2,0,9,7,5,0,0,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step169439 : Forces 13 101 12 [1,2,11,9,7,5,0,0,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step169440 : Forces 13 101 12 [1,2,0,9,7,5,11,0,0,8,6,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step350493 : Forces 13 101 14 [1,2,0,9,7,5,0,11,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step350494 : Forces 13 101 14 [1,2,13,9,7,5,0,11,0,8,6,4] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step350495 : Forces 13 101 14 [1,2,0,9,7,5,13,11,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step350496 : Forces 13 101 14 [1,2,0,9,7,5,0,11,13,8,6,4] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step257024 : Forces 13 101 13 [1,2,0,9,7,5,0,11,0,8,6,4] [] Required := by
  refine splitGap ?_ step350493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350495⟩, True.intro⟩, step350496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169441 : Forces 13 101 12 [1,2,0,9,7,5,0,11,0,8,6,4] [] Required := by
  refine advance 4 6 ?_ step257024
  decide +kernel

theorem step350497 : Forces 13 101 14 [1,2,0,9,7,5,0,0,11,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step350498 : Forces 13 101 14 [1,2,13,9,7,5,0,0,11,8,6,4] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step350499 : Forces 13 101 14 [1,2,0,9,7,5,13,0,11,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step432504 : Forces 13 101 16 [1,2,0,9,7,5,0,13,11,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step432505 : Forces 13 101 16 [1,2,15,9,7,5,0,13,11,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step449291 : Forces 13 101 18 [1,2,0,9,7,5,15,13,11,8,6,4] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449292 : Forces 13 101 18 [1,2,17,9,7,5,15,13,11,8,6,4] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step444602 : Forces 13 101 17 [1,2,0,9,7,5,15,13,11,8,6,4] [] Required := by
  refine splitGap ?_ step449291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432506 : Forces 13 101 16 [1,2,0,9,7,5,15,13,11,8,6,4] [] Required := by
  refine advance 3 5 ?_ step444602
  decide +kernel

theorem step404613 : Forces 13 101 15 [1,2,0,9,7,5,0,13,11,8,6,4] [] Required := by
  refine splitGap ?_ step432504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350500 : Forces 13 101 14 [1,2,0,9,7,5,0,13,11,8,6,4] [] Required := by
  refine advance 9 11 ?_ step404613
  decide +kernel

theorem step257025 : Forces 13 101 13 [1,2,0,9,7,5,0,0,11,8,6,4] [] Required := by
  refine splitGap ?_ step350497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350499⟩, step350500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169442 : Forces 13 101 12 [1,2,0,9,7,5,0,0,11,8,6,4] [] Required := by
  refine advance 4 6 ?_ step257025
  decide +kernel

theorem step103781 : Forces 13 101 11 [1,2,0,9,7,5,0,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step169438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169440⟩, step169441⟩, step169442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52796 : Forces 13 101 10 [1,2,0,9,7,5,0,0,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step103781
  decide +kernel

theorem step52797 : Forces 13 101 10 [1,2,0,0,7,5,9,0,0,8,6,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step169443 : Forces 13 101 12 [1,2,0,0,7,5,0,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step169444 : Forces 13 101 12 [1,2,11,0,7,5,0,9,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step169445 : Forces 13 101 12 [1,2,0,11,7,5,0,9,0,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step169446 : Forces 13 101 12 [1,2,0,0,7,5,11,9,0,8,6,4] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step350501 : Forces 13 101 14 [1,2,0,0,7,5,0,9,11,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step350502 : Forces 13 101 14 [1,2,13,0,7,5,0,9,11,8,6,4] [] Required := by
  refine priced 9998 [(714,p 0x992730839468c41862082902),(2143,p 0x3c73982108)] ?_
  decide +kernel

theorem step350503 : Forces 13 101 14 [1,2,0,13,7,5,0,9,11,8,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step350504 : Forces 13 101 14 [1,2,0,0,7,5,13,9,11,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step257026 : Forces 13 101 13 [1,2,0,0,7,5,0,9,11,8,6,4] [] Required := by
  refine splitGap ?_ step350501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350502⟩, step350503⟩, True.intro⟩, True.intro⟩, step350504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169447 : Forces 13 101 12 [1,2,0,0,7,5,0,9,11,8,6,4] [] Required := by
  refine advance 4 6 ?_ step257026
  decide +kernel

theorem step103782 : Forces 13 101 11 [1,2,0,0,7,5,0,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step169443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169444⟩, step169445⟩, True.intro⟩, True.intro⟩, step169446⟩, True.intro⟩, step169447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52798 : Forces 13 101 10 [1,2,0,0,7,5,0,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step103782
  decide +kernel

theorem step52799 : Forces 13 101 10 [1,2,0,0,7,5,0,0,9,8,6,4] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step23627 : Forces 13 101 9 [1,2,0,0,7,5,0,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step52794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52795⟩, step52796⟩, True.intro⟩, True.intro⟩, step52797⟩, step52798⟩, step52799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10824 : Forces 13 101 8 [1,2,0,0,7,5,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step23621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23622⟩, step23623⟩, True.intro⟩, True.intro⟩, step23624⟩, step23625⟩, step23626⟩, step23627⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
