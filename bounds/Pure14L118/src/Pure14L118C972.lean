import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22158 : Forces 14 118 10 [3,1,0,0,0,5,0,0,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22159 : Forces 14 118 10 [3,1,9,0,0,5,0,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step22160 : Forces 14 118 10 [3,1,0,9,0,5,0,0,0,0,7,6,2] [] Required := by
  refine priced 9996 [(333,p 0x6db65524e626414834618830c2),(1000,p 0x6d74d320e61e314824418820c2),(667,p 0x264210)] ?_
  decide +kernel

theorem step22161 : Forces 14 118 10 [3,1,0,0,9,5,0,0,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e9a678e730b1c318818c2),(3334,p 0x55344739c2108)] ?_
  decide +kernel

theorem step22162 : Forces 14 118 10 [3,1,0,0,0,5,9,0,0,0,7,6,2] [] Required := by
  refine priced 9999 [(435,p 0x6db54941c4a0c44f24418820c2),(869,p 0x6d74c941c4a0c3cf24418820c2),(435,p 0x2a9a2420e3491c318818c2),(435,p 0x55321081a48e18c4)] ?_
  decide +kernel

theorem step41435 : Forces 14 118 11 [3,1,0,0,0,5,0,9,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step41436 : Forces 14 118 11 [3,1,10,0,0,5,0,9,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x36a94941320e61e68841842082102),(1,p 0x2e99294111ce61a2108),(1,p 0x55325281a2108)] ?_
  decide +kernel

theorem step79573 : Forces 14 118 12 [3,1,0,10,0,5,0,9,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step79574 : Forces 14 118 12 [3,1,11,10,0,5,0,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step79575 : Forces 14 118 12 [3,1,0,10,11,5,0,9,0,0,7,6,2] [] Required := by
  refine priced 10000 [(446,p 0x1b6cd4a0a92730939441c834618830c2),(179,p 0x1b6cb4a0992730839439c834618830c2),(446,p 0xdaa4a504c839839ca24418818c2),(90,p 0x5d325282241cc1c318818c2)] ?_
  decide +kernel

theorem step79576 : Forces 14 118 12 [3,1,0,10,0,5,11,9,0,0,7,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1b5ca4a04a4e252622394824418820c2),(834,p 0xdaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step127763 : Forces 14 118 13 [3,1,0,10,0,5,0,9,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127764 : Forces 14 118 13 [3,1,12,10,0,5,0,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step127765 : Forces 14 118 13 [3,1,0,10,12,5,0,9,11,0,7,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step127766 : Forces 14 118 13 [3,1,0,10,0,5,12,9,11,0,7,6,2] [] Required := by
  refine priced 10002 [(833,p 0x365a92294822314824418820c2),(834,p 0x1b29491e314824418820c2),(833,p 0x294a)] ?_
  decide +kernel

theorem step127767 : Forces 14 118 13 [3,1,0,10,0,5,0,9,11,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step79577 : Forces 14 118 12 [3,1,0,10,0,5,0,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step127763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127764⟩, True.intro⟩, step127765⟩, True.intro⟩, step127766⟩, True.intro⟩, True.intro⟩, step127767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79578 : Forces 14 118 12 [3,1,0,10,0,5,0,9,0,11,7,6,2] [] Required := by
  refine priced 10003 [(278,p 0xd9a941728e626414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step41437 : Forces 14 118 11 [3,1,0,10,0,5,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step79573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79574⟩, True.intro⟩, step79575⟩, True.intro⟩, step79576⟩, True.intro⟩, step79577⟩, step79578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41438 : Forces 14 118 11 [3,1,0,0,10,5,0,9,0,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step41439 : Forces 14 118 11 [3,1,0,0,0,5,10,9,0,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step79579 : Forces 14 118 12 [3,1,0,0,0,5,0,9,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step79580 : Forces 14 118 12 [3,1,11,0,0,5,0,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step127768 : Forces 14 118 13 [3,1,0,11,0,5,0,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127769 : Forces 14 118 13 [3,1,12,11,0,5,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step127770 : Forces 14 118 13 [3,1,0,11,12,5,0,9,10,0,7,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step127771 : Forces 14 118 13 [3,1,0,11,0,5,12,9,10,0,7,6,2] [] Required := by
  refine priced 8 [(1,p 0x365a92294822314824418820c2),(1,p 0x529418a50e18c4)] ?_
  decide +kernel

theorem step127772 : Forces 14 118 13 [3,1,0,11,0,5,0,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step79581 : Forces 14 118 12 [3,1,0,11,0,5,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step127768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127769⟩, True.intro⟩, step127770⟩, True.intro⟩, step127771⟩, True.intro⟩, True.intro⟩, step127772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127773 : Forces 14 118 13 [3,1,0,0,11,5,0,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step127774 : Forces 14 118 13 [3,1,12,0,11,5,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step127775 : Forces 14 118 13 [3,1,0,12,11,5,0,9,10,0,7,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step127776 : Forces 14 118 13 [3,1,0,0,11,5,12,9,10,0,7,6,2] [] Required := by
  refine priced 2 [(2,p 0x294a1218c6)] ?_
  decide +kernel

theorem step127777 : Forces 14 118 13 [3,1,0,0,11,5,0,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step79582 : Forces 14 118 12 [3,1,0,0,11,5,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step127773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127774⟩, step127775⟩, True.intro⟩, True.intro⟩, step127776⟩, True.intro⟩, True.intro⟩, step127777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79583 : Forces 14 118 12 [3,1,0,0,0,5,11,9,10,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cb524529044d24418820c2),(1,p 0x5a9434b1c318818c2)] ?_
  decide +kernel

theorem step79584 : Forces 14 118 12 [3,1,0,0,0,5,0,9,10,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step41440 : Forces 14 118 11 [3,1,0,0,0,5,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step79579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79580⟩, step79581⟩, step79582⟩, True.intro⟩, step79583⟩, True.intro⟩, True.intro⟩, step79584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41441 : Forces 14 118 11 [3,1,0,0,0,5,0,9,0,10,7,6,2] [] Required := by
  refine priced 10000 [(909,p 0x1729282641cc3cd24418820c2),(455,p 0x1729282641cc3cd24418818c2),(454,p 0x1529282241cc34d24418818c2)] ?_
  decide +kernel

theorem step22163 : Forces 14 118 10 [3,1,0,0,0,5,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step41435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41436⟩, step41437⟩, step41438⟩, True.intro⟩, step41439⟩, True.intro⟩, step41440⟩, step41441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41442 : Forces 14 118 11 [3,1,0,0,0,5,0,0,9,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step41443 : Forces 14 118 11 [3,1,10,0,0,5,0,0,9,0,7,6,2] [] Required := by
  refine priced 9999 [(588,p 0x366a9255324e61e68a41842082102),(1177,p 0xa94a4933c73986962106),(588,p 0xa94a4933c73986922106),(588,p 0x52944cf1ce61a2108),(588,p 0x52944cf1ce6162108)] ?_
  decide +kernel

theorem step79585 : Forces 14 118 12 [3,1,0,10,0,5,0,0,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step79586 : Forces 14 118 12 [3,1,11,10,0,5,0,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step79587 : Forces 14 118 12 [3,1,0,10,11,5,0,0,9,0,7,6,2] [] Required := by
  refine priced 10003 [(323,p 0x1b354932a92730939441c834618830c2),(322,p 0x1b35492e992730839439c834618828c2),(323,p 0x1b35492a992730839439c82c518820c2),(322,p 0x2239ce)] ?_
  decide +kernel

theorem step79588 : Forces 14 118 12 [3,1,0,10,0,5,11,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step127778 : Forces 14 118 13 [3,1,0,10,0,5,0,11,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127779 : Forces 14 118 13 [3,1,12,10,0,5,0,11,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step127780 : Forces 14 118 13 [3,1,0,10,12,5,0,11,9,0,7,6,2] [] Required := by
  refine priced 9999 [(556,p 0xd9aa48d520a92730939441c834618830c2),(277,p 0xd9aa48b520992730839439c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step127781 : Forces 14 118 13 [3,1,0,10,0,5,12,11,9,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step127782 : Forces 14 118 13 [3,1,0,10,0,5,0,11,9,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step79589 : Forces 14 118 12 [3,1,0,10,0,5,0,11,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step127778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127779⟩, True.intro⟩, step127780⟩, True.intro⟩, step127781⟩, True.intro⟩, True.intro⟩, step127782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79590 : Forces 14 118 12 [3,1,0,10,0,5,0,0,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step41444 : Forces 14 118 11 [3,1,0,10,0,5,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step79585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79586⟩, True.intro⟩, step79587⟩, True.intro⟩, step79588⟩, step79589⟩, True.intro⟩, step79590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41445 : Forces 14 118 11 [3,1,0,0,10,5,0,0,9,0,7,6,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step41446 : Forces 14 118 11 [3,1,0,0,0,5,10,0,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step79591 : Forces 14 118 12 [3,1,0,0,0,5,0,10,9,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step79592 : Forces 14 118 12 [3,1,11,0,0,5,0,10,9,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step127783 : Forces 14 118 13 [3,1,0,11,0,5,0,10,9,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step127784 : Forces 14 118 13 [3,1,12,11,0,5,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172391 : Forces 14 118 15 [3,1,0,11,12,5,0,10,9,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172392 : Forces 14 118 15 [3,1,14,11,12,5,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172393 : Forces 14 118 15 [3,1,0,11,12,5,14,10,9,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step172394 : Forces 14 118 15 [3,1,0,11,12,5,0,10,9,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step158197 : Forces 14 118 14 [3,1,0,11,12,5,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step172391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172393⟩, True.intro⟩, True.intro⟩, step172394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127785 : Forces 14 118 13 [3,1,0,11,12,5,0,10,9,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158197
  decide +kernel

theorem step127786 : Forces 14 118 13 [3,1,0,11,0,5,12,10,9,0,7,6,2] [] Required := by
  refine priced 9999 [(1333,p 0x365a9229481e314824418820c2),(667,p 0xa528314a1c318818c2),(2000,p 0x294a)] ?_
  decide +kernel

theorem step127787 : Forces 14 118 13 [3,1,0,11,0,5,0,10,9,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step79593 : Forces 14 118 12 [3,1,0,11,0,5,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step127783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127784⟩, True.intro⟩, step127785⟩, True.intro⟩, step127786⟩, True.intro⟩, True.intro⟩, step127787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79594 : Forces 14 118 12 [3,1,0,0,11,5,0,10,9,0,7,6,2] [] Required := by
  refine priced 10005 [(167,p 0x1b35491aa41728e612729134618830c2),(166,p 0x1b35491aa41524e612729134618830c2),(334,p 0x1b35491aa41524e612728f34618830c2),(1000,p 0x52943c739848e18c4)] ?_
  decide +kernel

theorem step79595 : Forces 14 118 12 [3,1,0,0,0,5,11,10,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cb524529044d24418820c2),(1,p 0x5a9434b1c318818c2)] ?_
  decide +kernel

theorem step79596 : Forces 14 118 12 [3,1,0,0,0,5,0,10,9,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step41447 : Forces 14 118 11 [3,1,0,0,0,5,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step79591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79592⟩, step79593⟩, step79594⟩, True.intro⟩, step79595⟩, True.intro⟩, True.intro⟩, step79596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41448 : Forces 14 118 11 [3,1,0,0,0,5,0,0,9,10,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22164 : Forces 14 118 10 [3,1,0,0,0,5,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step41442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41443⟩, step41444⟩, step41445⟩, True.intro⟩, step41446⟩, step41447⟩, True.intro⟩, step41448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22165 : Forces 14 118 10 [3,1,0,0,0,5,0,0,0,9,7,6,2] [] Required := by
  refine priced 10001 [(476,p 0x36aa241cc3cd24418820c2),(953,p 0x2e9a241cc3cd24318818c2),(476,p 0x2e9a239cc34d24318818c2),(476,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11995 : Forces 14 118 9 [3,1,0,0,0,5,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step22158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22159⟩, step22160⟩, step22161⟩, True.intro⟩, step22162⟩, step22163⟩, step22164⟩, step22165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5118 : Forces 14 118 8 [3,1,0,0,0,5,0,0,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step11995
  decide +kernel

theorem step2164 : Forces 14 118 7 [3,1,0,0,0,0,5,0,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6db6b94839344f34518828c2),(2,p 0xdb6daaa9283913cd24418820c2),(2,p 0xdb6aa6990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2165 : Forces 14 118 7 [3,1,6,0,0,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(323,p 0x6db6db54a41c9a278a41852082902),(322,p 0x6db6d954a41c9a268a41852082902),(323,p 0x6db6d74c941c89e58a41842082102),(322,p 0x6db5d54c941c79e58841842082102),(323,p 0x6d755344841c7962108),(322,p 0x6d755321081e294a),(323,p 0x6d755321081a294a)] ?_
  decide +kernel

theorem step2166 : Forces 14 118 7 [3,1,0,6,0,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(667,p 0x6db6db5ca41c9a239482c518828c2),(666,p 0x6db6554c941c89e314824418820c2)] ?_
  decide +kernel

theorem step2167 : Forces 14 118 7 [3,1,0,0,6,0,5,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(657,p 0x6db6db54a41c990628f2c518828c2),(50,p 0x6db6d754a41c990628f2c518828c2),(202,p 0x6db6d754a41c890628d2c518828c2),(101,p 0x6db5d54c941c88e628b1c318818c2),(202,p 0x6db5d54c841c78e628b1c318818c2),(202,p 0x6db5d34c841c78c628b1c318818c2),(101,p 0x6db5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step5119 : Forces 14 118 8 [3,1,0,0,0,6,5,0,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db5ca41c4a0c44f34518828c2),(2,p 0x6db6d554941c420c3cd24418820c2),(2,p 0x36daa9a6420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step5120 : Forces 14 118 8 [3,1,7,0,0,6,5,0,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step5121 : Forces 14 118 8 [3,1,0,7,0,6,5,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(61,p 0x36db6db66a0e2d062a494844818840c2),(305,p 0x36db6dae520e250622394834518828c2),(366,p 0x36db6baa4a0e21061e394824418820c2),(244,p 0x36db6aaa4a0e21061e314824418820c2),(365,p 0x36db2aa64a0e21061e314824418820c2),(122,p 0x6cb5ac4a52)] ?_
  decide +kernel

theorem step5122 : Forces 14 118 8 [3,1,0,0,7,6,5,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(171,p 0x36db6dae520e29061282913c718838c2),(572,p 0x36db6dae520e250610828f34518828c2),(57,p 0x36db6baa520e250610828d1c318818c2),(57,p 0x1b6db553210710830d1c318818c2),(400,p 0xdb6aa699083891c318818c2),(57,p 0xdb6aa689083891c318818c2),(457,p 0xdae5294)] ?_
  decide +kernel

theorem step5123 : Forces 14 118 8 [3,1,0,0,0,6,5,7,0,0,0,0,2] [] Required := by
  refine priced 9996 [(185,p 0x36db6d9a940d49c624c5d544818840c2),(926,p 0x1b6db54a4a04a4e3cd24418820c2),(370,p 0xdb6aa64a503491c318818c2)] ?_
  decide +kernel

theorem step5124 : Forces 14 118 8 [3,1,0,0,0,6,5,0,7,0,0,0,2] [] Required := by
  refine priced 9999 [(19,p 0x36db66a926cd41c5a0c5513c718838c2),(174,p 0x36db66a925ca41c520c4cf3c718830c2),(252,p 0x36db66a925ca41c4a0c44f34518828c2),(251,p 0x36db65a9254941c4a0c3cd24418820c2),(426,p 0x36db65a924c941c4a0c3cd24418820c2),(232,p 0x1b6d5294926420e3c91c318818c2)] ?_
  decide +kernel

theorem step5125 : Forces 14 118 8 [3,1,0,0,0,6,5,0,0,7,0,0,2] [] Required := by
  refine priced 9999 [(48,p 0x36d9ab51b5ca41c520c4cf3c718830c2),(338,p 0x36d9ab51b5ca41c520c44f34618828c2),(194,p 0x36d9ab51754a41c4a0c44f2c518820c2),(531,p 0x36d9ab51754941c420c3cd24418820c2),(193,p 0x36d96b51544841c420c3c91c318818c2),(97,p 0x1b64b5a8aa2420e3491c318818c2)] ?_
  decide +kernel

theorem step5126 : Forces 14 118 8 [3,1,0,0,0,6,5,0,0,0,7,0,2] [] Required := by
  refine priced 10002 [(127,p 0x366b166db5ca41c4a0c4cf34518828c2),(126,p 0x366b166db5c941c4a0c44f34518828c2),(127,p 0x366b166db54941c4a0c44f2c418820c2),(126,p 0x366b166d94c941c4a0c44f2c418820c2),(760,p 0x366b166d74c941c4a0c3cd24418820c2),(253,p 0x1b358b2e9a6420e3cb1c318818c2),(127,p 0x1b358b2e9a2420e3491c318818c2)] ?_
  decide +kernel

theorem step11996 : Forces 14 118 9 [3,1,0,0,0,6,5,0,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step11997 : Forces 14 118 9 [3,1,8,0,0,6,5,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 11 13 9 ?_
  decide +kernel

theorem step11998 : Forces 14 118 9 [3,1,0,8,0,6,5,0,0,0,0,7,2] [] Required := by
  refine priced 10002 [(417,p 0xdb6dae520e250622394834518828c2),(139,p 0xdb6baa4a0e250622394824418820c2),(277,p 0xdb6aaa4a0e21061e394824418820c2),(278,p 0xdb6aaa4a0e21061e314824418820c2),(278,p 0xdb2aa64a0e21061e314824418820c2),(139,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step11999 : Forces 14 118 9 [3,1,0,0,8,6,5,0,0,0,0,7,2] [] Required := by
  refine priced 9998 [(333,p 0xdb6dae520e29061282913c718838c2),(250,p 0xdb6dae520e250610828f34518828c2),(750,p 0x6d9553210710830b1c318818c2),(84,p 0x36baa89083891c318818c2)] ?_
  decide +kernel

theorem step12000 : Forces 14 118 9 [3,1,0,0,0,6,5,8,0,0,0,7,2] [] Required := by
  refine priced 9998 [(235,p 0xdb6d9a940d49c624c55344818838c2),(824,p 0x6db54a4a04a4e3cd24418820c2),(353,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step12001 : Forces 14 118 9 [3,1,0,0,0,6,5,0,8,0,0,7,2] [] Required := by
  refine priced 10003 [(488,p 0xdb66a9254a41c4a0c44f2c518828c2),(244,p 0xdb66a9254a41c4a0c44f2c518820c2),(244,p 0xdb65a924c941c4a0c3cd24418820c2),(244,p 0xdae52924c941c420c3cb24418820c2),(243,p 0x6d5294926420e3c91c318818c2)] ?_
  decide +kernel

theorem step12002 : Forces 14 118 9 [3,1,0,0,0,6,5,0,0,8,0,7,2] [] Required := by
  refine priced 10003 [(427,p 0xd9ab51b54a41c520c44f34618828c2),(183,p 0xd9ab51754941c4a0c44f24418820c2),(183,p 0xd9ab51754941c4a0c3cd24418820c2),(366,p 0xd9ab51754941c420c3cd24418820c2),(243,p 0xd96b51544841c420c3c91c318818c2),(61,p 0x2d6b2642103491c318818c2)] ?_
  decide +kernel

theorem step12003 : Forces 14 118 9 [3,1,0,0,0,6,5,0,0,0,8,7,2] [] Required := by
  refine priced 9999 [(741,p 0x6d754941c4a0c44f24418820c2),(740,p 0x6d74c941c420c3cd24418820c2),(371,p 0xaa642103491c318818c2),(741,p 0x4a52)] ?_
  decide +kernel

theorem step5127 : Forces 14 118 8 [3,1,0,0,0,6,5,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step11996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11997⟩, step11998⟩, step11999⟩, True.intro⟩, True.intro⟩, step12000⟩, step12001⟩, step12002⟩, step12003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2168 : Forces 14 118 7 [3,1,0,0,0,6,5,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step5119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5120⟩, step5121⟩, step5122⟩, True.intro⟩, True.intro⟩, step5123⟩, step5124⟩, step5125⟩, step5126⟩, step5127⟩, True.intro⟩
  decide +kernel

theorem step2169 : Forces 14 118 7 [3,1,0,0,0,0,5,6,0,0,0,0,2] [] Required := by
  refine priced 99 [(3,p 0x6db6db2d281693934cf2c518828c2),(4,p 0x6db6d7292814939344f2c518828c2),(2,p 0x6db6d529281293913cb24418820c2),(3,p 0x6db6d525281293913cb24418820c2),(2,p 0x6db5d3252812939134b1c318818c2)] ?_
  decide +kernel

theorem step2170 : Forces 14 118 7 [3,1,0,0,0,0,5,0,6,0,0,0,2] [] Required := by
  refine priced 50 [(4,p 0x6db6cd524a94839344f2c518828c2),(1,p 0x6db6cb52499283933cb24418820c2),(1,p 0x6db5ca52499283913cb24418818c2),(1,p 0x1b6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step2171 : Forces 14 118 7 [3,1,0,0,0,0,5,0,0,6,0,0,2] [] Required := by
  refine priced 10002 [(92,p 0x6db356a36b94839344f34518828c2),(642,p 0x6db356a32a94839344f2c518828c2),(46,p 0x6db356a2ea94839344d24418820c2),(46,p 0x6db356a2ea92839144d24418820c2),(367,p 0x6db356a2ea9283913cb24418820c2),(183,p 0x6db2d6a2a890838f3c91c318818c2)] ?_
  decide +kernel

theorem step2172 : Forces 14 118 7 [3,1,0,0,0,0,5,0,0,0,6,0,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd62cdb6b94839344f2c518828c2),(555,p 0x6cd62cdae99283913cd24418820c2),(556,p 0x6cd62caa6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step5128 : Forces 14 118 8 [3,1,0,0,0,0,5,0,0,0,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94839344f34518828c2),(2,p 0x36daaa9283913cd24418820c2),(2,p 0x36aa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step5129 : Forces 14 118 8 [3,1,7,0,0,0,5,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 11 13 8 ?_
  decide +kernel

theorem step5130 : Forces 14 118 8 [3,1,0,7,0,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(667,p 0x1b6db5ca41c9a239482c518828c2),(333,p 0x1b6d54c941c89e314824418820c2),(333,p 0x1b5d54c941c89e314824418820c2)] ?_
  decide +kernel

end Pure14L118
