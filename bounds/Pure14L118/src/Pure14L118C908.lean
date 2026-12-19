import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40123 : Forces 14 118 11 [1,7,0,0,0,6,0,4,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step40124 : Forces 14 118 11 [1,7,10,0,0,6,0,4,0,0,9,3,2] [] Required := by
  refine priced 10001 [(417,p 0x36a94941120e61a68841842082102),(416,p 0x36a92941120e61a68841842082102),(417,p 0x36a92941120e61a58841842082102),(417,p 0x2e992940f1ce61a2108),(1666,p 0x2a992940f1ce61a2108),(417,p 0xaa64a501ce71a2108),(417,p 0xaa64a501ce7162108)] ?_
  decide +kernel

theorem step76837 : Forces 14 118 12 [1,7,0,10,0,6,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step76838 : Forces 14 118 12 [1,7,11,10,0,6,0,4,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x6d529282241cc3462902946),(1428,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step156628 : Forces 14 118 14 [1,7,0,10,11,6,0,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156629 : Forces 14 118 14 [1,7,13,10,11,6,0,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step156630 : Forces 14 118 14 [1,7,0,10,11,6,13,4,0,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step156631 : Forces 14 118 14 [1,7,0,10,11,6,0,4,13,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step156632 : Forces 14 118 14 [1,7,0,10,11,6,0,4,0,13,9,3,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step124752 : Forces 14 118 13 [1,7,0,10,11,6,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step156628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156630⟩, True.intro⟩, step156631⟩, step156632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76839 : Forces 14 118 12 [1,7,0,10,11,6,0,4,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step124752
  decide +kernel

theorem step76840 : Forces 14 118 12 [1,7,0,10,0,6,11,4,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0xdaa525025271e314824418820c2),(714,p 0xaa64a5034529018c6),(714,p 0x2a992940529418c6)] ?_
  decide +kernel

theorem step156633 : Forces 14 118 14 [1,7,0,10,0,6,0,4,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step184374 : Forces 14 118 17 [1,7,13,10,0,6,0,4,11,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step186225 : Forces 14 118 18 [1,7,13,10,16,6,0,4,11,0,9,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step186226 : Forces 14 118 18 [1,7,13,10,16,6,17,4,11,0,9,3,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step186227 : Forces 14 118 18 [1,7,13,10,16,6,0,4,11,17,9,3,2] [] Required := by
  refine collision 0 4 9 13 31 ?_
  decide +kernel

theorem step184375 : Forces 14 118 17 [1,7,13,10,16,6,0,4,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step186225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186226⟩, True.intro⟩, True.intro⟩, step186227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184376 : Forces 14 118 17 [1,7,13,10,0,6,16,4,11,0,9,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step184377 : Forces 14 118 17 [1,7,13,10,0,6,0,4,11,16,9,3,2] [] Required := by
  refine collision 1 4 9 13 30 ?_
  decide +kernel

theorem step179910 : Forces 14 118 16 [1,7,13,10,0,6,0,4,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step184374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184375⟩, True.intro⟩, step184376⟩, True.intro⟩, True.intro⟩, step184377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171795 : Forces 14 118 15 [1,7,13,10,0,6,0,4,11,0,9,3,2] [] Required := by
  refine advance 7 9 ?_ step179910
  decide +kernel

theorem step156634 : Forces 14 118 14 [1,7,13,10,0,6,0,4,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171795
  decide +kernel

theorem step184378 : Forces 14 118 17 [1,7,0,10,13,6,0,4,11,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step184379 : Forces 14 118 17 [1,7,16,10,13,6,0,4,11,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 23 ?_
  decide +kernel

theorem step186228 : Forces 14 118 18 [1,7,0,10,13,6,16,4,11,0,9,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186229 : Forces 14 118 18 [1,7,17,10,13,6,16,4,11,0,9,3,2] [] Required := by
  refine collision 0 4 4 7 35 ?_
  decide +kernel

theorem step186230 : Forces 14 118 18 [1,7,0,10,13,6,16,4,11,17,9,3,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step184380 : Forces 14 118 17 [1,7,0,10,13,6,16,4,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step186228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184381 : Forces 14 118 17 [1,7,0,10,13,6,0,4,11,16,9,3,2] [] Required := by
  refine priced 10 [(1,p 0xa92730839439c834518828c2)] ?_
  decide +kernel

theorem step179911 : Forces 14 118 16 [1,7,0,10,13,6,0,4,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step184378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184380⟩, True.intro⟩, True.intro⟩, step184381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171796 : Forces 14 118 15 [1,7,0,10,13,6,0,4,11,0,9,3,2] [] Required := by
  refine advance 7 9 ?_ step179911
  decide +kernel

theorem step156635 : Forces 14 118 14 [1,7,0,10,13,6,0,4,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171796
  decide +kernel

theorem step156636 : Forces 14 118 14 [1,7,0,10,0,6,13,4,11,0,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x36529229481e314824418820c2),(1428,p 0x14a50629418c6)] ?_
  decide +kernel

theorem step156637 : Forces 14 118 14 [1,7,0,10,0,6,0,4,11,13,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step124753 : Forces 14 118 13 [1,7,0,10,0,6,0,4,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step156633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156634⟩, True.intro⟩, step156635⟩, True.intro⟩, step156636⟩, True.intro⟩, True.intro⟩, step156637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76841 : Forces 14 118 12 [1,7,0,10,0,6,0,4,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step124753
  decide +kernel

theorem step76842 : Forces 14 118 12 [1,7,0,10,0,6,0,4,0,11,9,3,2] [] Required := by
  refine priced 10005 [(455,p 0xd9a941524e622414834518828c2),(454,p 0xa94941320e61e314824418820c2),(455,p 0xa94941120e61a314824418820c2),(454,p 0x739c294a)] ?_
  decide +kernel

theorem step40125 : Forces 14 118 11 [1,7,0,10,0,6,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step76837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76838⟩, True.intro⟩, step76839⟩, True.intro⟩, step76840⟩, True.intro⟩, step76841⟩, step76842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76843 : Forces 14 118 12 [1,7,0,0,10,6,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step76844 : Forces 14 118 12 [1,7,11,0,10,6,0,4,0,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x2e99294111ce6162106),(1,p 0x2e992940739c2108)] ?_
  decide +kernel

theorem step156638 : Forces 14 118 14 [1,7,0,11,10,6,0,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156639 : Forces 14 118 14 [1,7,13,11,10,6,0,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step156640 : Forces 14 118 14 [1,7,0,11,10,6,13,4,0,0,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b54a4a04a4e24418820c2),(1428,p 0x154c94a018c6)] ?_
  decide +kernel

theorem step156641 : Forces 14 118 14 [1,7,0,11,10,6,0,4,13,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step156642 : Forces 14 118 14 [1,7,0,11,10,6,0,4,0,13,9,3,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step124754 : Forces 14 118 13 [1,7,0,11,10,6,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step156638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156640⟩, True.intro⟩, step156641⟩, step156642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76845 : Forces 14 118 12 [1,7,0,11,10,6,0,4,0,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step124754
  decide +kernel

theorem step76846 : Forces 14 118 12 [1,7,0,0,10,6,11,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0x6d5292812938d24418820c2),(1053,p 0x6d5252812938d24318818c2),(526,p 0x2a992940b1c318818c2),(527,p 0x55325281618c6),(526,p 0x55325281218c6)] ?_
  decide +kernel

theorem step76847 : Forces 14 118 12 [1,7,0,0,10,6,0,4,11,0,9,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b35491aa41524e612728f34518828c2),(370,p 0x294a1073891c318818c2),(1111,p 0x1ce71218c6),(371,p 0x1218c6)] ?_
  decide +kernel

theorem step76848 : Forces 14 118 12 [1,7,0,0,10,6,0,4,0,11,9,3,2] [] Required := by
  refine priced 9999 [(294,p 0xd9a941524e610729134618830c2),(294,p 0xd9a941524e610729134518828c2),(1177,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step40126 : Forces 14 118 11 [1,7,0,0,10,6,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step76843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76844⟩, step76845⟩, True.intro⟩, True.intro⟩, step76846⟩, True.intro⟩, step76847⟩, step76848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40127 : Forces 14 118 11 [1,7,0,0,0,6,10,4,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step40128 : Forces 14 118 11 [1,7,0,0,0,6,0,4,10,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step40129 : Forces 14 118 11 [1,7,0,0,0,6,0,4,0,10,9,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc34b24318818c2),(1428,p 0x1525282239cc34b1c318818c2),(1429,p 0x162108)] ?_
  decide +kernel

theorem step21497 : Forces 14 118 10 [1,7,0,0,0,6,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step40123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40124⟩, step40125⟩, step40126⟩, True.intro⟩, step40127⟩, True.intro⟩, step40128⟩, step40129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11504 : Forces 14 118 9 [1,0,7,0,0,6,0,4,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40130 : Forces 14 118 11 [1,8,7,0,0,6,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step40131 : Forces 14 118 11 [1,8,7,10,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b65529282641cc3462902946)] ?_
  decide +kernel

theorem step40132 : Forces 14 118 11 [1,8,7,0,10,6,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step40133 : Forces 14 118 11 [1,8,7,0,0,6,10,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step76849 : Forces 14 118 12 [1,8,7,0,0,6,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step76850 : Forces 14 118 12 [1,8,7,11,0,6,0,4,10,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdb6529229482641cc3462902946),(1,p 0xdae529229482641cc3462902946)] ?_
  decide +kernel

theorem step76851 : Forces 14 118 12 [1,8,7,0,11,6,0,4,10,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a94730939478c41862083102),(666,p 0xd94a5111ce6122106)] ?_
  decide +kernel

theorem step76852 : Forces 14 118 12 [1,8,7,0,0,6,11,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step76853 : Forces 14 118 12 [1,8,7,0,0,6,0,4,10,11,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x366ad435691ab41528e62678c41862083102),(1,p 0xd9ab51320e61a58841842082102),(1,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step76854 : Forces 14 118 12 [1,8,7,0,0,6,0,4,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40134 : Forces 14 118 11 [1,8,7,0,0,6,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76850⟩, step76851⟩, True.intro⟩, step76852⟩, True.intro⟩, True.intro⟩, step76853⟩, step76854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76855 : Forces 14 118 12 [1,8,7,0,0,6,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step76856 : Forces 14 118 12 [1,8,7,11,0,6,0,4,0,10,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x366ad46cd4a0a94731320a40c51862883142),(2,p 0xd9ab51529282641cc3c62902946),(2,p 0xd9ab51529282641cc3462902946),(1,p 0x6cb5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step124755 : Forces 14 118 13 [1,8,7,0,11,6,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124756 : Forces 14 118 13 [1,8,7,12,11,6,0,4,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step124757 : Forces 14 118 13 [1,8,7,0,11,6,12,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step124758 : Forces 14 118 13 [1,8,7,0,11,6,0,4,12,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step124759 : Forces 14 118 13 [1,8,7,0,11,6,0,4,0,10,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step76857 : Forces 14 118 12 [1,8,7,0,11,6,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step124755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124756⟩, True.intro⟩, True.intro⟩, step124757⟩, True.intro⟩, step124758⟩, True.intro⟩, step124759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76858 : Forces 14 118 12 [1,8,7,0,0,6,11,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step76859 : Forces 14 118 12 [1,8,7,0,0,6,0,4,11,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step76860 : Forces 14 118 12 [1,8,7,0,0,6,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40135 : Forces 14 118 11 [1,8,7,0,0,6,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76856⟩, step76857⟩, True.intro⟩, step76858⟩, True.intro⟩, step76859⟩, True.intro⟩, step76860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40136 : Forces 14 118 11 [1,8,7,0,0,6,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21498 : Forces 14 118 10 [1,8,7,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step40130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40131⟩, step40132⟩, True.intro⟩, step40133⟩, True.intro⟩, step40134⟩, step40135⟩, step40136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11505 : Forces 14 118 9 [1,8,7,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21498
  decide +kernel

theorem step11506 : Forces 14 118 9 [1,0,7,8,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(287,p 0xdb6d9a941528e62641481ca31a3082),(230,p 0xdb6a94941320e61e314814a3122082),(460,p 0xdb6a94941320e61a314814a3122082),(230,p 0x6db54a4a0990730d18a4122082),(115,p 0x6d55494a0890730d14a4122082),(230,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step21499 : Forces 14 118 10 [1,0,7,0,8,6,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76861 : Forces 14 118 12 [1,9,7,0,8,6,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step76862 : Forces 14 118 12 [1,9,7,11,8,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step76863 : Forces 14 118 12 [1,9,7,0,8,6,11,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step76864 : Forces 14 118 12 [1,9,7,0,8,6,0,4,11,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a94730939478c41862083102),(666,p 0xd94a5111ce6122106)] ?_
  decide +kernel

theorem step124760 : Forces 14 118 13 [1,9,7,0,8,6,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step124761 : Forces 14 118 13 [1,9,7,12,8,6,0,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step124762 : Forces 14 118 13 [1,9,7,0,8,6,12,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step124763 : Forces 14 118 13 [1,9,7,0,8,6,0,4,12,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124764 : Forces 14 118 13 [1,9,7,0,8,6,0,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76865 : Forces 14 118 12 [1,9,7,0,8,6,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124761⟩, True.intro⟩, True.intro⟩, step124762⟩, True.intro⟩, step124763⟩, True.intro⟩, step124764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76866 : Forces 14 118 12 [1,9,7,0,8,6,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40137 : Forces 14 118 11 [1,9,7,0,8,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76862⟩, True.intro⟩, True.intro⟩, step76863⟩, True.intro⟩, step76864⟩, step76865⟩, step76866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21500 : Forces 14 118 10 [1,9,7,0,8,6,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40137
  decide +kernel

theorem step21501 : Forces 14 118 10 [1,0,7,9,8,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21502 : Forces 14 118 10 [1,0,7,0,8,6,9,4,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step21503 : Forces 14 118 10 [1,0,7,0,8,6,0,4,9,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step21504 : Forces 14 118 10 [1,0,7,0,8,6,0,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21505 : Forces 14 118 10 [1,0,7,0,8,6,0,4,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step11507 : Forces 14 118 9 [1,0,7,0,8,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21500⟩, True.intro⟩, step21501⟩, True.intro⟩, True.intro⟩, step21502⟩, True.intro⟩, step21503⟩, step21504⟩, step21505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11508 : Forces 14 118 9 [1,0,7,0,0,6,8,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1071,p 0xdb6a94940a49c4a4c44d1483122082),(358,p 0x6db54a4a04a4e3cd1083122082),(357,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step11509 : Forces 14 118 9 [1,0,7,0,0,6,0,4,8,0,0,3,2] [] Required := by
  refine priced 9998 [(533,p 0xdb66a9235482a51cc4cf18831a3082),(134,p 0xdb65a9229482649cc34d1483122082),(66,p 0xdae529229482649cc34d1083122082),(534,p 0x6d529492239cc34910830e1882),(266,p 0x1b294a2239cc34910830e1882),(134,p 0x10840a1082)] ?_
  decide +kernel

theorem step21506 : Forces 14 118 10 [1,0,7,0,0,6,0,4,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76867 : Forces 14 118 12 [1,9,7,0,0,6,0,4,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step76868 : Forces 14 118 12 [1,9,7,11,0,6,0,4,0,8,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x366ad46cd4a0a94731320a40c51862883142),(2,p 0xd9ab51529282641cc3c62902946),(2,p 0xd9ab51529282641cc3462902946),(1,p 0x6cb5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step76869 : Forces 14 118 12 [1,9,7,0,11,6,0,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step76870 : Forces 14 118 12 [1,9,7,0,0,6,11,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step76871 : Forces 14 118 12 [1,9,7,0,0,6,0,4,11,8,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x366ad435691ab41528e62678c41862083102),(1,p 0xd9ab51320e61a58841842082102),(1,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step76872 : Forces 14 118 12 [1,9,7,0,0,6,0,4,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40138 : Forces 14 118 11 [1,9,7,0,0,6,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step76867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76868⟩, step76869⟩, True.intro⟩, step76870⟩, True.intro⟩, step76871⟩, True.intro⟩, step76872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21507 : Forces 14 118 10 [1,9,7,0,0,6,0,4,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40138
  decide +kernel

theorem step21508 : Forces 14 118 10 [1,0,7,9,0,6,0,4,0,8,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414818a31a3082),(833,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step21509 : Forces 14 118 10 [1,0,7,0,9,6,0,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(397,p 0x6cd5a8d9a941528e612728f18831a3082),(555,p 0x6cd5a8a94941320e610728d1483122082),(80,p 0x6cd5a8a94941120e60e728b10830e1882),(238,p 0x366ad454a4a0890730b10830e1882)] ?_
  decide +kernel

theorem step21510 : Forces 14 118 10 [1,0,7,0,0,6,9,4,0,8,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step21511 : Forces 14 118 10 [1,0,7,0,0,6,0,4,9,8,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step21512 : Forces 14 118 10 [1,0,7,0,0,6,0,4,0,8,9,3,2] [] Required := by
  refine priced 10001 [(455,p 0x1b2d282a49cc44f1883162882),(272,p 0x1929282641cc3cd1883122082),(91,p 0x1529282641cc3cd1083122082),(273,p 0x1529282241cc3cd1083122082),(636,p 0x4c94a088e730d10840e1882)] ?_
  decide +kernel

theorem step11510 : Forces 14 118 9 [1,0,7,0,0,6,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step21506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21507⟩, True.intro⟩, step21508⟩, step21509⟩, True.intro⟩, step21510⟩, True.intro⟩, step21511⟩, True.intro⟩, step21512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11511 : Forces 14 118 9 [1,0,7,0,0,6,0,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(244,p 0x6db35282649cc44f18831a3082),(122,p 0x6db2d282649cc44d1883122082),(488,p 0x6d929282649cc44d1883122082),(975,p 0x5d325282239cc34910830e1882)] ?_
  decide +kernel

theorem step4858 : Forces 14 118 8 [1,0,7,0,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11505⟩, True.intro⟩, step11506⟩, step11507⟩, True.intro⟩, step11508⟩, True.intro⟩, step11509⟩, step11510⟩, step11511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11512 : Forces 14 118 9 [1,0,0,7,0,6,0,4,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc4472906962882),(2,p 0x1b6d529282641cc3c62904922082),(2,p 0x6d54c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40139 : Forces 14 118 11 [1,8,0,7,0,6,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step40140 : Forces 14 118 11 [1,8,10,7,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b65529282641cc3462902946)] ?_
  decide +kernel

theorem step40141 : Forces 14 118 11 [1,8,0,7,10,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x6db6cd4a0a92730939441c834618830c2),(1,p 0x6db6cd4a0992730839441c834618830c2),(2,p 0x6db54a4a0990730839439c82c418820c2)] ?_
  decide +kernel

theorem step40142 : Forces 14 118 11 [1,8,0,7,0,6,10,4,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step76873 : Forces 14 118 12 [1,8,0,7,0,6,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step76874 : Forces 14 118 12 [1,8,11,7,0,6,0,4,10,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdb6529229482641cc3462902946),(1,p 0xdae529229482641cc3462902946)] ?_
  decide +kernel

theorem step76875 : Forces 14 118 12 [1,8,0,7,11,6,0,4,10,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step76876 : Forces 14 118 12 [1,8,0,7,0,6,11,4,10,0,0,3,2] [] Required := by
  refine priced 10000 [(261,p 0x36d9aa48d520528e29462649483c618830c2),(1043,p 0xdb6529229481e314824418820c2),(87,p 0x1b294a1a314824318818c2)] ?_
  decide +kernel

theorem step76877 : Forces 14 118 12 [1,8,0,7,0,6,0,4,10,11,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step76878 : Forces 14 118 12 [1,8,0,7,0,6,0,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step40143 : Forces 14 118 11 [1,8,0,7,0,6,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76874⟩, True.intro⟩, step76875⟩, True.intro⟩, step76876⟩, True.intro⟩, True.intro⟩, step76877⟩, step76878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40144 : Forces 14 118 11 [1,8,0,7,0,6,0,4,0,10,0,3,2] [] Required := by
  refine priced 9997 [(121,p 0x6cd5a8d9a941528e62641483c618830c2),(24,p 0x6cd5a8d9a941528e622414834618830c2),(217,p 0x6cd5a8d9a941524e622414834618830c2),(24,p 0x6cd5a8d9a941524e62241482c418820c2),(894,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step76879 : Forces 14 118 12 [1,8,0,7,0,6,0,4,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step76880 : Forces 14 118 12 [1,8,11,7,0,6,0,4,0,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6d529282641cc3c62902946),(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step76881 : Forces 14 118 12 [1,8,0,7,11,6,0,4,0,0,10,3,2] [] Required := by
  refine priced 10001 [(226,p 0x1b6cd4a0a94730939441c834618830c2),(451,p 0x1b6cc4a0992730839441c834618830c2),(75,p 0x1b5ca4a0992730839441c82c418820c2),(225,p 0x1b54a4a0990730839439c824418820c2)] ?_
  decide +kernel

theorem step76882 : Forces 14 118 12 [1,8,0,7,0,6,11,4,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step76883 : Forces 14 118 12 [1,8,0,7,0,6,0,4,11,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step76884 : Forces 14 118 12 [1,8,0,7,0,6,0,4,0,11,10,3,2] [] Required := by
  refine priced 10005 [(455,p 0xd9a941524e622414834518828c2),(454,p 0xa94941320e61e314824418820c2),(455,p 0xa94941120e61a314824418820c2),(454,p 0x739c294a)] ?_
  decide +kernel

theorem step40145 : Forces 14 118 11 [1,8,0,7,0,6,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step76879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76880⟩, True.intro⟩, step76881⟩, True.intro⟩, step76882⟩, True.intro⟩, step76883⟩, step76884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21513 : Forces 14 118 10 [1,8,0,7,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step40139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40140⟩, True.intro⟩, step40141⟩, True.intro⟩, step40142⟩, True.intro⟩, step40143⟩, step40144⟩, step40145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11513 : Forces 14 118 9 [1,8,0,7,0,6,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21513
  decide +kernel

theorem step11514 : Forces 14 118 9 [1,0,8,7,0,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(287,p 0xdb6d9a941528e62641481ca31a3082),(230,p 0xdb6a94941320e61e314814a3122082),(460,p 0xdb6a94941320e61a314814a3122082),(230,p 0x6db54a4a0990730d18a4122082),(115,p 0x6d55494a0890730d14a4122082),(230,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step11515 : Forces 14 118 9 [1,0,0,7,8,6,0,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0xdb6d96941524e610728839069a3082),(566,p 0xdb6d96941524e61072873906962882),(188,p 0xdb6c94941324e61072873906962882),(189,p 0xdaa4a5244739838a1082)] ?_
  decide +kernel

theorem step11516 : Forces 14 118 9 [1,0,0,7,0,6,8,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0xdb6d9a940b49c524c4c929079a3082),(242,p 0xdb6a94940949c4a4c4472905922082),(970,p 0x6db54a4a04a4e3c62904922082),(121,p 0xd5ac992940529438a1082)] ?_
  decide +kernel

theorem step11517 : Forces 14 118 9 [1,0,0,7,0,6,0,4,8,0,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0xdb66a9235482a51cc4c829069a3082),(527,p 0xdb2529229482649cc3462904922082),(526,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step11518 : Forces 14 118 9 [1,0,0,7,0,6,0,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0xd9ab51b35282a51cc4c829069a3082),(28,p 0xd9ab51b35282a49cc4482906962882),(14,p 0xd9ab51b35282649cc3c62906922082),(111,p 0xd9ab51529282641cc3c62905922082),(681,p 0xd9ab51529282641cc3c62904922082),(14,p 0xd9ab51529282641cc3462904922082),(111,p 0xd9ab51529282241cc3462904922082)] ?_
  decide +kernel

theorem step21514 : Forces 14 118 10 [1,0,0,7,0,6,0,4,0,0,8,3,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc4472906962882),(2,p 0x6d529282641cc3c62904922082),(2,p 0x154c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step124765 : Forces 14 118 13 [1,9,0,7,0,6,0,4,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step124766 : Forces 14 118 13 [1,9,12,7,0,6,0,4,0,0,8,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6d529282641cc3c62902946),(715,p 0x36a92941120e61a3148),(714,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step124767 : Forces 14 118 13 [1,9,0,7,12,6,0,4,0,0,8,3,2] [] Required := by
  refine priced 10004 [(541,p 0x1b6cd4a0a92730939441c834618830c2),(270,p 0xdaa52504c839841ca2c418820c2),(270,p 0xdaa4a504c839839ca24418820c2)] ?_
  decide +kernel

theorem step124768 : Forces 14 118 13 [1,9,0,7,0,6,12,4,0,0,8,3,2] [] Required := by
  refine priced 9997 [(333,p 0x1b6cd4a0524e252626414834518828c2),(1000,p 0xdaa4a5025271e314824418820c2),(667,p 0x2a992940529418c6)] ?_
  decide +kernel

theorem step171797 : Forces 14 118 15 [1,9,0,7,0,6,0,4,12,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179912 : Forces 14 118 16 [1,9,14,7,0,6,0,4,12,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step179913 : Forces 14 118 16 [1,9,14,7,15,6,0,4,12,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step179914 : Forces 14 118 16 [1,9,14,7,0,6,15,4,12,0,8,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step179915 : Forces 14 118 16 [1,9,14,7,0,6,0,4,12,15,8,3,2] [] Required := by
  refine collision 1 3 9 11 23 ?_
  decide +kernel

theorem step171798 : Forces 14 118 15 [1,9,14,7,0,6,0,4,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step179912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179913⟩, True.intro⟩, step179914⟩, True.intro⟩, True.intro⟩, step179915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171799 : Forces 14 118 15 [1,9,0,7,14,6,0,4,12,0,8,3,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step179916 : Forces 14 118 16 [1,9,0,7,0,6,14,4,12,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179917 : Forces 14 118 16 [1,9,15,7,0,6,14,4,12,0,8,3,2] [] Required := by
  refine collision 1 3 5 8 24 ?_
  decide +kernel

theorem step179918 : Forces 14 118 16 [1,9,0,7,15,6,14,4,12,0,8,3,2] [] Required := by
  refine priced 9998 [(769,p 0xd9aa48d520528e34518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step179919 : Forces 14 118 16 [1,9,0,7,0,6,14,4,12,15,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step171800 : Forces 14 118 15 [1,9,0,7,0,6,14,4,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step179916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179917⟩, True.intro⟩, step179918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171801 : Forces 14 118 15 [1,9,0,7,0,6,0,4,12,14,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step156643 : Forces 14 118 14 [1,9,0,7,0,6,0,4,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step171797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171798⟩, True.intro⟩, step171799⟩, True.intro⟩, step171800⟩, True.intro⟩, True.intro⟩, step171801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124769 : Forces 14 118 13 [1,9,0,7,0,6,0,4,12,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step156643
  decide +kernel

theorem step124770 : Forces 14 118 13 [1,9,0,7,0,6,0,4,0,12,8,3,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step76885 : Forces 14 118 12 [1,9,0,7,0,6,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step124765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124766⟩, True.intro⟩, step124767⟩, True.intro⟩, step124768⟩, True.intro⟩, step124769⟩, step124770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40146 : Forces 14 118 11 [1,9,0,7,0,6,0,4,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step76885
  decide +kernel

theorem step21515 : Forces 14 118 10 [1,9,0,7,0,6,0,4,0,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step40146
  decide +kernel

theorem step21516 : Forces 14 118 10 [1,0,9,7,0,6,0,4,0,0,8,3,2] [] Required := by
  refine priced 40 [(5,p 0x36b94941324e61e314818a3122082),(1,p 0x36a92941120e61a314814a3122082),(1,p 0x4a521ce70a1082),(1,p 0x25290a1082)] ?_
  decide +kernel

theorem step21517 : Forces 14 118 10 [1,0,0,7,9,6,0,4,0,0,8,3,2] [] Required := by
  refine priced 10001 [(213,p 0x36d9a941524e612728939069a3082),(425,p 0x36d96941324e610728839069a3082),(213,p 0x36d96941324e61072883906962882),(213,p 0xaa64a5044839838a1082),(745,p 0xa1082)] ?_
  decide +kernel

theorem step21518 : Forces 14 118 10 [1,0,0,7,0,6,9,4,0,0,8,3,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step21519 : Forces 14 118 10 [1,0,0,7,0,6,0,4,9,0,8,3,2] [] Required := by
  refine collision 7 9 10 13 13 ?_
  decide +kernel

theorem step21520 : Forces 14 118 10 [1,0,0,7,0,6,0,4,0,9,8,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b31282a49cc4482906962882),(416,p 0x1929282649cc3c72905922082),(417,p 0x1525282641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step11519 : Forces 14 118 9 [1,0,0,7,0,6,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step21514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21515⟩, step21516⟩, True.intro⟩, step21517⟩, True.intro⟩, step21518⟩, True.intro⟩, step21519⟩, step21520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4859 : Forces 14 118 8 [1,0,0,7,0,6,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11513⟩, step11514⟩, True.intro⟩, step11515⟩, True.intro⟩, step11516⟩, True.intro⟩, step11517⟩, step11518⟩, step11519⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
