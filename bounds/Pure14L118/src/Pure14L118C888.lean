import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39693 : Forces 14 118 11 [1,6,0,0,8,9,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step39694 : Forces 14 118 11 [1,6,10,0,8,9,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step75933 : Forces 14 118 12 [1,6,0,10,8,9,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step75934 : Forces 14 118 12 [1,6,11,10,8,9,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step75935 : Forces 14 118 12 [1,6,0,10,8,9,11,4,0,0,0,3,2] [] Required := by
  refine priced 9997 [(333,p 0x1b6db35281493894984a4a34618830c2),(111,p 0x1b6db35281493894984a4a34518828c2),(667,p 0x6db54a4a04a4e2c418820c2),(222,p 0x6d54c94a018c6)] ?_
  decide +kernel

theorem step75936 : Forces 14 118 12 [1,6,0,10,8,9,0,4,11,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step123717 : Forces 14 118 13 [1,6,0,10,8,9,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123718 : Forces 14 118 13 [1,6,12,10,8,9,0,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step123719 : Forces 14 118 13 [1,6,0,10,8,9,12,4,0,11,0,3,2] [] Required := by
  refine priced 9997 [(444,p 0xd9ab51b352814938a4984a4a34618830c2),(667,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step123720 : Forces 14 118 13 [1,6,0,10,8,9,0,4,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step123721 : Forces 14 118 13 [1,6,0,10,8,9,0,4,0,11,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step75937 : Forces 14 118 12 [1,6,0,10,8,9,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123719⟩, True.intro⟩, step123720⟩, True.intro⟩, step123721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123722 : Forces 14 118 13 [1,6,0,10,8,9,0,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123723 : Forces 14 118 13 [1,6,12,10,8,9,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step123724 : Forces 14 118 13 [1,6,0,10,8,9,12,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123725 : Forces 14 118 13 [1,6,0,10,8,9,0,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step156091 : Forces 14 118 14 [1,6,0,10,8,9,0,4,0,12,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156092 : Forces 14 118 14 [1,6,13,10,8,9,0,4,0,12,11,3,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step156093 : Forces 14 118 14 [1,6,0,10,8,9,13,4,0,12,11,3,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step156094 : Forces 14 118 14 [1,6,0,10,8,9,0,4,13,12,11,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step123726 : Forces 14 118 13 [1,6,0,10,8,9,0,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step156091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156093⟩, True.intro⟩, step156094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75938 : Forces 14 118 12 [1,6,0,10,8,9,0,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step123722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123724⟩, True.intro⟩, step123725⟩, step123726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39695 : Forces 14 118 11 [1,6,0,10,8,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75935⟩, True.intro⟩, step75936⟩, step75937⟩, step75938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75939 : Forces 14 118 12 [1,6,0,0,8,9,10,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step75940 : Forces 14 118 12 [1,6,11,0,8,9,10,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step75941 : Forces 14 118 12 [1,6,0,11,8,9,10,4,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step75942 : Forces 14 118 12 [1,6,0,0,8,9,10,4,11,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step123727 : Forces 14 118 13 [1,6,0,0,8,9,10,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step123728 : Forces 14 118 13 [1,6,12,0,8,9,10,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step123729 : Forces 14 118 13 [1,6,0,12,8,9,10,4,0,11,0,3,2] [] Required := by
  refine priced 9999 [(244,p 0xd9ab51b312814938a4984a4a34518828c2),(244,p 0x6cd5a8a94940a49c4a4c2c418820c2),(975,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step123730 : Forces 14 118 13 [1,6,0,0,8,9,10,4,12,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step123731 : Forces 14 118 13 [1,6,0,0,8,9,10,4,0,11,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step75943 : Forces 14 118 12 [1,6,0,0,8,9,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123728⟩, step123729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123730⟩, True.intro⟩, step123731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75944 : Forces 14 118 12 [1,6,0,0,8,9,10,4,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39696 : Forces 14 118 11 [1,6,0,0,8,9,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75940⟩, step75941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75942⟩, step75943⟩, step75944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75945 : Forces 14 118 12 [1,6,0,0,8,9,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step75946 : Forces 14 118 12 [1,6,11,0,8,9,0,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step75947 : Forces 14 118 12 [1,6,0,11,8,9,0,4,10,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step75948 : Forces 14 118 12 [1,6,0,0,8,9,11,4,10,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step75949 : Forces 14 118 12 [1,6,0,0,8,9,0,4,10,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step75950 : Forces 14 118 12 [1,6,0,0,8,9,0,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step39697 : Forces 14 118 11 [1,6,0,0,8,9,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step75945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75946⟩, step75947⟩, True.intro⟩, True.intro⟩, step75948⟩, True.intro⟩, True.intro⟩, step75949⟩, step75950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75951 : Forces 14 118 12 [1,6,0,0,8,9,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step75952 : Forces 14 118 12 [1,6,11,0,8,9,0,4,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step123732 : Forces 14 118 13 [1,6,0,11,8,9,0,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123733 : Forces 14 118 13 [1,6,12,11,8,9,0,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step123734 : Forces 14 118 13 [1,6,0,11,8,9,12,4,0,10,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step123735 : Forces 14 118 13 [1,6,0,11,8,9,0,4,12,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step123736 : Forces 14 118 13 [1,6,0,11,8,9,0,4,0,10,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step75953 : Forces 14 118 12 [1,6,0,11,8,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123734⟩, True.intro⟩, step123735⟩, True.intro⟩, step123736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123737 : Forces 14 118 13 [1,6,0,0,8,9,11,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step156095 : Forces 14 118 14 [1,6,12,0,8,9,11,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156096 : Forces 14 118 14 [1,6,12,13,8,9,11,4,0,10,0,3,2] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step156097 : Forces 14 118 14 [1,6,12,0,8,9,11,4,13,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step156098 : Forces 14 118 14 [1,6,12,0,8,9,11,4,0,10,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step123738 : Forces 14 118 13 [1,6,12,0,8,9,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step156095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156097⟩, True.intro⟩, step156098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123739 : Forces 14 118 13 [1,6,0,12,8,9,11,4,0,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step123740 : Forces 14 118 13 [1,6,0,0,8,9,11,4,12,10,0,3,2] [] Required := by
  refine priced 14 [(1,p 0x6cd5a86ad2356818b39134618830c2)] ?_
  decide +kernel

theorem step123741 : Forces 14 118 13 [1,6,0,0,8,9,11,4,0,10,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step75954 : Forces 14 118 12 [1,6,0,0,8,9,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step123737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123738⟩, step123739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123740⟩, True.intro⟩, step123741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75955 : Forces 14 118 12 [1,6,0,0,8,9,0,4,11,10,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab41528e614729134618830c2),(416,p 0x366ad435691ab41524e612728d34518828c2)] ?_
  decide +kernel

theorem step123742 : Forces 14 118 13 [1,6,0,0,8,9,0,4,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step123743 : Forces 14 118 13 [1,6,12,0,8,9,0,4,0,10,11,3,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce6162106)] ?_
  decide +kernel

theorem step156099 : Forces 14 118 14 [1,6,0,12,8,9,0,4,0,10,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step156100 : Forces 14 118 14 [1,6,13,12,8,9,0,4,0,10,11,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step156101 : Forces 14 118 14 [1,6,0,12,8,9,13,4,0,10,11,3,2] [] Required := by
  refine collision 5 8 9 13 26 ?_
  decide +kernel

theorem step156102 : Forces 14 118 14 [1,6,0,12,8,9,0,4,13,10,11,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step123744 : Forces 14 118 13 [1,6,0,12,8,9,0,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step156099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156101⟩, True.intro⟩, step156102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123745 : Forces 14 118 13 [1,6,0,0,8,9,12,4,0,10,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step123746 : Forces 14 118 13 [1,6,0,0,8,9,0,4,12,10,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step75956 : Forces 14 118 12 [1,6,0,0,8,9,0,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step123742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123743⟩, step123744⟩, True.intro⟩, True.intro⟩, step123745⟩, True.intro⟩, step123746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39698 : Forces 14 118 11 [1,6,0,0,8,9,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step75951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75952⟩, step75953⟩, True.intro⟩, True.intro⟩, step75954⟩, True.intro⟩, step75955⟩, True.intro⟩, step75956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75957 : Forces 14 118 12 [1,6,0,0,8,9,0,4,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step75958 : Forces 14 118 12 [1,6,11,0,8,9,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step123747 : Forces 14 118 13 [1,6,0,11,8,9,0,4,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step123748 : Forces 14 118 13 [1,6,12,11,8,9,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step123749 : Forces 14 118 13 [1,6,0,11,8,9,12,4,0,0,10,3,2] [] Required := by
  refine priced 2 [(2,p 0x5494a418c6)] ?_
  decide +kernel

theorem step123750 : Forces 14 118 13 [1,6,0,11,8,9,0,4,12,0,10,3,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(238,p 0xa52841ce24318818c2),(477,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step171484 : Forces 14 118 15 [1,6,0,11,8,9,0,4,0,12,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171485 : Forces 14 118 15 [1,6,14,11,8,9,0,4,0,12,10,3,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step171486 : Forces 14 118 15 [1,6,0,11,8,9,14,4,0,12,10,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step171487 : Forces 14 118 15 [1,6,0,11,8,9,0,4,14,12,10,3,2] [] Required := by
  refine priced 10 [(1,p 0xa92730839439c834518828c2)] ?_
  decide +kernel

theorem step156103 : Forces 14 118 14 [1,6,0,11,8,9,0,4,0,12,10,3,2] [] Required := by
  refine splitGap ?_ step171484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171486⟩, True.intro⟩, step171487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123751 : Forces 14 118 13 [1,6,0,11,8,9,0,4,0,12,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156103
  decide +kernel

theorem step75959 : Forces 14 118 12 [1,6,0,11,8,9,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step123747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123749⟩, True.intro⟩, step123750⟩, step123751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75960 : Forces 14 118 12 [1,6,0,0,8,9,11,4,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step75961 : Forces 14 118 12 [1,6,0,0,8,9,0,4,11,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step123752 : Forces 14 118 13 [1,6,0,0,8,9,0,4,0,11,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step123753 : Forces 14 118 13 [1,6,12,0,8,9,0,4,0,11,10,3,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce6162106)] ?_
  decide +kernel

theorem step171488 : Forces 14 118 15 [1,6,0,12,8,9,0,4,0,11,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171489 : Forces 14 118 15 [1,6,14,12,8,9,0,4,0,11,10,3,2] [] Required := by
  refine collision 2 4 9 13 26 ?_
  decide +kernel

theorem step171490 : Forces 14 118 15 [1,6,0,12,8,9,14,4,0,11,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x2a525024318818c2)] ?_
  decide +kernel

theorem step171491 : Forces 14 118 15 [1,6,0,12,8,9,0,4,14,11,10,3,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step156104 : Forces 14 118 14 [1,6,0,12,8,9,0,4,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step171488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171490⟩, True.intro⟩, step171491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123754 : Forces 14 118 13 [1,6,0,12,8,9,0,4,0,11,10,3,2] [] Required := by
  refine advance 10 12 ?_ step156104
  decide +kernel

theorem step123755 : Forces 14 118 13 [1,6,0,0,8,9,12,4,0,11,10,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step123756 : Forces 14 118 13 [1,6,0,0,8,9,0,4,12,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step75962 : Forces 14 118 12 [1,6,0,0,8,9,0,4,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step123752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123753⟩, step123754⟩, True.intro⟩, True.intro⟩, step123755⟩, True.intro⟩, step123756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39699 : Forces 14 118 11 [1,6,0,0,8,9,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step75957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75958⟩, step75959⟩, True.intro⟩, True.intro⟩, step75960⟩, True.intro⟩, step75961⟩, step75962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21313 : Forces 14 118 10 [1,6,0,0,8,9,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39694⟩, step39695⟩, True.intro⟩, True.intro⟩, step39696⟩, True.intro⟩, step39697⟩, step39698⟩, step39699⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
