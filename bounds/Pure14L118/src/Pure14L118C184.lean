import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6718 : Forces 14 118 9 [1,3,0,0,5,6,0,0,0,7,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b5d524e610728f34518828c2),(2,p 0x36d9ab51555320e60e728d24418820c2),(2,p 0x6cd5ac9a688e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6719 : Forces 14 118 9 [1,3,8,0,5,6,0,0,0,7,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step6720 : Forces 14 118 9 [1,3,0,8,5,6,0,0,0,7,0,0,2] [] Required := by
  refine priced 82 [(1,p 0x1b6cd5a8daea92730839439c834618830c2),(6,p 0x1b6cd5a8daea92730839439c834518828c2),(1,p 0x1b6cd5a8baa890730839439c834518828c2)] ?_
  decide +kernel

theorem step6721 : Forces 14 118 9 [1,3,0,0,5,6,8,0,0,7,0,0,2] [] Required := by
  refine priced 10005 [(167,p 0x1b6cd5a8dae520e29061482913c718838c2),(500,p 0x1b6cd5a8dae520e250610828f34518828c2),(83,p 0x1b6cb5a8aa6420e210610828b1c318818c2),(750,p 0xdb65ad4551210710830b1c318818c2)] ?_
  decide +kernel

theorem step14129 : Forces 14 118 10 [1,3,0,0,5,6,0,8,0,7,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e610728f34518828c2),(2,p 0x1b6cd5a8a94941320e60e728d24418820c2),(2,p 0x366ad64c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14130 : Forces 14 118 10 [1,3,9,0,5,6,0,8,0,7,0,0,2] [] Required := by
  refine priced 10001 [(161,p 0xdb66ad46cb4a0a94730939488e41862083102),(484,p 0xdb66ad46cb4a0a92730839478c41852082902),(323,p 0xdb66ad45ca4a0990730839468a41842082102),(645,p 0x36b96b5094a439ce),(806,p 0x6b18)] ?_
  decide +kernel

theorem step14131 : Forces 14 118 10 [1,3,0,9,5,6,0,8,0,7,0,0,2] [] Required := by
  refine priced 16 [(1,p 0xdb66ad46cb4a0a92730839439c834518828c2),(1,p 0x6db356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step14132 : Forces 14 118 10 [1,3,0,0,5,6,9,8,0,7,0,0,2] [] Required := by
  refine priced 10001 [(427,p 0xdb66ad46cc4a05a4e29261492913c718838c2),(171,p 0x36d9ab517292812938d24418820c2),(200,p 0x36d9ab515292812938d24418820c2),(171,p 0x36d9ab515292812938d1c318818c2),(285,p 0x6cb5ac4a521c318818c2),(1168,p 0x365ad6)] ?_
  decide +kernel

theorem step14133 : Forces 14 118 10 [1,3,0,0,5,6,0,8,9,7,0,0,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66ad4356916b41524e610728f34518828c2),(217,p 0x6cd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step14134 : Forces 14 118 10 [1,3,0,0,5,6,0,8,0,7,9,0,2] [] Required := by
  refine priced 10000 [(182,p 0xd9ac58d628d98941524e612728f34618830c2),(363,p 0xd9ac58d628d96941524e610728f34618830c2),(728,p 0xd9ac58d628b94941120e610728d24318818c2),(545,p 0xd63018c6)] ?_
  decide +kernel

theorem step14135 : Forces 14 118 10 [1,3,0,0,5,6,0,8,0,7,0,9,2] [] Required := by
  refine collision 4 6 11 13 11 ?_
  decide +kernel

theorem step6722 : Forces 14 118 9 [1,3,0,0,5,6,0,8,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step14129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14130⟩, step14131⟩, True.intro⟩, True.intro⟩, step14132⟩, True.intro⟩, step14133⟩, True.intro⟩, step14134⟩, step14135⟩, True.intro⟩
  decide +kernel

theorem step6723 : Forces 14 118 9 [1,3,0,0,5,6,0,0,8,7,0,0,2] [] Required := by
  refine priced 9998 [(230,p 0x1b6cd5a86ad26d528e612728f34618830c2),(625,p 0x1b6cd5a86ad25d524e610728f34518828c2),(66,p 0x1b6cd5a85ad25511ce60e728b1c318818c2),(263,p 0x1b5cb5a889e39cc1c318818c2)] ?_
  decide +kernel

theorem step6724 : Forces 14 118 9 [1,3,0,0,5,6,0,0,0,7,8,0,2] [] Required := by
  refine priced 10002 [(263,p 0x1b358b1ac51b5d524e610729134618830c2),(351,p 0x1b358b1ac51b5d524e610728f34518828c2),(439,p 0x1b358b1ac51755120e60e728d24318818c2),(351,p 0x1b358b1ac5154d11ce60e728b1c318818c2),(175,p 0xd63042101c318818c2)] ?_
  decide +kernel

theorem step14136 : Forces 14 118 10 [1,3,0,0,5,6,0,0,0,7,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step14137 : Forces 14 118 10 [1,3,9,0,5,6,0,0,0,7,0,8,2] [] Required := by
  refine priced 9998 [(588,p 0x6cd5a8daa992730839478c41862083102),(2353,p 0x62d64d13c73982108),(2353,p 0x264210)] ?_
  decide +kernel

theorem step14138 : Forces 14 118 10 [1,3,0,9,5,6,0,0,0,7,0,8,2] [] Required := by
  refine priced 9998 [(215,p 0x6cd5a8db6a94730939449c83c618830c2),(24,p 0x6cd5a8db2992730839441c83c618830c2),(383,p 0x6cd5a8db2992730839441c834618830c2),(24,p 0x6cd5a8daa992730839441c834618830c2),(143,p 0x6cd5a8daa990730839439c834518828c2),(144,p 0x366ad455344839839ca24318818c2),(287,p 0x316b2689e39cc)] ?_
  decide +kernel

theorem step14139 : Forces 14 118 10 [1,3,0,0,5,6,9,0,0,7,0,8,2] [] Required := by
  refine priced 10000 [(476,p 0x6cd5a8db65a0e29061482913c718838c2),(953,p 0x1b2d6a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step88682 : Forces 14 118 13 [1,3,0,0,5,6,0,9,0,7,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step133812 : Forces 14 118 14 [1,3,12,0,5,6,0,9,0,7,0,8,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step133813 : Forces 14 118 14 [1,3,12,13,5,6,0,9,0,7,0,8,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step133814 : Forces 14 118 14 [1,3,12,0,5,6,13,9,0,7,0,8,2] [] Required := by
  refine priced 9997 [(714,p 0x1b356a365a50292714930949488c41862083102),(715,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step133815 : Forces 14 118 14 [1,3,12,0,5,6,0,9,13,7,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a92730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step161056 : Forces 14 118 15 [1,3,12,0,5,6,0,9,0,7,13,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step161057 : Forces 14 118 15 [1,3,12,14,5,6,0,9,0,7,13,8,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step161058 : Forces 14 118 15 [1,3,12,0,5,6,14,9,0,7,13,8,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step161059 : Forces 14 118 15 [1,3,12,0,5,6,0,9,14,7,13,8,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step133816 : Forces 14 118 14 [1,3,12,0,5,6,0,9,0,7,13,8,2] [] Required := by
  refine splitGap ?_ step161056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161057⟩, True.intro⟩, True.intro⟩, step161058⟩, True.intro⟩, step161059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88683 : Forces 14 118 13 [1,3,12,0,5,6,0,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step133812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133813⟩, True.intro⟩, True.intro⟩, step133814⟩, True.intro⟩, step133815⟩, True.intro⟩, step133816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88684 : Forces 14 118 13 [1,3,0,12,5,6,0,9,0,7,0,8,2] [] Required := by
  refine priced 9997 [(625,p 0x366ad46cb4a0a94730939441c834618830c2),(208,p 0x366ad45ca4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step88685 : Forces 14 118 13 [1,3,0,0,5,6,12,9,0,7,0,8,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cb4a0524e292612929134618830c2),(277,p 0x6cd5a8a94940d24318818c2),(556,p 0x6cb5a8a92940b1c318818c2),(555,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step88686 : Forces 14 118 13 [1,3,0,0,5,6,0,9,12,7,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x366ad435691ab41728e614729134618830c2),(1,p 0x366ad4356916b41524e610728f34518828c2)] ?_
  decide +kernel

theorem step133817 : Forces 14 118 14 [1,3,0,0,5,6,0,9,0,7,12,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step161060 : Forces 14 118 15 [1,3,13,0,5,6,0,9,0,7,12,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step161061 : Forces 14 118 15 [1,3,13,14,5,6,0,9,0,7,12,8,2] [] Required := by
  refine collision 2 4 9 12 27 ?_
  decide +kernel

theorem step161062 : Forces 14 118 15 [1,3,13,0,5,6,14,9,0,7,12,8,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step161063 : Forces 14 118 15 [1,3,13,0,5,6,0,9,14,7,12,8,2] [] Required := by
  refine priced 17 [(1,p 0xa94730939478c41862083102),(1,p 0x2241cc1ce51a2106)] ?_
  decide +kernel

theorem step133818 : Forces 14 118 14 [1,3,13,0,5,6,0,9,0,7,12,8,2] [] Required := by
  refine splitGap ?_ step161060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161061⟩, True.intro⟩, True.intro⟩, step161062⟩, True.intro⟩, step161063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133819 : Forces 14 118 14 [1,3,0,13,5,6,0,9,0,7,12,8,2] [] Required := by
  refine priced 10005 [(303,p 0x6cd4a0a94730939441c834618830c2),(455,p 0x6cb4a0992730839441c834618830c2),(303,p 0x2a4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step133820 : Forces 14 118 14 [1,3,0,0,5,6,13,9,0,7,12,8,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step133821 : Forces 14 118 14 [1,3,0,0,5,6,0,9,13,7,12,8,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step88687 : Forces 14 118 13 [1,3,0,0,5,6,0,9,0,7,12,8,2] [] Required := by
  refine splitGap ?_ step133817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133818⟩, step133819⟩, True.intro⟩, True.intro⟩, step133820⟩, True.intro⟩, step133821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50184 : Forces 14 118 12 [1,3,0,0,5,6,0,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step88682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88683⟩, step88684⟩, True.intro⟩, True.intro⟩, step88685⟩, True.intro⟩, step88686⟩, True.intro⟩, step88687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27148 : Forces 14 118 11 [1,3,0,0,5,6,0,9,0,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step50184
  decide +kernel

theorem step14140 : Forces 14 118 10 [1,3,0,0,5,6,0,9,0,7,0,8,2] [] Required := by
  refine advance 11 13 ?_ step27148
  decide +kernel

theorem step14141 : Forces 14 118 10 [1,3,0,0,5,6,0,0,9,7,0,8,2] [] Required := by
  refine priced 10003 [(667,p 0x6cd5a86ad265524e612728f34618830c2),(333,p 0x3662d44d11ce60e728b1c318818c2),(333,p 0x6ad64d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step14142 : Forces 14 118 10 [1,3,0,0,5,6,0,0,0,7,9,8,2] [] Required := by
  refine priced 10001 [(217,p 0x1b6d524e610728f34618830c2),(218,p 0x1b5d320e610728f34518828c2),(1304,p 0x154d11ce60e728d1c318818c2),(435,p 0xaa678e730b1c318818c2),(869,p 0x4210)] ?_
  decide +kernel

theorem step6725 : Forces 14 118 9 [1,3,0,0,5,6,0,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step14136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14137⟩, step14138⟩, True.intro⟩, True.intro⟩, step14139⟩, step14140⟩, step14141⟩, True.intro⟩, step14142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3018 : Forces 14 118 8 [1,3,0,0,5,6,0,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step6718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6719⟩, step6720⟩, True.intro⟩, True.intro⟩, step6721⟩, step6722⟩, step6723⟩, True.intro⟩, step6724⟩, step6725⟩, True.intro⟩
  decide +kernel

theorem step6726 : Forces 14 118 9 [1,3,0,0,5,6,0,0,0,0,7,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5d524e610728f34518828c2),(2,p 0x366b166d555320e60e728d24418820c2),(2,p 0x1b358b2a9a688e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6727 : Forces 14 118 9 [1,3,8,0,5,6,0,0,0,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step6728 : Forces 14 118 9 [1,3,0,8,5,6,0,0,0,0,7,0,2] [] Required := by
  refine priced 10002 [(161,p 0x1b358b36daea92730839441c834618830c2),(645,p 0x1b358b36daea92730839439c834518828c2),(162,p 0x1b358b36baa992730839439c834518828c2),(322,p 0x358c2239ce)] ?_
  decide +kernel

theorem step6729 : Forces 14 118 9 [1,3,0,0,5,6,8,0,0,0,7,0,2] [] Required := by
  refine priced 9998 [(455,p 0x1b358b36dae520e250612829134618830c2),(64,p 0x1b358b36dae520e250610828f34518828c2),(65,p 0x1b358b36ba64a0e210610828d24318818c2),(130,p 0xd9ac59b553210710830d24318818c2),(65,p 0xd9ac59b553210710830d1c318818c2),(779,p 0x6cd62cbaa990838b1c318818c2),(195,p 0x6cd62cbaa890838b1c318818c2),(195,p 0xd6304a52)] ?_
  decide +kernel

theorem step6730 : Forces 14 118 9 [1,3,0,0,5,6,0,8,0,0,7,0,2] [] Required := by
  refine priced 10000 [(119,p 0x1b358b36d9a941524e612729134618830c2),(476,p 0x1b358b36d98941524e612728f34618830c2),(238,p 0x1b358b36a92941120e60e728d1c318818c2),(715,p 0xd9ac5974c94a088e730b1c318818c2),(119,p 0xd6305294)] ?_
  decide +kernel

theorem step6731 : Forces 14 118 9 [1,3,0,0,5,6,0,0,8,0,7,0,2] [] Required := by
  refine priced 10004 [(240,p 0x1b358b366a926d728e612729134618830c2),(404,p 0x1b358b366a925d324e612728f34618830c2),(28,p 0x1b358b365a924d11ce60e728b1c318818c2),(577,p 0x1b358b2e52924d11ce60e728b1c318818c2),(29,p 0xd9ac59729492678e730b1c318818c2),(124,p 0x366b165ca52498e73891c318818c2)] ?_
  decide +kernel

theorem step6732 : Forces 14 118 9 [1,3,0,0,5,6,0,0,0,8,7,0,2] [] Required := by
  refine priced 10002 [(263,p 0x1b358b1ac51b5d524e610729134618830c2),(351,p 0x1b358b1ac51b5d524e610728f34518828c2),(439,p 0x1b358b1ac51755120e60e728d24318818c2),(351,p 0x1b358b1ac5154d11ce60e728b1c318818c2),(175,p 0xd63042101c318818c2)] ?_
  decide +kernel

theorem step6733 : Forces 14 118 9 [1,3,0,0,5,6,0,0,0,0,7,8,2] [] Required := by
  refine priced 10002 [(370,p 0x6db6d524e612729134618830c2),(124,p 0x6db5d324e612728f34618830c2),(494,p 0x6554d11ce60e728d1c318818c2),(247,p 0x5d54d11ce60e728b1c318818c2),(123,p 0x2e9a688e730b1c318818c2),(494,p 0x2e9a678e730b1c318818c2)] ?_
  decide +kernel

theorem step3019 : Forces 14 118 8 [1,3,0,0,5,6,0,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step6726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6727⟩, step6728⟩, True.intro⟩, True.intro⟩, step6729⟩, step6730⟩, step6731⟩, step6732⟩, True.intro⟩, step6733⟩, True.intro⟩
  decide +kernel

end Pure14L118
