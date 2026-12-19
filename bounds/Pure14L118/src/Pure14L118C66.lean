import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12932 : Forces 14 118 10 [1,3,0,0,8,0,0,6,0,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step12933 : Forces 14 118 10 [1,3,9,0,8,0,0,6,0,0,0,2,5] [] Required := by
  refine priced 9998 [(862,p 0xdb6c94941344831468a41852082902),(172,p 0xdb6a94941344831468a41852082902),(690,p 0xdaa99294113463142108),(1379,p 0x1525291e318c)] ?_
  decide +kernel

theorem step12934 : Forces 14 118 10 [1,3,0,9,8,0,0,6,0,0,0,2,5] [] Required := by
  refine priced 10001 [(215,p 0xdb6d9a94174c9314418834618830c2),(323,p 0xdb6d9894154c8314418834518828c2),(107,p 0xdb6c9694154c831441882c518828c2),(323,p 0xdb6a94941344831431882c518828c2),(107,p 0x1b553252822318c1c318818c2)] ?_
  decide +kernel

theorem step24253 : Forces 14 118 11 [1,3,0,0,8,9,0,6,0,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step24254 : Forces 14 118 11 [1,3,10,0,8,9,0,6,0,0,0,2,5] [] Required := by
  refine priced 10000 [(270,p 0x6db6cc4a0a92730939478c41862083102),(541,p 0x6db5ca4a0990730839468a41852082902),(1621,p 0xcaa992940839c2108)] ?_
  decide +kernel

theorem step24255 : Forces 14 118 11 [1,3,0,10,8,9,0,6,0,0,0,2,5] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(527,p 0x36daa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step24256 : Forces 14 118 11 [1,3,0,0,8,9,10,6,0,0,0,2,5] [] Required := by
  refine priced 10002 [(470,p 0x6db6cc4a0524e292612929134618830c2),(335,p 0x1b6d5292812938d2c418820c2),(403,p 0xdb2a92940b1c318818c2),(269,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step24257 : Forces 14 118 11 [1,3,0,0,8,9,0,6,10,0,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612728f34618830c2),(666,p 0x6ca52888e730b1c318818c2)] ?_
  decide +kernel

theorem step45050 : Forces 14 118 12 [1,3,0,0,8,9,0,6,0,10,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step83630 : Forces 14 118 13 [1,3,11,0,8,9,0,6,0,10,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83631 : Forces 14 118 13 [1,3,11,12,8,9,0,6,0,10,0,2,5] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83632 : Forces 14 118 13 [1,3,11,0,8,9,12,6,0,10,0,2,5] [] Required := by
  refine priced 9998 [(294,p 0x1b356a366a50292714930949488c41862083102),(882,p 0x6cd5a8a94940949c68841842082102),(589,p 0x62d64c94a02108)] ?_
  decide +kernel

theorem step83633 : Forces 14 118 13 [1,3,11,0,8,9,0,6,12,10,0,2,5] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83634 : Forces 14 118 13 [1,3,11,0,8,9,0,6,0,10,12,2,5] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45051 : Forces 14 118 12 [1,3,11,0,8,9,0,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step83630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83631⟩, True.intro⟩, True.intro⟩, step83632⟩, True.intro⟩, step83633⟩, True.intro⟩, step83634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45052 : Forces 14 118 12 [1,3,0,11,8,9,0,6,0,10,0,2,5] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step45053 : Forces 14 118 12 [1,3,0,0,8,9,11,6,0,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step45054 : Forces 14 118 12 [1,3,0,0,8,9,0,6,11,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step45055 : Forces 14 118 12 [1,3,0,0,8,9,0,6,0,10,11,2,5] [] Required := by
  refine priced 7 [(1,p 0xc94941320e610728d2c418820c2)] ?_
  decide +kernel

theorem step24258 : Forces 14 118 11 [1,3,0,0,8,9,0,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step45050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45051⟩, step45052⟩, True.intro⟩, True.intro⟩, step45053⟩, True.intro⟩, step45054⟩, True.intro⟩, step45055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24259 : Forces 14 118 11 [1,3,0,0,8,9,0,6,0,0,10,2,5] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step12935 : Forces 14 118 10 [1,3,0,0,8,9,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step24253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24254⟩, step24255⟩, True.intro⟩, True.intro⟩, step24256⟩, True.intro⟩, step24257⟩, step24258⟩, step24259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24260 : Forces 14 118 11 [1,3,0,0,8,0,9,6,0,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step24261 : Forces 14 118 11 [1,3,10,0,8,0,9,6,0,0,0,2,5] [] Required := by
  refine priced 10003 [(933,p 0x6db64a4a0524e4c831468a41852082902),(134,p 0x6db54a4a04a4e44831468a41852082902),(133,p 0x36aa64a503c63142108),(267,p 0xcaa4a523c63142108),(400,p 0x195494a4318c)] ?_
  decide +kernel

theorem step24262 : Forces 14 118 11 [1,3,0,10,8,0,9,6,0,0,0,2,5] [] Required := by
  refine priced 10002 [(69,p 0x6db6cd4a0524e4c831441882c518828c2),(764,p 0x6db64b4a0524e4c831441882c518828c2),(209,p 0x6db54a4a04a4e44831431882c518828c2),(208,p 0x6d54c94a0318c1c318818c2),(417,p 0x5ad6)] ?_
  decide +kernel

theorem step24263 : Forces 14 118 11 [1,3,0,0,8,10,9,6,0,0,0,2,5] [] Required := by
  refine priced 9996 [(444,p 0x6db6cc4a0524e292612929134618830c2),(519,p 0x1b6d5292812938d24418820c2),(148,p 0xdb6a92940b1c318818c2),(370,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step24264 : Forces 14 118 11 [1,3,0,0,8,0,9,6,10,0,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0x6db354916a40a51c992628f2c518828c2),(318,p 0x6db354914a40a51c990628f2c518828c2),(317,p 0x6db314914a40a51c990628d2c518828c2),(318,p 0x6ca52878c628b1c318818c2),(159,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step24265 : Forces 14 118 11 [1,3,0,0,8,0,9,6,0,10,0,2,5] [] Required := by
  refine priced 9999 [(222,p 0x6cd5a8d98940a49c990628f2c518828c2),(445,p 0x6cd5a8c94940a49c990628d2c518828c2),(444,p 0x6cd5a8a94940949c890628d24418820c2),(222,p 0x6cd5a8a94940949c890628b24418820c2)] ?_
  decide +kernel

theorem step24266 : Forces 14 118 11 [1,3,0,0,8,0,9,6,0,0,10,2,5] [] Required := by
  refine priced 5001 [(263,p 0x36d98940a49c99062912c518828c2),(88,p 0x36c94940949c890628f2c518828c2),(526,p 0x174c94a078c628b1c318818c2),(88,p 0x55325280c630b1c318818c2)] ?_
  decide +kernel

theorem step12936 : Forces 14 118 10 [1,3,0,0,8,0,9,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step24260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24261⟩, step24262⟩, True.intro⟩, step24263⟩, True.intro⟩, True.intro⟩, step24264⟩, step24265⟩, step24266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12937 : Forces 14 118 10 [1,3,0,0,8,0,0,6,9,0,0,2,5] [] Required := by
  refine priced 10002 [(216,p 0xdb66a9235482a992629134618830c2),(541,p 0xdb66a9231482a992628f34518828c2),(108,p 0x6d529492678c628b24318818c2),(54,p 0x1b294a2278c628b24318818c2),(54,p 0x1b294a2268c628b24318818c2),(54,p 0x1b294a2268c62891c318818c2),(324,p 0x64a52888c63091c318818c2)] ?_
  decide +kernel

theorem step24267 : Forces 14 118 11 [1,3,0,0,8,0,0,6,0,9,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step45056 : Forces 14 118 12 [1,3,10,0,8,0,0,6,0,9,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step45057 : Forces 14 118 12 [1,3,10,11,8,0,0,6,0,9,0,2,5] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step83635 : Forces 14 118 13 [1,3,10,0,8,11,0,6,0,9,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83636 : Forces 14 118 13 [1,3,10,12,8,11,0,6,0,9,0,2,5] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83637 : Forces 14 118 13 [1,3,10,0,8,11,12,6,0,9,0,2,5] [] Required := by
  refine priced 10000 [(526,p 0x6cd5a8b94940a49c68a41852082902),(1053,p 0x6cd5a8a94940949c58841842082102),(1053,p 0x4a52)] ?_
  decide +kernel

theorem step83638 : Forces 14 118 13 [1,3,10,0,8,11,0,6,12,9,0,2,5] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83639 : Forces 14 118 13 [1,3,10,0,8,11,0,6,0,9,12,2,5] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step45058 : Forces 14 118 12 [1,3,10,0,8,11,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step83635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83636⟩, True.intro⟩, True.intro⟩, step83637⟩, True.intro⟩, step83638⟩, True.intro⟩, step83639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45059 : Forces 14 118 12 [1,3,10,0,8,0,11,6,0,9,0,2,5] [] Required := by
  refine priced 10003 [(1053,p 0x366ad464a4a0524e44831468a41852082902),(526,p 0x356b2a4a503c63142108)] ?_
  decide +kernel

theorem step45060 : Forces 14 118 12 [1,3,10,0,8,0,0,6,11,9,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c931468c41852082902)] ?_
  decide +kernel

theorem step45061 : Forces 14 118 12 [1,3,10,0,8,0,0,6,0,9,11,2,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step24268 : Forces 14 118 11 [1,3,10,0,8,0,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step45056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step45057⟩, True.intro⟩, step45058⟩, step45059⟩, True.intro⟩, step45060⟩, True.intro⟩, step45061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24269 : Forces 14 118 11 [1,3,0,10,8,0,0,6,0,9,0,2,5] [] Required := by
  refine priced 49 [(1,p 0x6cd5a8d9a9417549314418834618830c2),(1,p 0x6cd5a8d9a94154c831441882c518828c2),(4,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step45062 : Forces 14 118 12 [1,3,0,0,8,10,0,6,0,9,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step83640 : Forces 14 118 13 [1,3,11,0,8,10,0,6,0,9,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83641 : Forces 14 118 13 [1,3,11,12,8,10,0,6,0,9,0,2,5] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83642 : Forces 14 118 13 [1,3,11,0,8,10,12,6,0,9,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step83643 : Forces 14 118 13 [1,3,11,0,8,10,0,6,12,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step83644 : Forces 14 118 13 [1,3,11,0,8,10,0,6,0,9,12,2,5] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45063 : Forces 14 118 12 [1,3,11,0,8,10,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step83640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83641⟩, True.intro⟩, True.intro⟩, step83642⟩, True.intro⟩, step83643⟩, True.intro⟩, step83644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45064 : Forces 14 118 12 [1,3,0,11,8,10,0,6,0,9,0,2,5] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step45065 : Forces 14 118 12 [1,3,0,0,8,10,11,6,0,9,0,2,5] [] Required := by
  refine priced 9996 [(333,p 0x366ad46cd4a0524e292612929134618830c2),(334,p 0xd9ab515292812938d24418820c2),(666,p 0xd9ab515292812938b24418820c2)] ?_
  decide +kernel

theorem step45066 : Forces 14 118 12 [1,3,0,0,8,10,0,6,11,9,0,2,5] [] Required := by
  refine priced 10004 [(541,p 0x366ad435691ab41728e612729134618830c2),(180,p 0x366ad435691ab41524e610728d34618830c2),(270,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step45067 : Forces 14 118 12 [1,3,0,0,8,10,0,6,0,9,11,2,5] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step24270 : Forces 14 118 11 [1,3,0,0,8,10,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step45062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45063⟩, step45064⟩, True.intro⟩, True.intro⟩, step45065⟩, True.intro⟩, step45066⟩, True.intro⟩, step45067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24271 : Forces 14 118 11 [1,3,0,0,8,0,10,6,0,9,0,2,5] [] Required := by
  refine priced 9999 [(222,p 0x6cd5a8d98940a49c990628f2c518828c2),(445,p 0x6cd5a8c94940a49c990628d2c518828c2),(444,p 0x6cd5a8a94940949c890628d24418820c2),(222,p 0x6cd5a8a94940949c890628b24418820c2)] ?_
  decide +kernel

theorem step24272 : Forces 14 118 11 [1,3,0,0,8,0,0,6,10,9,0,2,5] [] Required := by
  refine priced 10004 [(323,p 0x6cd5a86ad235682aa92628f34618830c2),(242,p 0x6cd5a86ad235682a990628d2c518828c2),(403,p 0x366ad431692a990628d2c518828c2),(322,p 0x3c631818c6)] ?_
  decide +kernel

theorem step24273 : Forces 14 118 11 [1,3,0,0,8,0,0,6,0,9,10,2,5] [] Required := by
  refine priced 10004 [(286,p 0x1b35282a990628f34518828c2),(857,p 0x17292826890628d2c418820c2),(286,p 0x1529282288c628b24318818c2)] ?_
  decide +kernel

theorem step12938 : Forces 14 118 10 [1,3,0,0,8,0,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step24267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24268⟩, step24269⟩, True.intro⟩, step24270⟩, step24271⟩, True.intro⟩, step24272⟩, True.intro⟩, step24273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12939 : Forces 14 118 10 [1,3,0,0,8,0,0,6,0,0,9,2,5] [] Required := by
  refine priced 10000 [(172,p 0x6db35282a992629134618830c2),(343,p 0x6db31282a990628f2c518828c2),(207,p 0x6d9292826890628f2c518828c2),(34,p 0x6d9292826890628d2c518828c2),(825,p 0x5d325282278c628b1c318818c2),(68,p 0x55325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step6125 : Forces 14 118 9 [1,3,0,0,8,0,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step12932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12933⟩, step12934⟩, True.intro⟩, step12935⟩, step12936⟩, True.intro⟩, step12937⟩, step12938⟩, step12939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12940 : Forces 14 118 10 [1,3,0,0,0,8,0,6,0,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step12941 : Forces 14 118 10 [1,3,9,0,0,8,0,6,0,0,0,2,5] [] Required := by
  refine priced 9998 [(294,p 0xdb6d9a941528e62678c41862083102),(294,p 0xdb6a94941320e61e68a41842082102),(588,p 0xdb6a94941320e61e68841842082102),(589,p 0x32aa64a5020e71a2108)] ?_
  decide +kernel

theorem step12942 : Forces 14 118 10 [1,3,0,9,0,8,0,6,0,0,0,2,5] [] Required := by
  refine priced 10002 [(351,p 0xdb6d9a941524e626414834618830c2),(88,p 0xdb6a94941324e61e314824418820c2),(701,p 0xdb6a94941320e61e314824418820c2),(176,p 0xdb2a92941320e61a314824418820c2),(88,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step24274 : Forces 14 118 11 [1,3,0,0,9,8,0,6,0,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step24275 : Forces 14 118 11 [1,3,10,0,9,8,0,6,0,0,0,2,5] [] Required := by
  refine priced 10000 [(270,p 0x6db6cc4a0a92730939478c41862083102),(541,p 0x6db5ca4a0990730839468a41852082902),(1621,p 0xcaa992940839c2108)] ?_
  decide +kernel

theorem step24276 : Forces 14 118 11 [1,3,0,10,9,8,0,6,0,0,0,2,5] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(527,p 0x36daa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step24277 : Forces 14 118 11 [1,3,0,0,9,8,10,6,0,0,0,2,5] [] Required := by
  refine priced 10002 [(470,p 0x6db6cc4a0524e292612929134618830c2),(335,p 0x1b6d5292812938d2c418820c2),(403,p 0xdb2a92940b1c318818c2),(269,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step24278 : Forces 14 118 11 [1,3,0,0,9,8,0,6,10,0,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612728f34618830c2),(666,p 0x6ca52888e730b1c318818c2)] ?_
  decide +kernel

theorem step45068 : Forces 14 118 12 [1,3,0,0,9,8,0,6,0,10,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step83645 : Forces 14 118 13 [1,3,11,0,9,8,0,6,0,10,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step83646 : Forces 14 118 13 [1,3,11,12,9,8,0,6,0,10,0,2,5] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step83647 : Forces 14 118 13 [1,3,11,0,9,8,12,6,0,10,0,2,5] [] Required := by
  refine priced 9998 [(294,p 0x1b356a366a50292714930949488c41862083102),(882,p 0x6cd5a8a94940949c68841842082102),(589,p 0x62d64c94a02108)] ?_
  decide +kernel

theorem step83648 : Forces 14 118 13 [1,3,11,0,9,8,0,6,12,10,0,2,5] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step83649 : Forces 14 118 13 [1,3,11,0,9,8,0,6,0,10,12,2,5] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step45069 : Forces 14 118 12 [1,3,11,0,9,8,0,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step83645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83646⟩, True.intro⟩, True.intro⟩, step83647⟩, True.intro⟩, step83648⟩, True.intro⟩, step83649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45070 : Forces 14 118 12 [1,3,0,11,9,8,0,6,0,10,0,2,5] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cd4a0a92730839441c834618830c2),(555,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step45071 : Forces 14 118 12 [1,3,0,0,9,8,11,6,0,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step45072 : Forces 14 118 12 [1,3,0,0,9,8,0,6,11,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step45073 : Forces 14 118 12 [1,3,0,0,9,8,0,6,0,10,11,2,5] [] Required := by
  refine priced 7 [(1,p 0xc94941320e610728d2c418820c2)] ?_
  decide +kernel

theorem step24279 : Forces 14 118 11 [1,3,0,0,9,8,0,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step45068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45069⟩, step45070⟩, True.intro⟩, True.intro⟩, step45071⟩, True.intro⟩, step45072⟩, True.intro⟩, step45073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24280 : Forces 14 118 11 [1,3,0,0,9,8,0,6,0,0,10,2,5] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step12943 : Forces 14 118 10 [1,3,0,0,9,8,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step24274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24275⟩, step24276⟩, True.intro⟩, True.intro⟩, step24277⟩, True.intro⟩, step24278⟩, step24279⟩, step24280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12944 : Forces 14 118 10 [1,3,0,0,0,8,9,6,0,0,0,2,5] [] Required := by
  refine priced 99 [(2,p 0xdb6c94940949c4a4c44f24418820c2),(5,p 0xdb6a94940949c4a4c44d24418820c2),(3,p 0xdb2a94940949c4a4c44d24418820c2),(5,p 0x6d954a4a04a4e3cd24418820c2),(2,p 0x6d95494a04a4e3cd1c318818c2),(1,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step24281 : Forces 14 118 11 [1,3,0,0,0,8,0,6,9,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step24282 : Forces 14 118 11 [1,3,10,0,0,8,0,6,9,0,0,2,5] [] Required := by
  refine priced 10005 [(541,p 0x6db354918a41528e62678c41862083102),(270,p 0x6d9294914a41320e61a58841842082102),(540,p 0xdaa52924473986922106),(541,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step24283 : Forces 14 118 11 [1,3,0,10,0,8,0,6,9,0,0,2,5] [] Required := by
  refine priced 10000 [(463,p 0x6db35491aa41528e626414834618830c2),(93,p 0x6db294914a41324e61e314824418820c2),(555,p 0x6d9294914a41320e61a314824418820c2),(185,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step24284 : Forces 14 118 11 [1,3,0,0,10,8,0,6,9,0,0,2,5] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612728f34618830c2),(666,p 0x6ca52888e730b1c318818c2)] ?_
  decide +kernel

theorem step24285 : Forces 14 118 11 [1,3,0,0,0,8,10,6,9,0,0,2,5] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa40b51c528c4d134618830c2),(1,p 0x1b6ca524529044d24418820c2),(1,p 0x1b6ca52452903cd24418820c2),(1,p 0x1b64a52452903cd24418820c2),(1,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step24286 : Forces 14 118 11 [1,3,0,0,0,8,0,6,9,10,0,2,5] [] Required := by
  refine priced 10000 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(263,p 0x366ad431692649cc3cd24418820c2),(264,p 0x1b356a2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step45074 : Forces 14 118 12 [1,3,0,0,0,8,0,6,9,0,10,2,5] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step45075 : Forces 14 118 12 [1,3,11,0,0,8,0,6,9,0,10,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step131235 : Forces 14 118 14 [1,3,0,11,0,8,0,6,9,0,10,2,5] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step131236 : Forces 14 118 14 [1,3,13,11,0,8,0,6,9,0,10,2,5] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step131237 : Forces 14 118 14 [1,3,0,11,13,8,0,6,9,0,10,2,5] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step131238 : Forces 14 118 14 [1,3,0,11,0,8,13,6,9,0,10,2,5] [] Required := by
  refine priced 9999 [(1333,p 0x365a9229481e314824418820c2),(667,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131239 : Forces 14 118 14 [1,3,0,11,0,8,0,6,9,13,10,2,5] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step83650 : Forces 14 118 13 [1,3,0,11,0,8,0,6,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step131235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131236⟩, True.intro⟩, step131237⟩, True.intro⟩, step131238⟩, True.intro⟩, True.intro⟩, step131239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45076 : Forces 14 118 12 [1,3,0,11,0,8,0,6,9,0,10,2,5] [] Required := by
  refine advance 10 12 ?_ step83650
  decide +kernel

theorem step45077 : Forces 14 118 12 [1,3,0,0,11,8,0,6,9,0,10,2,5] [] Required := by
  refine priced 10000 [(339,p 0x1b35491aa41528e612729134618830c2),(339,p 0x1b35491aa41524e610728d34518828c2),(847,p 0xa52888e730b1c318818c2)] ?_
  decide +kernel

theorem step45078 : Forces 14 118 12 [1,3,0,0,0,8,11,6,9,0,10,2,5] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step45079 : Forces 14 118 12 [1,3,0,0,0,8,0,6,9,11,10,2,5] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step24287 : Forces 14 118 11 [1,3,0,0,0,8,0,6,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step45074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45075⟩, step45076⟩, step45077⟩, True.intro⟩, step45078⟩, True.intro⟩, True.intro⟩, step45079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12945 : Forces 14 118 10 [1,3,0,0,0,8,0,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step24281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24282⟩, step24283⟩, step24284⟩, True.intro⟩, step24285⟩, True.intro⟩, True.intro⟩, step24286⟩, step24287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12946 : Forces 14 118 10 [1,3,0,0,0,8,0,6,0,9,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xd9ab51b35282a51cc4cf34618830c2),(953,p 0xd9ab51529282641cc3cd24418820c2),(159,p 0x1ab59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step24288 : Forces 14 118 11 [1,3,0,0,0,8,0,6,0,0,9,2,5] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step24289 : Forces 14 118 11 [1,3,10,0,0,8,0,6,0,0,9,2,5] [] Required := by
  refine priced 9 [(1,p 0x36a94941320e61e68841842082102),(1,p 0x2e99294111ce61a2108),(1,p 0x55325281a2108)] ?_
  decide +kernel

theorem step24290 : Forces 14 118 11 [1,3,0,10,0,8,0,6,0,0,9,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x36a94941320e61e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step24291 : Forces 14 118 11 [1,3,0,0,10,8,0,6,0,0,9,2,5] [] Required := by
  refine priced 9999 [(476,p 0x36d9a941524e612729134618830c2),(238,p 0x36a94941320e60e728d24418820c2),(238,p 0x195494a088e730b1c318818c2),(715,p 0x174c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step24292 : Forces 14 118 11 [1,3,0,0,0,8,10,6,0,0,9,2,5] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step24293 : Forces 14 118 11 [1,3,0,0,0,8,0,6,10,0,9,2,5] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step24294 : Forces 14 118 11 [1,3,0,0,0,8,0,6,0,10,9,2,5] [] Required := by
  refine priced 10001 [(21,p 0x1b35283251cc4d134518828c2),(271,p 0x1b35282a49cc44d34518828c2),(21,p 0x1b35282a49cc44d2c518828c2),(42,p 0x1529282641cc44d24418820c2),(1086,p 0x1529282641cc3cd24418820c2),(41,p 0x1529282641cc3cb1c318818c2)] ?_
  decide +kernel

theorem step12947 : Forces 14 118 10 [1,3,0,0,0,8,0,6,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step24288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24289⟩, step24290⟩, step24291⟩, True.intro⟩, step24292⟩, True.intro⟩, step24293⟩, step24294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6126 : Forces 14 118 9 [1,3,0,0,0,8,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step12940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12941⟩, step12942⟩, step12943⟩, True.intro⟩, step12944⟩, True.intro⟩, step12945⟩, step12946⟩, step12947⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
