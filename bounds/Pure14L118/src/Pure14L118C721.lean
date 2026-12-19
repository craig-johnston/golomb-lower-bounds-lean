import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4428 : Forces 14 118 8 [1,0,0,0,5,0,0,0,0,3,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d755320c51e6962882),(2,p 0x366ad45554d11cc51a4922082),(2,p 0x6ad64d344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19458 : Forces 14 118 10 [1,7,0,0,5,0,0,0,0,3,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step36787 : Forces 14 118 11 [1,7,9,0,5,0,0,0,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step36788 : Forces 14 118 11 [1,7,9,10,5,0,0,0,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step69799 : Forces 14 118 12 [1,7,9,0,5,10,0,0,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step69800 : Forces 14 118 12 [1,7,9,11,5,10,0,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step116266 : Forces 14 118 13 [1,7,9,0,5,10,11,0,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116267 : Forces 14 118 13 [1,7,9,12,5,10,11,0,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step151765 : Forces 14 118 14 [1,7,9,0,5,10,11,12,0,3,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151766 : Forces 14 118 14 [1,7,9,13,5,10,11,12,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step151767 : Forces 14 118 14 [1,7,9,0,5,10,11,12,13,3,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step151768 : Forces 14 118 14 [1,7,9,0,5,10,11,12,0,3,13,4,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step116268 : Forces 14 118 13 [1,7,9,0,5,10,11,12,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step151765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151767⟩, True.intro⟩, step151768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116269 : Forces 14 118 13 [1,7,9,0,5,10,11,0,12,3,0,4,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step116270 : Forces 14 118 13 [1,7,9,0,5,10,11,0,0,3,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step69801 : Forces 14 118 12 [1,7,9,0,5,10,11,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116268⟩, step116269⟩, True.intro⟩, step116270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116271 : Forces 14 118 13 [1,7,9,0,5,10,0,11,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116272 : Forces 14 118 13 [1,7,9,12,5,10,0,11,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step151769 : Forces 14 118 14 [1,7,9,0,5,10,12,11,0,3,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151770 : Forces 14 118 14 [1,7,9,13,5,10,12,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step151771 : Forces 14 118 14 [1,7,9,0,5,10,12,11,13,3,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step151772 : Forces 14 118 14 [1,7,9,0,5,10,12,11,0,3,13,4,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step116273 : Forces 14 118 13 [1,7,9,0,5,10,12,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step151769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151771⟩, True.intro⟩, step151772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116274 : Forces 14 118 13 [1,7,9,0,5,10,0,11,12,3,0,4,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step116275 : Forces 14 118 13 [1,7,9,0,5,10,0,11,0,3,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step69802 : Forces 14 118 12 [1,7,9,0,5,10,0,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116272⟩, True.intro⟩, True.intro⟩, step116273⟩, True.intro⟩, step116274⟩, True.intro⟩, step116275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69803 : Forces 14 118 12 [1,7,9,0,5,10,0,0,11,3,0,4,2] [] Required := by
  refine priced 80 [(1,p 0x366ad4356936a94730939478c41852082902),(5,p 0x366ad435692ea92730839478c41852082902),(2,p 0x366ad435692aa90730839468a41842082102)] ?_
  decide +kernel

theorem step69804 : Forces 14 118 12 [1,7,9,0,5,10,0,0,0,3,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step36789 : Forces 14 118 11 [1,7,9,0,5,10,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69800⟩, True.intro⟩, True.intro⟩, step69801⟩, step69802⟩, step69803⟩, True.intro⟩, step69804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36790 : Forces 14 118 11 [1,7,9,0,5,0,10,0,0,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step36791 : Forces 14 118 11 [1,7,9,0,5,0,0,10,0,3,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d96941544831468c41852082902),(527,p 0x6cd5a8d94941544831468a41852082902),(1579,p 0x1e318c)] ?_
  decide +kernel

theorem step36792 : Forces 14 118 11 [1,7,9,0,5,0,0,0,10,3,0,4,2] [] Required := by
  refine priced 10005 [(896,p 0x6cd5a86ad25d54c831478c41852082902),(149,p 0x6cd5a85ad25513c73142108),(448,p 0x89e318c)] ?_
  decide +kernel

theorem step36793 : Forces 14 118 11 [1,7,9,0,5,0,0,0,0,3,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step19459 : Forces 14 118 10 [1,7,9,0,5,0,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36788⟩, True.intro⟩, step36789⟩, step36790⟩, step36791⟩, step36792⟩, True.intro⟩, step36793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19460 : Forces 14 118 10 [1,7,0,9,5,0,0,0,0,3,0,4,2] [] Required := by
  refine priced 10003 [(769,p 0xd9ab51b5d54c8314398834518828c2),(257,p 0xd9ab51955144831439882c518828c2),(128,p 0x5cb5a889e318c)] ?_
  decide +kernel

theorem step36794 : Forces 14 118 11 [1,7,0,0,5,9,0,0,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step69805 : Forces 14 118 12 [1,7,10,0,5,9,0,0,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step69806 : Forces 14 118 12 [1,7,10,11,5,9,0,0,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step116276 : Forces 14 118 13 [1,7,10,0,5,9,11,0,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116277 : Forces 14 118 13 [1,7,10,12,5,9,11,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step151773 : Forces 14 118 14 [1,7,10,0,5,9,11,12,0,3,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151774 : Forces 14 118 14 [1,7,10,13,5,9,11,12,0,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step151775 : Forces 14 118 14 [1,7,10,0,5,9,11,12,13,3,0,4,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step151776 : Forces 14 118 14 [1,7,10,0,5,9,11,12,0,3,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step116278 : Forces 14 118 13 [1,7,10,0,5,9,11,12,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step151773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151775⟩, True.intro⟩, step151776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116279 : Forces 14 118 13 [1,7,10,0,5,9,11,0,12,3,0,4,2] [] Required := by
  refine priced 100 [(1,p 0x1b356a1ab49b2d0714830a41478c41852082902),(8,p 0x1b356a1ab497290712830841478c41852082902),(1,p 0x6cd5a85ad254841c2108)] ?_
  decide +kernel

theorem step116280 : Forces 14 118 13 [1,7,10,0,5,9,11,0,0,3,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69807 : Forces 14 118 12 [1,7,10,0,5,9,11,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116278⟩, step116279⟩, True.intro⟩, step116280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116281 : Forces 14 118 13 [1,7,10,0,5,9,0,11,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116282 : Forces 14 118 13 [1,7,10,12,5,9,0,11,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step151777 : Forces 14 118 14 [1,7,10,0,5,9,12,11,0,3,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151778 : Forces 14 118 14 [1,7,10,13,5,9,12,11,0,3,0,4,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step151779 : Forces 14 118 14 [1,7,10,0,5,9,12,11,13,3,0,4,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab48d5a078c41862083102),(454,p 0x1b356a1ab48b5a068a41852082902)] ?_
  decide +kernel

theorem step151780 : Forces 14 118 14 [1,7,10,0,5,9,12,11,0,3,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step116283 : Forces 14 118 13 [1,7,10,0,5,9,12,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step151777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151779⟩, True.intro⟩, step151780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116284 : Forces 14 118 13 [1,7,10,0,5,9,0,11,12,3,0,4,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab48d5a0a94730939478c41862083102),(454,p 0x1b356a1ab48b5a0a90730839468a41852082902),(909,p 0x39ce)] ?_
  decide +kernel

theorem step116285 : Forces 14 118 13 [1,7,10,0,5,9,0,11,0,3,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69808 : Forces 14 118 12 [1,7,10,0,5,9,0,11,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116282⟩, True.intro⟩, True.intro⟩, step116283⟩, True.intro⟩, step116284⟩, True.intro⟩, step116285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69809 : Forces 14 118 12 [1,7,10,0,5,9,0,0,11,3,0,4,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step69810 : Forces 14 118 12 [1,7,10,0,5,9,0,0,0,3,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36795 : Forces 14 118 11 [1,7,10,0,5,9,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69806⟩, True.intro⟩, True.intro⟩, step69807⟩, step69808⟩, step69809⟩, True.intro⟩, step69810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36796 : Forces 14 118 11 [1,7,0,10,5,9,0,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8daea92730839439c834518828c2),(370,p 0x6cd5a8baa890730839439c82c418820c2)] ?_
  decide +kernel

theorem step36797 : Forces 14 118 11 [1,7,0,0,5,9,10,0,0,3,0,4,2] [] Required := by
  refine priced 9999 [(104,p 0x6cd5a8db6520e29061482913c618830c2),(625,p 0x6cd5a8daa520e250610828f34518828c2),(521,p 0x366ad4555210710830b24318818c2),(104,p 0x842018c6)] ?_
  decide +kernel

theorem step69811 : Forces 14 118 12 [1,7,0,0,5,9,0,10,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step116286 : Forces 14 118 13 [1,7,11,0,5,9,0,10,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116287 : Forces 14 118 13 [1,7,11,12,5,9,0,10,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step151781 : Forces 14 118 14 [1,7,11,0,5,9,12,10,0,3,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151782 : Forces 14 118 14 [1,7,11,13,5,9,12,10,0,3,0,4,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step151783 : Forces 14 118 14 [1,7,11,0,5,9,12,10,13,3,0,4,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step151784 : Forces 14 118 14 [1,7,11,0,5,9,12,10,0,3,13,4,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step116288 : Forces 14 118 13 [1,7,11,0,5,9,12,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step151781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151783⟩, True.intro⟩, step151784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116289 : Forces 14 118 13 [1,7,11,0,5,9,0,10,12,3,0,4,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab48d5a0a94730939478c41862083102),(454,p 0x1b356a1ab48b5a0a90730839468a41852082902),(909,p 0x39ce)] ?_
  decide +kernel

theorem step116290 : Forces 14 118 13 [1,7,11,0,5,9,0,10,0,3,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step69812 : Forces 14 118 12 [1,7,11,0,5,9,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116287⟩, True.intro⟩, True.intro⟩, step116288⟩, True.intro⟩, step116289⟩, True.intro⟩, step116290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69813 : Forces 14 118 12 [1,7,0,11,5,9,0,10,0,3,0,4,2] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cc4a0a94730839441c834618830c2),(555,p 0x1b356a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step69814 : Forces 14 118 12 [1,7,0,0,5,9,11,10,0,3,0,4,2] [] Required := by
  refine priced 9999 [(351,p 0x366ad46cd4a0524e29261492913c618830c2),(175,p 0xd9ab51b292814938f34518828c2),(702,p 0x6cd5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step69815 : Forces 14 118 12 [1,7,0,0,5,9,0,10,11,3,0,4,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step69816 : Forces 14 118 12 [1,7,0,0,5,9,0,10,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step36798 : Forces 14 118 11 [1,7,0,0,5,9,0,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69812⟩, step69813⟩, True.intro⟩, True.intro⟩, step69814⟩, True.intro⟩, step69815⟩, True.intro⟩, step69816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36799 : Forces 14 118 11 [1,7,0,0,5,9,0,0,10,3,0,4,2] [] Required := by
  refine priced 10000 [(182,p 0x6cd5a86ad26d528e612728f34618830c2),(363,p 0x6cd5a86ad25d528e610728f34518828c2),(182,p 0x6cd5a86ad25d524e610728f34518828c2),(182,p 0x6cd5a86ad255520e60e728d2c418820c2),(364,p 0x172d6a2278e73091c318818c2)] ?_
  decide +kernel

theorem step36800 : Forces 14 118 11 [1,7,0,0,5,9,0,0,0,3,10,4,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step19461 : Forces 14 118 10 [1,7,0,0,5,9,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36795⟩, step36796⟩, True.intro⟩, True.intro⟩, step36797⟩, step36798⟩, step36799⟩, True.intro⟩, step36800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36801 : Forces 14 118 11 [1,7,0,0,5,0,9,0,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step69817 : Forces 14 118 12 [1,7,10,0,5,0,9,0,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step69818 : Forces 14 118 12 [1,7,10,11,5,0,9,0,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step116291 : Forces 14 118 13 [1,7,10,0,5,11,9,0,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116292 : Forces 14 118 13 [1,7,10,12,5,11,9,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step151785 : Forces 14 118 14 [1,7,10,0,5,11,9,12,0,3,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151786 : Forces 14 118 14 [1,7,10,13,5,11,9,12,0,3,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step151787 : Forces 14 118 14 [1,7,10,0,5,11,9,12,13,3,0,4,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step151788 : Forces 14 118 14 [1,7,10,0,5,11,9,12,0,3,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step116293 : Forces 14 118 13 [1,7,10,0,5,11,9,12,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step151785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151787⟩, True.intro⟩, step151788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116294 : Forces 14 118 13 [1,7,10,0,5,11,9,0,12,3,0,4,2] [] Required := by
  refine priced 100 [(1,p 0x1b356a1ab49b2d0714830a41478c41852082902),(8,p 0x1b356a1ab497290712830841478c41852082902),(1,p 0x6cd5a85ad254841c2108)] ?_
  decide +kernel

theorem step116295 : Forces 14 118 13 [1,7,10,0,5,11,9,0,0,3,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69819 : Forces 14 118 12 [1,7,10,0,5,11,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116293⟩, step116294⟩, True.intro⟩, step116295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69820 : Forces 14 118 12 [1,7,10,0,5,0,9,11,0,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step69821 : Forces 14 118 12 [1,7,10,0,5,0,9,0,11,3,0,4,2] [] Required := by
  refine priced 10002 [(114,p 0x366ad435692e520e54931478c41852082902),(568,p 0x366ad435692e520e4c831478c41852082902),(113,p 0x366ad435692e520e4c831478a41852082902),(228,p 0x366ad435692a520e4c731458a41842082102)] ?_
  decide +kernel

theorem step69822 : Forces 14 118 12 [1,7,10,0,5,0,9,0,0,3,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36802 : Forces 14 118 11 [1,7,10,0,5,0,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69818⟩, True.intro⟩, step69819⟩, True.intro⟩, step69820⟩, step69821⟩, True.intro⟩, step69822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36803 : Forces 14 118 11 [1,7,0,10,5,0,9,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(645,p 0x6cd5a8dae520e4c8314398834518828c2),(323,p 0x6cd5a8caa520e44831439882c518828c2),(161,p 0x366ad455121071e398a24318818c2)] ?_
  decide +kernel

theorem step69823 : Forces 14 118 12 [1,7,0,0,5,10,9,0,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step69824 : Forces 14 118 12 [1,7,11,0,5,10,9,0,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step69825 : Forces 14 118 12 [1,7,0,11,5,10,9,0,0,3,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x1b356a36a948388418420a2c518828c2),(1,p 0x1b356a32a948388418420a2c518828c2),(1,p 0x1b356a32a948388418420a2c418820c2)] ?_
  decide +kernel

theorem step69826 : Forces 14 118 12 [1,7,0,0,5,10,9,11,0,3,0,4,2] [] Required := by
  refine priced 10005 [(83,p 0x366ad46cd4a05a4e29261492913c618830c2),(661,p 0x1b356a365250292712930f34518828c2),(496,p 0x6cd5a8a94940b24318818c2)] ?_
  decide +kernel

theorem step69827 : Forces 14 118 12 [1,7,0,0,5,10,9,0,11,3,0,4,2] [] Required := by
  refine priced 10002 [(426,p 0x366ad435692e520e290610828f2c518828c2),(425,p 0x366ad435692a520e250610828f2c518828c2),(213,p 0x1b356a1ab495290710830d2c418820c2)] ?_
  decide +kernel

theorem step69828 : Forces 14 118 12 [1,7,0,0,5,10,9,0,0,3,11,4,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step36804 : Forces 14 118 11 [1,7,0,0,5,10,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69824⟩, step69825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69826⟩, step69827⟩, True.intro⟩, step69828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69829 : Forces 14 118 12 [1,7,0,0,5,0,9,10,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step69830 : Forces 14 118 12 [1,7,11,0,5,0,9,10,0,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step69831 : Forces 14 118 12 [1,7,0,11,5,0,9,10,0,3,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0x366ad46cb4a0524e448314398834518828c2),(541,p 0x366ad46cb4a0524e44831439882c518828c2),(270,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step116296 : Forces 14 118 13 [1,7,0,0,5,11,9,10,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116297 : Forces 14 118 13 [1,7,12,0,5,11,9,10,0,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step116298 : Forces 14 118 13 [1,7,0,12,5,11,9,10,0,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step116299 : Forces 14 118 13 [1,7,0,0,5,11,9,10,12,3,0,4,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step116300 : Forces 14 118 13 [1,7,0,0,5,11,9,10,0,3,12,4,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step69832 : Forces 14 118 12 [1,7,0,0,5,11,9,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116297⟩, step116298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116299⟩, True.intro⟩, step116300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69833 : Forces 14 118 12 [1,7,0,0,5,0,9,10,11,3,0,4,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad435691ab40b59ca94628f34518828c2),(465,p 0x1b356a1ab48b5a0990628f34518828c2),(232,p 0x1b356a1ab48b5a0990628f2c518828c2),(233,p 0x631818c6)] ?_
  decide +kernel

theorem step69834 : Forces 14 118 12 [1,7,0,0,5,0,9,10,0,3,11,4,2] [] Required := by
  refine priced 10001 [(811,p 0xd96940a49c990628f34518828c2),(270,p 0x5494a078c628b24318818c2),(270,p 0x94a478c62891c318818c2)] ?_
  decide +kernel

theorem step36805 : Forces 14 118 11 [1,7,0,0,5,0,9,10,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69830⟩, step69831⟩, True.intro⟩, step69832⟩, True.intro⟩, True.intro⟩, step69833⟩, True.intro⟩, step69834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36806 : Forces 14 118 11 [1,7,0,0,5,0,9,0,10,3,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad25ca41c990628f34518828c2),(1,p 0x6cd5a86ad25ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step36807 : Forces 14 118 11 [1,7,0,0,5,0,9,0,0,3,10,4,2] [] Required := by
  refine priced 9999 [(882,p 0x1b5ca41c890628f2c518828c2),(294,p 0x154c841c78c628b24318818c2),(295,p 0x1344841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19462 : Forces 14 118 10 [1,7,0,0,5,0,9,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36802⟩, step36803⟩, True.intro⟩, step36804⟩, True.intro⟩, step36805⟩, step36806⟩, True.intro⟩, step36807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36808 : Forces 14 118 11 [1,7,0,0,5,0,0,9,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step69835 : Forces 14 118 12 [1,7,10,0,5,0,0,9,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step69836 : Forces 14 118 12 [1,7,10,11,5,0,0,9,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step116301 : Forces 14 118 13 [1,7,10,0,5,11,0,9,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116302 : Forces 14 118 13 [1,7,10,12,5,11,0,9,0,3,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step151789 : Forces 14 118 14 [1,7,10,0,5,11,12,9,0,3,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151790 : Forces 14 118 14 [1,7,10,13,5,11,12,9,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step151791 : Forces 14 118 14 [1,7,10,0,5,11,12,9,13,3,0,4,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step151792 : Forces 14 118 14 [1,7,10,0,5,11,12,9,0,3,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step116303 : Forces 14 118 13 [1,7,10,0,5,11,12,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step151789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151791⟩, True.intro⟩, step151792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116304 : Forces 14 118 13 [1,7,10,0,5,11,0,9,12,3,0,4,2] [] Required := by
  refine priced 10001 [(455,p 0x1b356a1ab48d5a0a94730939478c41862083102),(454,p 0x1b356a1ab48b5a0a90730839468a41852082902),(909,p 0x39ce)] ?_
  decide +kernel

theorem step116305 : Forces 14 118 13 [1,7,10,0,5,11,0,9,0,3,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69837 : Forces 14 118 12 [1,7,10,0,5,11,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116302⟩, True.intro⟩, True.intro⟩, step116303⟩, True.intro⟩, step116304⟩, True.intro⟩, step116305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69838 : Forces 14 118 12 [1,7,10,0,5,0,11,9,0,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step69839 : Forces 14 118 12 [1,7,10,0,5,0,0,9,11,3,0,4,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad435691ab41754a31478c41852082902),(465,p 0x366ad4356916b4154c831478c41852082902),(232,p 0x366ad4356916b4154c831468c41852082902)] ?_
  decide +kernel

theorem step69840 : Forces 14 118 12 [1,7,10,0,5,0,0,9,0,3,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36809 : Forces 14 118 11 [1,7,10,0,5,0,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69836⟩, True.intro⟩, step69837⟩, step69838⟩, True.intro⟩, step69839⟩, True.intro⟩, step69840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36810 : Forces 14 118 11 [1,7,0,10,5,0,0,9,0,3,0,4,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a8d96941544831439882c518828c2),(370,p 0x6cd5a8b94941544831439882c518828c2)] ?_
  decide +kernel

theorem step69841 : Forces 14 118 12 [1,7,0,0,5,10,0,9,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step116306 : Forces 14 118 13 [1,7,11,0,5,10,0,9,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116307 : Forces 14 118 13 [1,7,11,12,5,10,0,9,0,3,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step151793 : Forces 14 118 14 [1,7,11,0,5,10,12,9,0,3,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151794 : Forces 14 118 14 [1,7,11,13,5,10,12,9,0,3,0,4,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step151795 : Forces 14 118 14 [1,7,11,0,5,10,12,9,13,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step151796 : Forces 14 118 14 [1,7,11,0,5,10,12,9,0,3,13,4,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step116308 : Forces 14 118 13 [1,7,11,0,5,10,12,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step151793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151795⟩, True.intro⟩, step151796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116309 : Forces 14 118 13 [1,7,11,0,5,10,0,9,12,3,0,4,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step116310 : Forces 14 118 13 [1,7,11,0,5,10,0,9,0,3,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step69842 : Forces 14 118 12 [1,7,11,0,5,10,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116307⟩, True.intro⟩, True.intro⟩, step116308⟩, True.intro⟩, step116309⟩, True.intro⟩, step116310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69843 : Forces 14 118 12 [1,7,0,11,5,10,0,9,0,3,0,4,2] [] Required := by
  refine priced 10003 [(556,p 0x366ad46cc4a0a94730839441c834618830c2),(555,p 0x1b356a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step116311 : Forces 14 118 13 [1,7,0,0,5,10,11,9,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116312 : Forces 14 118 13 [1,7,12,0,5,10,11,9,0,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step116313 : Forces 14 118 13 [1,7,0,12,5,10,11,9,0,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step116314 : Forces 14 118 13 [1,7,0,0,5,10,11,9,12,3,0,4,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step116315 : Forces 14 118 13 [1,7,0,0,5,10,11,9,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step69844 : Forces 14 118 12 [1,7,0,0,5,10,11,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116312⟩, step116313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116314⟩, True.intro⟩, step116315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69845 : Forces 14 118 12 [1,7,0,0,5,10,0,9,11,3,0,4,2] [] Required := by
  refine priced 10003 [(337,p 0x366ad435691ab41728e614728f34618830c2),(450,p 0x366ad4356916b41524e610728f34518828c2),(112,p 0x366ad4356916b41520e60e728d24418820c2)] ?_
  decide +kernel

theorem step69846 : Forces 14 118 12 [1,7,0,0,5,10,0,9,0,3,11,4,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step36811 : Forces 14 118 11 [1,7,0,0,5,10,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69842⟩, step69843⟩, True.intro⟩, True.intro⟩, step69844⟩, True.intro⟩, step69845⟩, True.intro⟩, step69846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69847 : Forces 14 118 12 [1,7,0,0,5,0,10,9,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step69848 : Forces 14 118 12 [1,7,11,0,5,0,10,9,0,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step69849 : Forces 14 118 12 [1,7,0,11,5,0,10,9,0,3,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0x366ad46cb4a0524e448314398834518828c2),(541,p 0x366ad46cb4a0524e44831439882c518828c2),(270,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step116316 : Forces 14 118 13 [1,7,0,0,5,11,10,9,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step116317 : Forces 14 118 13 [1,7,12,0,5,11,10,9,0,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step116318 : Forces 14 118 13 [1,7,0,12,5,11,10,9,0,3,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step116319 : Forces 14 118 13 [1,7,0,0,5,11,10,9,12,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step116320 : Forces 14 118 13 [1,7,0,0,5,11,10,9,0,3,12,4,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step69850 : Forces 14 118 12 [1,7,0,0,5,11,10,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116317⟩, step116318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116319⟩, True.intro⟩, step116320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69851 : Forces 14 118 12 [1,7,0,0,5,0,10,9,11,3,0,4,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad435691ab40b59ca94628f34518828c2),(465,p 0x1b356a1ab48b5a0990628f34518828c2),(232,p 0x1b356a1ab48b5a0990628f2c518828c2),(233,p 0x631818c6)] ?_
  decide +kernel

theorem step69852 : Forces 14 118 12 [1,7,0,0,5,0,10,9,0,3,11,4,2] [] Required := by
  refine priced 10001 [(811,p 0xd96940a49c990628f34518828c2),(270,p 0x5494a078c628b24318818c2),(270,p 0x94a478c62891c318818c2)] ?_
  decide +kernel

theorem step36812 : Forces 14 118 11 [1,7,0,0,5,0,10,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69848⟩, step69849⟩, True.intro⟩, step69850⟩, True.intro⟩, True.intro⟩, step69851⟩, True.intro⟩, step69852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36813 : Forces 14 118 11 [1,7,0,0,5,0,0,9,10,3,0,4,2] [] Required := by
  refine priced 9999 [(227,p 0x6cd5a86ad235682ea94628f34518828c2),(682,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step36814 : Forces 14 118 11 [1,7,0,0,5,0,0,9,0,3,10,4,2] [] Required := by
  refine priced 10001 [(513,p 0x1b35282a990629134518828c2),(256,p 0x15292826890628d2c418820c2),(513,p 0x1325282278c628b1c318818c2),(513,p 0x1325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step19463 : Forces 14 118 10 [1,7,0,0,5,0,0,9,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36809⟩, step36810⟩, True.intro⟩, step36811⟩, step36812⟩, True.intro⟩, step36813⟩, True.intro⟩, step36814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19464 : Forces 14 118 10 [1,7,0,0,5,0,0,0,9,3,0,4,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a4baa990628f34518828c2),(1,p 0xd9ab50d5a4baa990628d2c518828c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step19465 : Forces 14 118 10 [1,7,0,0,5,0,0,0,0,3,9,4,2] [] Required := by
  refine priced 10001 [(517,p 0x36baa990628f34518828c2),(62,p 0x2eaa6890628f2c518828c2),(27,p 0x2eaa688e628d2c518828c2),(418,p 0x2eaa688e628d24418820c2),(27,p 0x2e9a678e628d24418820c2),(10,p 0x269a278c628d1c318818c2),(99,p 0x269a278c628b1c318818c2),(275,p 0x269a278c62891c318818c2),(10,p 0x269a268c62891c318818c2),(79,p 0x134d134631448e18c4),(10,p 0x4d144631848e18c4),(179,p 0x4d13c63182108)] ?_
  decide +kernel

theorem step10328 : Forces 14 118 9 [1,7,0,0,5,0,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step19458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19459⟩, step19460⟩, True.intro⟩, step19461⟩, step19462⟩, step19463⟩, step19464⟩, True.intro⟩, step19465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4429 : Forces 14 118 8 [1,7,0,0,5,0,0,0,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step10328
  decide +kernel

theorem step4430 : Forces 14 118 8 [1,0,7,0,5,0,0,0,0,3,0,4,2] [] Required := by
  refine priced 10004 [(122,p 0x1b356a36baaa90628f1883162882),(61,p 0x1b356a36baaa90628d1883162882),(122,p 0x1b356a36baa990628d1883162882),(610,p 0x1b356a36aaa890628d1883162882),(244,p 0x1b356a2aaa288e628b10830e1882),(670,p 0x44f18c60a1082),(183,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step4431 : Forces 14 118 8 [1,0,0,7,5,0,0,0,0,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa99062873106962882),(1,p 0x1b356a2aaa688e62863104922082)] ?_
  decide +kernel

theorem step4432 : Forces 14 118 8 [1,0,0,0,5,7,0,0,0,3,0,4,2] [] Required := by
  refine priced 10001 [(428,p 0x1b356a36daa51cc24e52279a3082),(61,p 0x1b356a36baa51cc24e51e79a3082),(31,p 0x1b356a36aaa49cc20e51e69a3082),(245,p 0x1b356a32aa241cc1ce51a48e1882),(336,p 0x1b356a2a9a241cc1ce51a48e1882),(948,p 0x38a1082)] ?_
  decide +kernel

theorem step4433 : Forces 14 118 8 [1,0,0,0,5,0,7,0,0,3,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x1b356a36b94839320c51e6962882),(278,p 0x1b356a2a99083911cc51648e1882),(278,p 0x10840631838a1082),(278,p 0x842038a1082)] ?_
  decide +kernel

theorem step4434 : Forces 14 118 8 [1,0,0,0,5,0,0,7,0,3,0,4,2] [] Required := by
  refine priced 10000 [(769,p 0x1b356a365a5055320c51e6962882),(385,p 0x1b356a2a52504511cc51658e1882),(384,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step4435 : Forces 14 118 8 [1,0,0,0,5,0,0,0,7,3,0,4,2] [] Required := by
  refine priced 5002 [(435,p 0x1b356a1ab49755320c51e6962882),(217,p 0x1ab59344f18c51238e1882)] ?_
  decide +kernel

theorem step4436 : Forces 14 118 8 [1,0,0,0,5,0,0,0,0,3,7,4,2] [] Required := by
  refine priced 58 [(4,p 0x6d755320c51e6962882),(2,p 0x5554d11cc51a4922082),(2,p 0x4d344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2016 : Forces 14 118 7 [1,0,0,0,5,0,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step4428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4429⟩, step4430⟩, step4431⟩, True.intro⟩, step4432⟩, step4433⟩, step4434⟩, step4435⟩, True.intro⟩, step4436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1126 : Forces 14 118 6 [1,0,0,0,5,0,0,0,0,3,0,4,2] [] Required := by
  refine advance 11 13 ?_ step2016
  decide +kernel

end Pure14L118
