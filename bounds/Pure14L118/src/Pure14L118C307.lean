import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29623 : Forces 14 118 11 [1,3,0,0,0,9,0,5,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29624 : Forces 14 118 11 [1,3,10,0,0,9,0,5,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step54724 : Forces 14 118 12 [1,3,0,10,0,9,0,5,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step54725 : Forces 14 118 12 [1,3,11,10,0,9,0,5,7,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x6d7294914a41320e61a3148),(1,p 0x5ca528294a)] ?_
  decide +kernel

theorem step54726 : Forces 14 118 12 [1,3,0,10,11,9,0,5,7,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step137125 : Forces 14 118 14 [1,3,0,10,0,9,11,5,7,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step137126 : Forces 14 118 14 [1,3,13,10,0,9,11,5,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step137127 : Forces 14 118 14 [1,3,0,10,13,9,11,5,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step137128 : Forces 14 118 14 [1,3,0,10,0,9,11,5,7,13,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step163267 : Forces 14 118 15 [1,3,0,10,0,9,11,5,7,0,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163268 : Forces 14 118 15 [1,3,14,10,0,9,11,5,7,0,13,6,2] [] Required := by
  refine priced 8 [(1,p 0x36529229481e3148),(1,p 0x1529491a2948)] ?_
  decide +kernel

theorem step163269 : Forces 14 118 15 [1,3,0,10,14,9,11,5,7,0,13,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step163270 : Forces 14 118 15 [1,3,0,10,0,9,11,5,7,14,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step137129 : Forces 14 118 14 [1,3,0,10,0,9,11,5,7,0,13,6,2] [] Required := by
  refine splitGap ?_ step163267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163268⟩, True.intro⟩, step163269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94656 : Forces 14 118 13 [1,3,0,10,0,9,11,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step137125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137126⟩, True.intro⟩, step137127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137128⟩, step137129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54727 : Forces 14 118 12 [1,3,0,10,0,9,11,5,7,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step94656
  decide +kernel

theorem step54728 : Forces 14 118 12 [1,3,0,10,0,9,0,5,7,11,0,6,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad435691ab41528e626414834618830c2),(139,p 0x366ad435691ab41528e622394834618830c2),(277,p 0x1b356a16b49324e61a314824418820c2),(278,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step137130 : Forces 14 118 14 [1,3,0,10,0,9,0,5,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137131 : Forces 14 118 14 [1,3,13,10,0,9,0,5,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step163271 : Forces 14 118 15 [1,3,0,10,13,9,0,5,7,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163272 : Forces 14 118 15 [1,3,14,10,13,9,0,5,7,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163273 : Forces 14 118 15 [1,3,0,10,13,9,14,5,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step163274 : Forces 14 118 15 [1,3,0,10,13,9,0,5,7,14,11,6,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step137132 : Forces 14 118 14 [1,3,0,10,13,9,0,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step163271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163273⟩, True.intro⟩, True.intro⟩, step163274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163275 : Forces 14 118 15 [1,3,0,10,0,9,13,5,7,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163276 : Forces 14 118 15 [1,3,14,10,0,9,13,5,7,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174741 : Forces 14 118 16 [1,3,0,10,14,9,13,5,7,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174742 : Forces 14 118 16 [1,3,15,10,14,9,13,5,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174743 : Forces 14 118 16 [1,3,0,10,14,9,13,5,7,15,11,6,2] [] Required := by
  refine collision 5 9 9 13 34 ?_
  decide +kernel

theorem step163277 : Forces 14 118 15 [1,3,0,10,14,9,13,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step174741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163278 : Forces 14 118 15 [1,3,0,10,0,9,13,5,7,14,11,6,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step137133 : Forces 14 118 14 [1,3,0,10,0,9,13,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step163275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163276⟩, True.intro⟩, step163277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137134 : Forces 14 118 14 [1,3,0,10,0,9,0,5,7,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step94657 : Forces 14 118 13 [1,3,0,10,0,9,0,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step137130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137131⟩, True.intro⟩, step137132⟩, True.intro⟩, step137133⟩, True.intro⟩, True.intro⟩, step137134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54729 : Forces 14 118 12 [1,3,0,10,0,9,0,5,7,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step94657
  decide +kernel

theorem step29625 : Forces 14 118 11 [1,3,0,10,0,9,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step54724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54725⟩, True.intro⟩, step54726⟩, True.intro⟩, step54727⟩, True.intro⟩, True.intro⟩, step54728⟩, step54729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54730 : Forces 14 118 12 [1,3,0,0,10,9,0,5,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step54731 : Forces 14 118 12 [1,3,11,0,10,9,0,5,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step54732 : Forces 14 118 12 [1,3,0,11,10,9,0,5,7,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step54733 : Forces 14 118 12 [1,3,0,0,10,9,11,5,7,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step54734 : Forces 14 118 12 [1,3,0,0,10,9,0,5,7,11,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step54735 : Forces 14 118 12 [1,3,0,0,10,9,0,5,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step29626 : Forces 14 118 11 [1,3,0,0,10,9,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step54730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54731⟩, step54732⟩, True.intro⟩, True.intro⟩, step54733⟩, True.intro⟩, True.intro⟩, step54734⟩, step54735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29627 : Forces 14 118 11 [1,3,0,0,0,9,10,5,7,0,0,6,2] [] Required := by
  refine priced 10004 [(417,p 0x6db35491aa40b51c528c4d134518828c2),(139,p 0x1b6cb52452903cd24418820c2),(277,p 0x1b5ca52452903cd24418820c2),(834,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step29628 : Forces 14 118 11 [1,3,0,0,0,9,0,5,7,10,0,6,2] [] Required := by
  refine priced 50 [(2,p 0x6cd5a86ad235682a51cc4cf34618830c2),(1,p 0x6cd5a86ad235682a51cc44d34618830c2),(2,p 0x366ad42d692a49cc3cd24418820c2)] ?_
  decide +kernel

theorem step54736 : Forces 14 118 12 [1,3,0,0,0,9,0,5,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step54737 : Forces 14 118 12 [1,3,11,0,0,9,0,5,7,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a52921ce7162108),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step137135 : Forces 14 118 14 [1,3,0,11,0,9,0,5,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137136 : Forces 14 118 14 [1,3,13,11,0,9,0,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step163279 : Forces 14 118 15 [1,3,0,11,13,9,0,5,7,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163280 : Forces 14 118 15 [1,3,14,11,13,9,0,5,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174744 : Forces 14 118 16 [1,3,0,11,13,9,14,5,7,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174745 : Forces 14 118 16 [1,3,15,11,13,9,14,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174746 : Forces 14 118 16 [1,3,0,11,13,9,14,5,7,15,10,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step163281 : Forces 14 118 15 [1,3,0,11,13,9,14,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step174744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163282 : Forces 14 118 15 [1,3,0,11,13,9,0,5,7,14,10,6,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step137137 : Forces 14 118 14 [1,3,0,11,13,9,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step163279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163281⟩, True.intro⟩, True.intro⟩, step163282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137138 : Forces 14 118 14 [1,3,0,11,0,9,13,5,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step137139 : Forces 14 118 14 [1,3,0,11,0,9,0,5,7,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step94658 : Forces 14 118 13 [1,3,0,11,0,9,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step137135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137136⟩, True.intro⟩, step137137⟩, True.intro⟩, step137138⟩, True.intro⟩, True.intro⟩, step137139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54738 : Forces 14 118 12 [1,3,0,11,0,9,0,5,7,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step94658
  decide +kernel

theorem step137140 : Forces 14 118 14 [1,3,0,0,11,9,0,5,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step137141 : Forces 14 118 14 [1,3,13,0,11,9,0,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step163283 : Forces 14 118 15 [1,3,0,13,11,9,0,5,7,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163284 : Forces 14 118 15 [1,3,14,13,11,9,0,5,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174747 : Forces 14 118 16 [1,3,0,13,11,9,14,5,7,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174748 : Forces 14 118 16 [1,3,15,13,11,9,14,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174749 : Forces 14 118 16 [1,3,0,13,11,9,14,5,7,15,10,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step163285 : Forces 14 118 15 [1,3,0,13,11,9,14,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step174747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163286 : Forces 14 118 15 [1,3,0,13,11,9,0,5,7,14,10,6,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step137142 : Forces 14 118 14 [1,3,0,13,11,9,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step163283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163285⟩, True.intro⟩, True.intro⟩, step163286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137143 : Forces 14 118 14 [1,3,0,0,11,9,13,5,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step137144 : Forces 14 118 14 [1,3,0,0,11,9,0,5,7,13,10,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step94659 : Forces 14 118 13 [1,3,0,0,11,9,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step137140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137141⟩, step137142⟩, True.intro⟩, True.intro⟩, step137143⟩, True.intro⟩, True.intro⟩, step137144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54739 : Forces 14 118 12 [1,3,0,0,11,9,0,5,7,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step94659
  decide +kernel

theorem step54740 : Forces 14 118 12 [1,3,0,0,0,9,11,5,7,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step54741 : Forces 14 118 12 [1,3,0,0,0,9,0,5,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step29629 : Forces 14 118 11 [1,3,0,0,0,9,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step54736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54737⟩, step54738⟩, step54739⟩, True.intro⟩, step54740⟩, True.intro⟩, True.intro⟩, step54741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15930 : Forces 14 118 10 [1,3,0,0,0,9,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step29623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29624⟩, step29625⟩, step29626⟩, True.intro⟩, step29627⟩, True.intro⟩, True.intro⟩, step29628⟩, step29629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29630 : Forces 14 118 11 [1,3,0,0,0,0,9,5,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step29631 : Forces 14 118 11 [1,3,10,0,0,0,9,5,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step54742 : Forces 14 118 12 [1,3,0,10,0,0,9,5,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step54743 : Forces 14 118 12 [1,3,11,10,0,0,9,5,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step54744 : Forces 14 118 12 [1,3,0,10,11,0,9,5,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step54745 : Forces 14 118 12 [1,3,0,10,0,11,9,5,7,0,0,6,2] [] Required := by
  refine priced 10002 [(321,p 0x36d9aa48d5205a8e294626494834618830c2),(121,p 0x36d9aa48d5205a8e29462641482c518828c2),(843,p 0xdae529229481a294824418820c2),(884,p 0xb5ac294a)] ?_
  decide +kernel

theorem step54746 : Forces 14 118 12 [1,3,0,10,0,0,9,5,7,11,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step137145 : Forces 14 118 14 [1,3,0,10,0,0,9,5,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step137146 : Forces 14 118 14 [1,3,13,10,0,0,9,5,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step137147 : Forces 14 118 14 [1,3,0,10,13,0,9,5,7,0,11,6,2] [] Required := by
  refine priced 33 [(2,p 0xd9aa48d5205a8e4c931439882c518828c2),(5,p 0xa528318c1c318818c2),(8,p 0x318c)] ?_
  decide +kernel

theorem step137148 : Forces 14 118 14 [1,3,0,10,0,13,9,5,7,0,11,6,2] [] Required := by
  refine priced 9997 [(571,p 0xd9aa48d5205a8e294626414834518828c2),(1429,p 0xa528294a1c318818c2),(1143,p 0x294a)] ?_
  decide +kernel

theorem step137149 : Forces 14 118 14 [1,3,0,10,0,0,9,5,7,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step94660 : Forces 14 118 13 [1,3,0,10,0,0,9,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step137145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137146⟩, True.intro⟩, step137147⟩, step137148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54747 : Forces 14 118 12 [1,3,0,10,0,0,9,5,7,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step94660
  decide +kernel

theorem step29632 : Forces 14 118 11 [1,3,0,10,0,0,9,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step54742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54743⟩, True.intro⟩, step54744⟩, step54745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54746⟩, step54747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54748 : Forces 14 118 12 [1,3,0,0,10,0,9,5,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step54749 : Forces 14 118 12 [1,3,11,0,10,0,9,5,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step54750 : Forces 14 118 12 [1,3,0,11,10,0,9,5,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step54751 : Forces 14 118 12 [1,3,0,0,10,11,9,5,7,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step54752 : Forces 14 118 12 [1,3,0,0,10,0,9,5,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a18b48b5a0992628d2c518828c2)] ?_
  decide +kernel

theorem step54753 : Forces 14 118 12 [1,3,0,0,10,0,9,5,7,0,11,6,2] [] Required := by
  refine priced 4998 [(222,p 0x1b35491aa40b51c992628f2c518828c2),(889,p 0x54a52478c628b1c318818c2),(111,p 0x294a0c630b1c318818c2),(778,p 0x2108)] ?_
  decide +kernel

theorem step29633 : Forces 14 118 11 [1,3,0,0,10,0,9,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step54748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54749⟩, step54750⟩, True.intro⟩, step54751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54752⟩, step54753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29634 : Forces 14 118 11 [1,3,0,0,0,10,9,5,7,0,0,6,2] [] Required := by
  refine priced 10004 [(417,p 0x6db35491aa40b51c528c4d134518828c2),(139,p 0x1b6cb52452903cd24418820c2),(277,p 0x1b5ca52452903cd24418820c2),(834,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step29635 : Forces 14 118 11 [1,3,0,0,0,0,9,5,7,10,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step29636 : Forces 14 118 11 [1,3,0,0,0,0,9,5,7,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a59218c6)] ?_
  decide +kernel

theorem step15931 : Forces 14 118 10 [1,3,0,0,0,0,9,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step29630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29631⟩, step29632⟩, step29633⟩, step29634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29635⟩, step29636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15932 : Forces 14 118 10 [1,3,0,0,0,0,0,5,7,9,0,6,2] [] Required := by
  refine priced 25 [(1,p 0xd9ab50d5a46ad05d54cf34618830c2),(1,p 0xd9ab50d5a46ad055544d34518828c2),(1,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step29637 : Forces 14 118 11 [1,3,0,0,0,0,0,5,7,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5245a9055344f34518828c2),(2,p 0x6ca52452904d13cd24418820c2),(2,p 0x529444f3491c318818c2)] ?_
  decide +kernel

theorem step29638 : Forces 14 118 11 [1,3,10,0,0,0,0,5,7,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step54754 : Forces 14 118 12 [1,3,0,10,0,0,0,5,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step54755 : Forces 14 118 12 [1,3,11,10,0,0,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step137150 : Forces 14 118 14 [1,3,0,10,11,0,0,5,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step137151 : Forces 14 118 14 [1,3,13,10,11,0,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163287 : Forces 14 118 15 [1,3,0,10,11,13,0,5,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163288 : Forces 14 118 15 [1,3,14,10,11,13,0,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181373 : Forces 14 118 17 [1,3,0,10,11,13,14,5,7,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181374 : Forces 14 118 17 [1,3,16,10,11,13,14,5,7,0,9,6,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step181375 : Forces 14 118 17 [1,3,0,10,11,13,14,5,7,16,9,6,2] [] Required := by
  refine collision 4 7 8 12 38 ?_
  decide +kernel

theorem step174750 : Forces 14 118 16 [1,3,0,10,11,13,14,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step181373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163289 : Forces 14 118 15 [1,3,0,10,11,13,14,5,7,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step174750
  decide +kernel

theorem step163290 : Forces 14 118 15 [1,3,0,10,11,13,0,5,7,14,9,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step137152 : Forces 14 118 14 [1,3,0,10,11,13,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step163287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163289⟩, True.intro⟩, True.intro⟩, step163290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163291 : Forces 14 118 15 [1,3,0,10,11,0,13,5,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163292 : Forces 14 118 15 [1,3,14,10,11,0,13,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163293 : Forces 14 118 15 [1,3,0,10,11,14,13,5,7,0,9,6,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step163294 : Forces 14 118 15 [1,3,0,10,11,0,13,5,7,14,9,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step137153 : Forces 14 118 14 [1,3,0,10,11,0,13,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step163291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163292⟩, True.intro⟩, True.intro⟩, step163293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137154 : Forces 14 118 14 [1,3,0,10,11,0,0,5,7,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step94661 : Forces 14 118 13 [1,3,0,10,11,0,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step137150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137151⟩, True.intro⟩, True.intro⟩, step137152⟩, step137153⟩, True.intro⟩, True.intro⟩, step137154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54756 : Forces 14 118 12 [1,3,0,10,11,0,0,5,7,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step94661
  decide +kernel

theorem step137155 : Forces 14 118 14 [1,3,0,10,0,11,0,5,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137156 : Forces 14 118 14 [1,3,13,10,0,11,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163295 : Forces 14 118 15 [1,3,0,10,13,11,0,5,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163296 : Forces 14 118 15 [1,3,14,10,13,11,0,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181376 : Forces 14 118 17 [1,3,0,10,13,11,14,5,7,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181377 : Forces 14 118 17 [1,3,16,10,13,11,14,5,7,0,9,6,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step181378 : Forces 14 118 17 [1,3,0,10,13,11,14,5,7,16,9,6,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step174751 : Forces 14 118 16 [1,3,0,10,13,11,14,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step181376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163297 : Forces 14 118 15 [1,3,0,10,13,11,14,5,7,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step174751
  decide +kernel

theorem step163298 : Forces 14 118 15 [1,3,0,10,13,11,0,5,7,14,9,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step137157 : Forces 14 118 14 [1,3,0,10,13,11,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step163295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163297⟩, True.intro⟩, True.intro⟩, step163298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163299 : Forces 14 118 15 [1,3,0,10,0,11,13,5,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163300 : Forces 14 118 15 [1,3,14,10,0,11,13,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163301 : Forces 14 118 15 [1,3,0,10,14,11,13,5,7,0,9,6,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step163302 : Forces 14 118 15 [1,3,0,10,0,11,13,5,7,14,9,6,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step137158 : Forces 14 118 14 [1,3,0,10,0,11,13,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step163299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163300⟩, True.intro⟩, step163301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137159 : Forces 14 118 14 [1,3,0,10,0,11,0,5,7,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step94662 : Forces 14 118 13 [1,3,0,10,0,11,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step137155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137156⟩, True.intro⟩, step137157⟩, True.intro⟩, step137158⟩, True.intro⟩, True.intro⟩, step137159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54757 : Forces 14 118 12 [1,3,0,10,0,11,0,5,7,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step94662
  decide +kernel

theorem step54758 : Forces 14 118 12 [1,3,0,10,0,0,11,5,7,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step54759 : Forces 14 118 12 [1,3,0,10,0,0,0,5,7,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step29639 : Forces 14 118 11 [1,3,0,10,0,0,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step54754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54755⟩, True.intro⟩, step54756⟩, step54757⟩, step54758⟩, True.intro⟩, True.intro⟩, step54759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54760 : Forces 14 118 12 [1,3,0,0,10,0,0,5,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step54761 : Forces 14 118 12 [1,3,11,0,10,0,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step137160 : Forces 14 118 14 [1,3,0,11,10,0,0,5,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step137161 : Forces 14 118 14 [1,3,13,11,10,0,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163303 : Forces 14 118 15 [1,3,0,11,10,13,0,5,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163304 : Forces 14 118 15 [1,3,14,11,10,13,0,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181379 : Forces 14 118 17 [1,3,0,11,10,13,14,5,7,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181380 : Forces 14 118 17 [1,3,16,11,10,13,14,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step181381 : Forces 14 118 17 [1,3,0,11,10,13,14,5,7,16,9,6,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step174752 : Forces 14 118 16 [1,3,0,11,10,13,14,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step181379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163305 : Forces 14 118 15 [1,3,0,11,10,13,14,5,7,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step174752
  decide +kernel

theorem step163306 : Forces 14 118 15 [1,3,0,11,10,13,0,5,7,14,9,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step137162 : Forces 14 118 14 [1,3,0,11,10,13,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step163303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163305⟩, True.intro⟩, True.intro⟩, step163306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163307 : Forces 14 118 15 [1,3,0,11,10,0,13,5,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163308 : Forces 14 118 15 [1,3,14,11,10,0,13,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181382 : Forces 14 118 17 [1,3,0,11,10,14,13,5,7,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181383 : Forces 14 118 17 [1,3,16,11,10,14,13,5,7,0,9,6,2] [] Required := by
  refine collision 2 4 5 7 27 ?_
  decide +kernel

theorem step181384 : Forces 14 118 17 [1,3,0,11,10,14,13,5,7,16,9,6,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step174753 : Forces 14 118 16 [1,3,0,11,10,14,13,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step181382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163309 : Forces 14 118 15 [1,3,0,11,10,14,13,5,7,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step174753
  decide +kernel

theorem step163310 : Forces 14 118 15 [1,3,0,11,10,0,13,5,7,14,9,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step137163 : Forces 14 118 14 [1,3,0,11,10,0,13,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step163307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163308⟩, True.intro⟩, True.intro⟩, step163309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137164 : Forces 14 118 14 [1,3,0,11,10,0,0,5,7,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step94663 : Forces 14 118 13 [1,3,0,11,10,0,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step137160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137161⟩, True.intro⟩, True.intro⟩, step137162⟩, step137163⟩, True.intro⟩, True.intro⟩, step137164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54762 : Forces 14 118 12 [1,3,0,11,10,0,0,5,7,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step94663
  decide +kernel

theorem step137165 : Forces 14 118 14 [1,3,0,0,10,11,0,5,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step137166 : Forces 14 118 14 [1,3,13,0,10,11,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163311 : Forces 14 118 15 [1,3,0,13,10,11,0,5,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163312 : Forces 14 118 15 [1,3,14,13,10,11,0,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181385 : Forces 14 118 17 [1,3,0,13,10,11,14,5,7,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181386 : Forces 14 118 17 [1,3,16,13,10,11,14,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step181387 : Forces 14 118 17 [1,3,0,13,10,11,14,5,7,16,9,6,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step174754 : Forces 14 118 16 [1,3,0,13,10,11,14,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step181385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163313 : Forces 14 118 15 [1,3,0,13,10,11,14,5,7,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step174754
  decide +kernel

theorem step163314 : Forces 14 118 15 [1,3,0,13,10,11,0,5,7,14,9,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step137167 : Forces 14 118 14 [1,3,0,13,10,11,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step163311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163313⟩, True.intro⟩, True.intro⟩, step163314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163315 : Forces 14 118 15 [1,3,0,0,10,11,13,5,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step163316 : Forces 14 118 15 [1,3,14,0,10,11,13,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163317 : Forces 14 118 15 [1,3,0,14,10,11,13,5,7,0,9,6,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step163318 : Forces 14 118 15 [1,3,0,0,10,11,13,5,7,14,9,6,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step137168 : Forces 14 118 14 [1,3,0,0,10,11,13,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step163315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163316⟩, step163317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137169 : Forces 14 118 14 [1,3,0,0,10,11,0,5,7,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step94664 : Forces 14 118 13 [1,3,0,0,10,11,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step137165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137166⟩, step137167⟩, True.intro⟩, True.intro⟩, step137168⟩, True.intro⟩, True.intro⟩, step137169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54763 : Forces 14 118 12 [1,3,0,0,10,11,0,5,7,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step94664
  decide +kernel

theorem step54764 : Forces 14 118 12 [1,3,0,0,10,0,11,5,7,0,9,6,2] [] Required := by
  refine priced 4998 [(222,p 0x1b35491aa40b51c992628f2c518828c2),(889,p 0x54a52478c628b1c318818c2),(111,p 0x294a0c630b1c318818c2),(778,p 0x2108)] ?_
  decide +kernel

theorem step54765 : Forces 14 118 12 [1,3,0,0,10,0,0,5,7,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step29640 : Forces 14 118 11 [1,3,0,0,10,0,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step54760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54761⟩, step54762⟩, True.intro⟩, step54763⟩, step54764⟩, True.intro⟩, True.intro⟩, step54765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54766 : Forces 14 118 12 [1,3,0,0,0,10,0,5,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step54767 : Forces 14 118 12 [1,3,11,0,0,10,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step137170 : Forces 14 118 14 [1,3,0,11,0,10,0,5,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137171 : Forces 14 118 14 [1,3,13,11,0,10,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163319 : Forces 14 118 15 [1,3,0,11,13,10,0,5,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163320 : Forces 14 118 15 [1,3,14,11,13,10,0,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163321 : Forces 14 118 15 [1,3,0,11,13,10,14,5,7,0,9,6,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step163322 : Forces 14 118 15 [1,3,0,11,13,10,0,5,7,14,9,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step137172 : Forces 14 118 14 [1,3,0,11,13,10,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step163319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163321⟩, True.intro⟩, True.intro⟩, step163322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163323 : Forces 14 118 15 [1,3,0,11,0,10,13,5,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163324 : Forces 14 118 15 [1,3,14,11,0,10,13,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163325 : Forces 14 118 15 [1,3,0,11,14,10,13,5,7,0,9,6,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step163326 : Forces 14 118 15 [1,3,0,11,0,10,13,5,7,14,9,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step137173 : Forces 14 118 14 [1,3,0,11,0,10,13,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step163323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163324⟩, True.intro⟩, step163325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137174 : Forces 14 118 14 [1,3,0,11,0,10,0,5,7,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step94665 : Forces 14 118 13 [1,3,0,11,0,10,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step137170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137171⟩, True.intro⟩, step137172⟩, True.intro⟩, step137173⟩, True.intro⟩, True.intro⟩, step137174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54768 : Forces 14 118 12 [1,3,0,11,0,10,0,5,7,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step94665
  decide +kernel

theorem step137175 : Forces 14 118 14 [1,3,0,0,11,10,0,5,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step137176 : Forces 14 118 14 [1,3,13,0,11,10,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163327 : Forces 14 118 15 [1,3,0,13,11,10,0,5,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163328 : Forces 14 118 15 [1,3,14,13,11,10,0,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163329 : Forces 14 118 15 [1,3,0,13,11,10,14,5,7,0,9,6,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step163330 : Forces 14 118 15 [1,3,0,13,11,10,0,5,7,14,9,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step137177 : Forces 14 118 14 [1,3,0,13,11,10,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step163327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163329⟩, True.intro⟩, True.intro⟩, step163330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163331 : Forces 14 118 15 [1,3,0,0,11,10,13,5,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step163332 : Forces 14 118 15 [1,3,14,0,11,10,13,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163333 : Forces 14 118 15 [1,3,0,14,11,10,13,5,7,0,9,6,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step163334 : Forces 14 118 15 [1,3,0,0,11,10,13,5,7,14,9,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step137178 : Forces 14 118 14 [1,3,0,0,11,10,13,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step163331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163332⟩, step163333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137179 : Forces 14 118 14 [1,3,0,0,11,10,0,5,7,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step94666 : Forces 14 118 13 [1,3,0,0,11,10,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step137175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137176⟩, step137177⟩, True.intro⟩, True.intro⟩, step137178⟩, True.intro⟩, True.intro⟩, step137179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54769 : Forces 14 118 12 [1,3,0,0,11,10,0,5,7,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step94666
  decide +kernel

theorem step54770 : Forces 14 118 12 [1,3,0,0,0,10,11,5,7,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0xa52859218c6)] ?_
  decide +kernel

theorem step54771 : Forces 14 118 12 [1,3,0,0,0,10,0,5,7,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29641 : Forces 14 118 11 [1,3,0,0,0,10,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step54766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54767⟩, step54768⟩, step54769⟩, True.intro⟩, step54770⟩, True.intro⟩, True.intro⟩, step54771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29642 : Forces 14 118 11 [1,3,0,0,0,0,10,5,7,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step29643 : Forces 14 118 11 [1,3,0,0,0,0,0,5,7,10,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step15933 : Forces 14 118 10 [1,3,0,0,0,0,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step29637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29638⟩, step29639⟩, step29640⟩, step29641⟩, step29642⟩, True.intro⟩, True.intro⟩, step29643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15934 : Forces 14 118 10 [1,3,0,0,0,0,0,5,0,7,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
