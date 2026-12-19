import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32093 : Forces 13 101 9 [1,3,0,0,5,7,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step32094 : Forces 13 101 9 [1,3,8,0,5,7,0,0,6,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step68261 : Forces 13 101 10 [1,3,0,8,5,7,0,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step68262 : Forces 13 101 10 [1,3,9,8,5,7,0,0,6,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68263 : Forces 13 101 10 [1,3,0,8,5,7,9,0,6,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0x32c98a4992907128309414420834618830c2),(222,p 0xcb2629254941c420c2c518828c2),(1667,p 0x325294)] ?_
  decide +kernel

theorem step68264 : Forces 13 101 10 [1,3,0,8,5,7,0,9,6,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step124623 : Forces 13 101 11 [1,3,0,8,5,7,0,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step124624 : Forces 13 101 11 [1,3,10,8,5,7,0,0,6,9,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step124625 : Forces 13 101 11 [1,3,0,8,5,7,10,0,6,9,0,2] [] Required := by
  refine priced 9998 [(833,p 0xc98b50c5a4c9483894184a0a34618830c2),(1667,p 0x62d6)] ?_
  decide +kernel

theorem step124626 : Forces 13 101 11 [1,3,0,8,5,7,0,10,6,9,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step124627 : Forces 13 101 11 [1,3,0,8,5,7,0,0,6,9,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68265 : Forces 13 101 10 [1,3,0,8,5,7,0,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step124623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124625⟩, step124626⟩, True.intro⟩, True.intro⟩, step124627⟩, True.intro⟩
  decide +kernel

theorem step124628 : Forces 13 101 11 [1,3,0,8,5,7,0,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step124629 : Forces 13 101 11 [1,3,10,8,5,7,0,0,6,0,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step124630 : Forces 13 101 11 [1,3,0,8,5,7,10,0,6,0,9,2] [] Required := by
  refine priced 9999 [(638,p 0xc98a4992907128309414420834618830c2),(213,p 0x64c524a928389418420a34618828c2),(2128,p 0x5294)] ?_
  decide +kernel

theorem step124631 : Forces 13 101 11 [1,3,0,8,5,7,0,10,6,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step413733 : Forces 13 101 15 [1,3,0,8,5,7,0,0,6,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step413734 : Forces 13 101 15 [1,3,14,8,5,7,0,0,6,10,9,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step413735 : Forces 13 101 15 [1,3,0,8,5,7,14,0,6,10,9,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step413736 : Forces 13 101 15 [1,3,0,8,5,7,0,14,6,10,9,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step368182 : Forces 13 101 14 [1,3,0,8,5,7,0,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step413733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413735⟩, step413736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288378 : Forces 13 101 13 [1,3,0,8,5,7,0,0,6,10,9,2] [] Required := by
  refine advance 3 5 ?_ step368182
  decide +kernel

theorem step198517 : Forces 13 101 12 [1,3,0,8,5,7,0,0,6,10,9,2] [] Required := by
  refine advance 4 6 ?_ step288378
  decide +kernel

theorem step124632 : Forces 13 101 11 [1,3,0,8,5,7,0,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step198517
  decide +kernel

theorem step68266 : Forces 13 101 10 [1,3,0,8,5,7,0,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step124628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124630⟩, step124631⟩, True.intro⟩, step124632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32095 : Forces 13 101 9 [1,3,0,8,5,7,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step68261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68263⟩, step68264⟩, True.intro⟩, step68265⟩, step68266⟩, True.intro⟩
  decide +kernel

theorem step68267 : Forces 13 101 10 [1,3,0,0,5,7,8,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step68268 : Forces 13 101 10 [1,3,9,0,5,7,8,0,6,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68269 : Forces 13 101 10 [1,3,0,9,5,7,8,0,6,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0x32c98a4992907128309414420834618830c2),(222,p 0xcb2629254941c420c2c518828c2),(1667,p 0x325294)] ?_
  decide +kernel

theorem step68270 : Forces 13 101 10 [1,3,0,0,5,7,8,9,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step68271 : Forces 13 101 10 [1,3,0,0,5,7,8,0,6,9,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step124633 : Forces 13 101 11 [1,3,0,0,5,7,8,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step124634 : Forces 13 101 11 [1,3,10,0,5,7,8,0,6,0,9,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a495250712830841478c41862083102),(715,p 0x14a5084202108),(3571,p 0xa5284210),(714,p 0x5294)] ?_
  decide +kernel

theorem step124635 : Forces 13 101 11 [1,3,0,10,5,7,8,0,6,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step368183 : Forces 13 101 14 [1,3,0,0,5,7,8,10,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step368184 : Forces 13 101 14 [1,3,13,0,5,7,8,10,6,0,9,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step368185 : Forces 13 101 14 [1,3,0,13,5,7,8,10,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step368186 : Forces 13 101 14 [1,3,0,0,5,7,8,10,6,13,9,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step288379 : Forces 13 101 13 [1,3,0,0,5,7,8,10,6,0,9,2] [] Required := by
  refine splitGap ?_ step368183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368184⟩, step368185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198518 : Forces 13 101 12 [1,3,0,0,5,7,8,10,6,0,9,2] [] Required := by
  refine advance 4 6 ?_ step288379
  decide +kernel

theorem step124636 : Forces 13 101 11 [1,3,0,0,5,7,8,10,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step198518
  decide +kernel

theorem step368187 : Forces 13 101 14 [1,3,0,0,5,7,8,0,6,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step368188 : Forces 13 101 14 [1,3,13,0,5,7,8,0,6,10,9,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step368189 : Forces 13 101 14 [1,3,0,13,5,7,8,0,6,10,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step368190 : Forces 13 101 14 [1,3,0,0,5,7,8,13,6,10,9,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step288380 : Forces 13 101 13 [1,3,0,0,5,7,8,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step368187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368188⟩, step368189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198519 : Forces 13 101 12 [1,3,0,0,5,7,8,0,6,10,9,2] [] Required := by
  refine advance 4 6 ?_ step288380
  decide +kernel

theorem step124637 : Forces 13 101 11 [1,3,0,0,5,7,8,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step198519
  decide +kernel

theorem step68272 : Forces 13 101 10 [1,3,0,0,5,7,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step124633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124634⟩, step124635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124636⟩, True.intro⟩, step124637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32096 : Forces 13 101 9 [1,3,0,0,5,7,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step68267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68268⟩, step68269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68270⟩, True.intro⟩, step68271⟩, step68272⟩, True.intro⟩
  decide +kernel

theorem step68273 : Forces 13 101 10 [1,3,0,0,5,7,0,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step68274 : Forces 13 101 10 [1,3,9,0,5,7,0,8,6,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68275 : Forces 13 101 10 [1,3,0,9,5,7,0,8,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step68276 : Forces 13 101 10 [1,3,0,0,5,7,9,8,6,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step124638 : Forces 13 101 11 [1,3,0,0,5,7,0,8,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step124639 : Forces 13 101 11 [1,3,10,0,5,7,0,8,6,9,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step124640 : Forces 13 101 11 [1,3,0,10,5,7,0,8,6,9,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step124641 : Forces 13 101 11 [1,3,0,0,5,7,10,8,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step124642 : Forces 13 101 11 [1,3,0,0,5,7,0,8,6,9,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68277 : Forces 13 101 10 [1,3,0,0,5,7,0,8,6,9,0,2] [] Required := by
  refine splitGap ?_ step124638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124639⟩, step124640⟩, True.intro⟩, True.intro⟩, step124641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124642⟩, True.intro⟩
  decide +kernel

theorem step124643 : Forces 13 101 11 [1,3,0,0,5,7,0,8,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step124644 : Forces 13 101 11 [1,3,10,0,5,7,0,8,6,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step124645 : Forces 13 101 11 [1,3,0,10,5,7,0,8,6,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step368191 : Forces 13 101 14 [1,3,0,0,5,7,10,8,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step368192 : Forces 13 101 14 [1,3,13,0,5,7,10,8,6,0,9,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step368193 : Forces 13 101 14 [1,3,0,13,5,7,10,8,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step368194 : Forces 13 101 14 [1,3,0,0,5,7,10,8,6,13,9,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step288381 : Forces 13 101 13 [1,3,0,0,5,7,10,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step368191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368192⟩, step368193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198520 : Forces 13 101 12 [1,3,0,0,5,7,10,8,6,0,9,2] [] Required := by
  refine advance 4 6 ?_ step288381
  decide +kernel

theorem step124646 : Forces 13 101 11 [1,3,0,0,5,7,10,8,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step198520
  decide +kernel

theorem step368195 : Forces 13 101 14 [1,3,0,0,5,7,0,8,6,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step368196 : Forces 13 101 14 [1,3,13,0,5,7,0,8,6,10,9,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step368197 : Forces 13 101 14 [1,3,0,13,5,7,0,8,6,10,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step368198 : Forces 13 101 14 [1,3,0,0,5,7,13,8,6,10,9,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step288382 : Forces 13 101 13 [1,3,0,0,5,7,0,8,6,10,9,2] [] Required := by
  refine splitGap ?_ step368195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368196⟩, step368197⟩, True.intro⟩, True.intro⟩, step368198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198521 : Forces 13 101 12 [1,3,0,0,5,7,0,8,6,10,9,2] [] Required := by
  refine advance 4 6 ?_ step288382
  decide +kernel

theorem step124647 : Forces 13 101 11 [1,3,0,0,5,7,0,8,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step198521
  decide +kernel

theorem step68278 : Forces 13 101 10 [1,3,0,0,5,7,0,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step124643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124644⟩, step124645⟩, True.intro⟩, True.intro⟩, step124646⟩, True.intro⟩, True.intro⟩, step124647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32097 : Forces 13 101 9 [1,3,0,0,5,7,0,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step68273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68274⟩, step68275⟩, True.intro⟩, True.intro⟩, step68276⟩, True.intro⟩, True.intro⟩, step68277⟩, step68278⟩, True.intro⟩
  decide +kernel

theorem step68279 : Forces 13 101 10 [1,3,0,0,5,7,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step68280 : Forces 13 101 10 [1,3,9,0,5,7,0,0,6,8,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68281 : Forces 13 101 10 [1,3,0,9,5,7,0,0,6,8,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step124648 : Forces 13 101 11 [1,3,0,0,5,7,9,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step124649 : Forces 13 101 11 [1,3,10,0,5,7,9,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step198522 : Forces 13 101 12 [1,3,0,10,5,7,9,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198523 : Forces 13 101 12 [1,3,11,10,5,7,9,0,6,8,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step198524 : Forces 13 101 12 [1,3,0,10,5,7,9,11,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step198525 : Forces 13 101 12 [1,3,0,10,5,7,9,0,6,8,11,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step124650 : Forces 13 101 11 [1,3,0,10,5,7,9,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step198522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198524⟩, True.intro⟩, True.intro⟩, step198525⟩, True.intro⟩
  decide +kernel

theorem step124651 : Forces 13 101 11 [1,3,0,0,5,7,9,10,6,8,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step124652 : Forces 13 101 11 [1,3,0,0,5,7,9,0,6,8,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68282 : Forces 13 101 10 [1,3,0,0,5,7,9,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step124648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124649⟩, step124650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124651⟩, True.intro⟩, True.intro⟩, step124652⟩, True.intro⟩
  decide +kernel

theorem step124653 : Forces 13 101 11 [1,3,0,0,5,7,0,9,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step124654 : Forces 13 101 11 [1,3,10,0,5,7,0,9,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step124655 : Forces 13 101 11 [1,3,0,10,5,7,0,9,6,8,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step124656 : Forces 13 101 11 [1,3,0,0,5,7,10,9,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step124657 : Forces 13 101 11 [1,3,0,0,5,7,0,9,6,8,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68283 : Forces 13 101 10 [1,3,0,0,5,7,0,9,6,8,0,2] [] Required := by
  refine splitGap ?_ step124653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124654⟩, step124655⟩, True.intro⟩, True.intro⟩, step124656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124657⟩, True.intro⟩
  decide +kernel

theorem step124658 : Forces 13 101 11 [1,3,0,0,5,7,0,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step124659 : Forces 13 101 11 [1,3,10,0,5,7,0,0,6,8,9,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step368199 : Forces 13 101 14 [1,3,0,10,5,7,0,0,6,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step368200 : Forces 13 101 14 [1,3,13,10,5,7,0,0,6,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step368201 : Forces 13 101 14 [1,3,0,10,5,7,13,0,6,8,9,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step368202 : Forces 13 101 14 [1,3,0,10,5,7,0,13,6,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step288383 : Forces 13 101 13 [1,3,0,10,5,7,0,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step368199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368201⟩, step368202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198526 : Forces 13 101 12 [1,3,0,10,5,7,0,0,6,8,9,2] [] Required := by
  refine advance 4 6 ?_ step288383
  decide +kernel

theorem step124660 : Forces 13 101 11 [1,3,0,10,5,7,0,0,6,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198526
  decide +kernel

theorem step124661 : Forces 13 101 11 [1,3,0,0,5,7,10,0,6,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step124662 : Forces 13 101 11 [1,3,0,0,5,7,0,10,6,8,9,2] [] Required := by
  refine priced 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step68284 : Forces 13 101 10 [1,3,0,0,5,7,0,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step124658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124659⟩, step124660⟩, True.intro⟩, True.intro⟩, step124661⟩, step124662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32098 : Forces 13 101 9 [1,3,0,0,5,7,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step68279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68280⟩, step68281⟩, True.intro⟩, True.intro⟩, step68282⟩, step68283⟩, True.intro⟩, True.intro⟩, step68284⟩, True.intro⟩
  decide +kernel

theorem step68285 : Forces 13 101 10 [1,3,0,0,5,7,0,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step68286 : Forces 13 101 10 [1,3,9,0,5,7,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step198527 : Forces 13 101 12 [1,3,0,9,5,7,0,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step198528 : Forces 13 101 12 [1,3,11,9,5,7,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step368203 : Forces 13 101 14 [1,3,0,9,5,7,11,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368204 : Forces 13 101 14 [1,3,13,9,5,7,11,0,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step368205 : Forces 13 101 14 [1,3,0,9,5,7,11,13,6,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step368206 : Forces 13 101 14 [1,3,0,9,5,7,11,0,6,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step288384 : Forces 13 101 13 [1,3,0,9,5,7,11,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step368203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368205⟩, True.intro⟩, step368206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198529 : Forces 13 101 12 [1,3,0,9,5,7,11,0,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step288384
  decide +kernel

theorem step198530 : Forces 13 101 12 [1,3,0,9,5,7,0,11,6,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step198531 : Forces 13 101 12 [1,3,0,9,5,7,0,0,6,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step124663 : Forces 13 101 11 [1,3,0,9,5,7,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step198527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198529⟩, step198530⟩, True.intro⟩, step198531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68287 : Forces 13 101 10 [1,3,0,9,5,7,0,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124663
  decide +kernel

theorem step198532 : Forces 13 101 12 [1,3,0,0,5,7,9,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step368207 : Forces 13 101 14 [1,3,11,0,5,7,9,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step368208 : Forces 13 101 14 [1,3,11,13,5,7,9,0,6,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step449618 : Forces 13 101 18 [1,3,11,0,5,7,9,13,6,0,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449619 : Forces 13 101 18 [1,3,11,17,5,7,9,13,6,0,8,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step450597 : Forces 13 101 19 [1,3,11,0,5,7,9,13,6,17,8,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450598 : Forces 13 101 19 [1,3,11,18,5,7,9,13,6,17,8,2] [] Required := by
  refine collision 0 4 8 12 33 ?_
  decide +kernel

theorem step449620 : Forces 13 101 18 [1,3,11,0,5,7,9,13,6,17,8,2] [] Required := by
  refine splitGap ?_ step450597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445885 : Forces 13 101 17 [1,3,11,0,5,7,9,13,6,0,8,2] [] Required := by
  refine splitGap ?_ step449618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436248 : Forces 13 101 16 [1,3,11,0,5,7,9,13,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step445885
  decide +kernel

theorem step413737 : Forces 13 101 15 [1,3,11,0,5,7,9,13,6,0,8,2] [] Required := by
  refine advance 0 3 ?_ step436248
  decide +kernel

theorem step368209 : Forces 13 101 14 [1,3,11,0,5,7,9,13,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step413737
  decide +kernel

theorem step368210 : Forces 13 101 14 [1,3,11,0,5,7,9,0,6,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step288385 : Forces 13 101 13 [1,3,11,0,5,7,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step368207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368209⟩, True.intro⟩, step368210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198533 : Forces 13 101 12 [1,3,11,0,5,7,9,0,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step288385
  decide +kernel

theorem step198534 : Forces 13 101 12 [1,3,0,11,5,7,9,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step368211 : Forces 13 101 14 [1,3,0,0,5,7,9,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step368212 : Forces 13 101 14 [1,3,13,0,5,7,9,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step413738 : Forces 13 101 15 [1,3,0,13,5,7,9,11,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413739 : Forces 13 101 15 [1,3,14,13,5,7,9,11,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step413740 : Forces 13 101 15 [1,3,0,13,5,7,9,11,6,14,8,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step368213 : Forces 13 101 14 [1,3,0,13,5,7,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step413738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368214 : Forces 13 101 14 [1,3,0,0,5,7,9,11,6,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step288386 : Forces 13 101 13 [1,3,0,0,5,7,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step368211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368212⟩, step368213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198535 : Forces 13 101 12 [1,3,0,0,5,7,9,11,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step288386
  decide +kernel

theorem step198536 : Forces 13 101 12 [1,3,0,0,5,7,9,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step124664 : Forces 13 101 11 [1,3,0,0,5,7,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step198532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198533⟩, step198534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198535⟩, True.intro⟩, step198536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68288 : Forces 13 101 10 [1,3,0,0,5,7,9,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124664
  decide +kernel

theorem step198537 : Forces 13 101 12 [1,3,0,0,5,7,0,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step198538 : Forces 13 101 12 [1,3,11,0,5,7,0,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step368215 : Forces 13 101 14 [1,3,0,11,5,7,0,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step368216 : Forces 13 101 14 [1,3,13,11,5,7,0,9,6,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step368217 : Forces 13 101 14 [1,3,0,11,5,7,13,9,6,0,8,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c528c34618830c2),(416,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step368218 : Forces 13 101 14 [1,3,0,11,5,7,0,9,6,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step288387 : Forces 13 101 13 [1,3,0,11,5,7,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step368215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368217⟩, True.intro⟩, True.intro⟩, step368218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198539 : Forces 13 101 12 [1,3,0,11,5,7,0,9,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step288387
  decide +kernel

theorem step368219 : Forces 13 101 14 [1,3,0,0,5,7,11,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step413741 : Forces 13 101 15 [1,3,13,0,5,7,11,9,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step413742 : Forces 13 101 15 [1,3,13,14,5,7,11,9,6,0,8,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step413743 : Forces 13 101 15 [1,3,13,0,5,7,11,9,6,14,8,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step368220 : Forces 13 101 14 [1,3,13,0,5,7,11,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step413741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368221 : Forces 13 101 14 [1,3,0,13,5,7,11,9,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step368222 : Forces 13 101 14 [1,3,0,0,5,7,11,9,6,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step288388 : Forces 13 101 13 [1,3,0,0,5,7,11,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step368219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368220⟩, step368221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198540 : Forces 13 101 12 [1,3,0,0,5,7,11,9,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step288388
  decide +kernel

theorem step368223 : Forces 13 101 14 [1,3,0,0,5,7,0,9,6,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step368224 : Forces 13 101 14 [1,3,13,0,5,7,0,9,6,11,8,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step368225 : Forces 13 101 14 [1,3,0,13,5,7,0,9,6,11,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step368226 : Forces 13 101 14 [1,3,0,0,5,7,13,9,6,11,8,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step288389 : Forces 13 101 13 [1,3,0,0,5,7,0,9,6,11,8,2] [] Required := by
  refine splitGap ?_ step368223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368224⟩, step368225⟩, True.intro⟩, True.intro⟩, step368226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198541 : Forces 13 101 12 [1,3,0,0,5,7,0,9,6,11,8,2] [] Required := by
  refine advance 4 6 ?_ step288389
  decide +kernel

theorem step124665 : Forces 13 101 11 [1,3,0,0,5,7,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step198537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198538⟩, step198539⟩, True.intro⟩, True.intro⟩, step198540⟩, True.intro⟩, True.intro⟩, step198541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68289 : Forces 13 101 10 [1,3,0,0,5,7,0,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124665
  decide +kernel

theorem step198542 : Forces 13 101 12 [1,3,0,0,5,7,0,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step198543 : Forces 13 101 12 [1,3,11,0,5,7,0,0,6,9,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step198544 : Forces 13 101 12 [1,3,0,11,5,7,0,0,6,9,8,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step198545 : Forces 13 101 12 [1,3,0,0,5,7,11,0,6,9,8,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step198546 : Forces 13 101 12 [1,3,0,0,5,7,0,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step124666 : Forces 13 101 11 [1,3,0,0,5,7,0,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step198542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198543⟩, step198544⟩, True.intro⟩, True.intro⟩, step198545⟩, step198546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68290 : Forces 13 101 10 [1,3,0,0,5,7,0,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step124666
  decide +kernel

theorem step32099 : Forces 13 101 9 [1,3,0,0,5,7,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step68285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68286⟩, step68287⟩, True.intro⟩, True.intro⟩, step68288⟩, step68289⟩, True.intro⟩, step68290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14422 : Forces 13 101 8 [1,3,0,0,5,7,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step32093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32094⟩, step32095⟩, True.intro⟩, True.intro⟩, step32096⟩, step32097⟩, True.intro⟩, step32098⟩, step32099⟩, True.intro⟩
  decide +kernel

end Pure13L101
