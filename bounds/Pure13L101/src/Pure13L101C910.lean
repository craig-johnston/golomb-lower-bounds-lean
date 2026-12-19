import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32867 : Forces 13 101 9 [1,3,0,0,6,0,0,5,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb26292314826990628f2c518828c2),(1,p 0x65931492688e628d24418820c2),(1,p 0x19314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step32868 : Forces 13 101 9 [1,3,8,0,6,0,0,5,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step32869 : Forces 13 101 9 [1,3,0,8,6,0,0,5,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step70458 : Forces 13 101 10 [1,3,0,0,6,8,0,5,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step70459 : Forces 13 101 10 [1,3,9,0,6,8,0,5,7,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step70460 : Forces 13 101 10 [1,3,0,9,6,8,0,5,7,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step70461 : Forces 13 101 10 [1,3,0,0,6,8,9,5,7,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step70462 : Forces 13 101 10 [1,3,0,0,6,8,0,5,7,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step128115 : Forces 13 101 11 [1,3,0,0,6,8,0,5,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step128116 : Forces 13 101 11 [1,3,10,0,6,8,0,5,7,0,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step128117 : Forces 13 101 11 [1,3,0,10,6,8,0,5,7,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step128118 : Forces 13 101 11 [1,3,0,0,6,8,10,5,7,0,9,2] [] Required := by
  refine priced 10004 [(667,p 0xc98a48c520628e294614a29134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step128119 : Forces 13 101 11 [1,3,0,0,6,8,0,5,7,10,9,2] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step70463 : Forces 13 101 10 [1,3,0,0,6,8,0,5,7,0,9,2] [] Required := by
  refine splitGap ?_ step128115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128116⟩, step128117⟩, True.intro⟩, True.intro⟩, step128118⟩, True.intro⟩, True.intro⟩, step128119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32870 : Forces 13 101 9 [1,3,0,0,6,8,0,5,7,0,0,2] [] Required := by
  refine splitGap ?_ step70458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70459⟩, step70460⟩, True.intro⟩, True.intro⟩, step70461⟩, True.intro⟩, True.intro⟩, step70462⟩, step70463⟩, True.intro⟩
  decide +kernel

theorem step32871 : Forces 13 101 9 [1,3,0,0,6,0,8,5,7,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step32872 : Forces 13 101 9 [1,3,0,0,6,0,0,5,7,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step70464 : Forces 13 101 10 [1,3,0,0,6,0,0,5,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step70465 : Forces 13 101 10 [1,3,9,0,6,0,0,5,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step202611 : Forces 13 101 12 [1,3,0,9,6,0,0,5,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step202612 : Forces 13 101 12 [1,3,11,9,6,0,0,5,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step371615 : Forces 13 101 14 [1,3,0,9,6,11,0,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step371616 : Forces 13 101 14 [1,3,13,9,6,11,0,5,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step371617 : Forces 13 101 14 [1,3,0,9,6,11,13,5,7,0,8,2] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40a51c528c34618830c2),(313,p 0x19314918a40a51c528c34518828c2),(313,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step415374 : Forces 13 101 15 [1,3,0,9,6,11,0,5,7,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step415375 : Forces 13 101 15 [1,3,14,9,6,11,0,5,7,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step415376 : Forces 13 101 15 [1,3,0,9,6,11,14,5,7,13,8,2] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step371618 : Forces 13 101 14 [1,3,0,9,6,11,0,5,7,13,8,2] [] Required := by
  refine splitGap ?_ step415374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293179 : Forces 13 101 13 [1,3,0,9,6,11,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371617⟩, True.intro⟩, True.intro⟩, step371618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202613 : Forces 13 101 12 [1,3,0,9,6,11,0,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step293179
  decide +kernel

theorem step371619 : Forces 13 101 14 [1,3,0,9,6,0,11,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371620 : Forces 13 101 14 [1,3,13,9,6,0,11,5,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step371621 : Forces 13 101 14 [1,3,0,9,6,13,11,5,7,0,8,2] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40a51c528c34618830c2),(313,p 0x19314918a40a51c528c34518828c2),(313,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step371622 : Forces 13 101 14 [1,3,0,9,6,0,11,5,7,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step293180 : Forces 13 101 13 [1,3,0,9,6,0,11,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371620⟩, True.intro⟩, True.intro⟩, step371621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202614 : Forces 13 101 12 [1,3,0,9,6,0,11,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step293180
  decide +kernel

theorem step202615 : Forces 13 101 12 [1,3,0,9,6,0,0,5,7,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step128120 : Forces 13 101 11 [1,3,0,9,6,0,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step202611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202612⟩, True.intro⟩, True.intro⟩, step202613⟩, step202614⟩, True.intro⟩, True.intro⟩, step202615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70466 : Forces 13 101 10 [1,3,0,9,6,0,0,5,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128120
  decide +kernel

theorem step202616 : Forces 13 101 12 [1,3,0,0,6,9,0,5,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step202617 : Forces 13 101 12 [1,3,11,0,6,9,0,5,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step371623 : Forces 13 101 14 [1,3,0,11,6,9,0,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step371624 : Forces 13 101 14 [1,3,13,11,6,9,0,5,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step371625 : Forces 13 101 14 [1,3,0,11,6,9,13,5,7,0,8,2] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40a51c528c34618830c2),(313,p 0x19314918a40a51c528c34518828c2),(313,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step415377 : Forces 13 101 15 [1,3,0,11,6,9,0,5,7,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step415378 : Forces 13 101 15 [1,3,14,11,6,9,0,5,7,13,8,2] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step415379 : Forces 13 101 15 [1,3,0,11,6,9,14,5,7,13,8,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step371626 : Forces 13 101 14 [1,3,0,11,6,9,0,5,7,13,8,2] [] Required := by
  refine splitGap ?_ step415377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293181 : Forces 13 101 13 [1,3,0,11,6,9,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371625⟩, True.intro⟩, True.intro⟩, step371626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202618 : Forces 13 101 12 [1,3,0,11,6,9,0,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step293181
  decide +kernel

theorem step371627 : Forces 13 101 14 [1,3,0,0,6,9,11,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371628 : Forces 13 101 14 [1,3,13,0,6,9,11,5,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step371629 : Forces 13 101 14 [1,3,0,13,6,9,11,5,7,0,8,2] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40a51c528c34618830c2),(313,p 0x19314918a40a51c528c34518828c2),(313,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step371630 : Forces 13 101 14 [1,3,0,0,6,9,11,5,7,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step293182 : Forces 13 101 13 [1,3,0,0,6,9,11,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371628⟩, step371629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202619 : Forces 13 101 12 [1,3,0,0,6,9,11,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step293182
  decide +kernel

theorem step371631 : Forces 13 101 14 [1,3,0,0,6,9,0,5,7,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step415380 : Forces 13 101 15 [1,3,13,0,6,9,0,5,7,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step415381 : Forces 13 101 15 [1,3,13,14,6,9,0,5,7,11,8,2] [] Required := by
  refine collision 2 5 7 12 33 ?_
  decide +kernel

theorem step415382 : Forces 13 101 15 [1,3,13,0,6,9,14,5,7,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step371632 : Forces 13 101 14 [1,3,13,0,6,9,0,5,7,11,8,2] [] Required := by
  refine splitGap ?_ step415380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415381⟩, True.intro⟩, True.intro⟩, step415382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371633 : Forces 13 101 14 [1,3,0,13,6,9,0,5,7,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step371634 : Forces 13 101 14 [1,3,0,0,6,9,13,5,7,11,8,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step293183 : Forces 13 101 13 [1,3,0,0,6,9,0,5,7,11,8,2] [] Required := by
  refine splitGap ?_ step371631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371632⟩, step371633⟩, True.intro⟩, True.intro⟩, step371634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202620 : Forces 13 101 12 [1,3,0,0,6,9,0,5,7,11,8,2] [] Required := by
  refine advance 7 9 ?_ step293183
  decide +kernel

theorem step128121 : Forces 13 101 11 [1,3,0,0,6,9,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step202616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202617⟩, step202618⟩, True.intro⟩, True.intro⟩, step202619⟩, True.intro⟩, True.intro⟩, step202620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70467 : Forces 13 101 10 [1,3,0,0,6,9,0,5,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128121
  decide +kernel

theorem step202621 : Forces 13 101 12 [1,3,0,0,6,0,9,5,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step202622 : Forces 13 101 12 [1,3,11,0,6,0,9,5,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step202623 : Forces 13 101 12 [1,3,0,11,6,0,9,5,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931439882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step202624 : Forces 13 101 12 [1,3,0,0,6,11,9,5,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step202625 : Forces 13 101 12 [1,3,0,0,6,0,9,5,7,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step128122 : Forces 13 101 11 [1,3,0,0,6,0,9,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step202621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202622⟩, step202623⟩, True.intro⟩, step202624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70468 : Forces 13 101 10 [1,3,0,0,6,0,9,5,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128122
  decide +kernel

theorem step70469 : Forces 13 101 10 [1,3,0,0,6,0,0,5,7,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x2a990628d2c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step32873 : Forces 13 101 9 [1,3,0,0,6,0,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step70464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70465⟩, step70466⟩, True.intro⟩, step70467⟩, step70468⟩, True.intro⟩, True.intro⟩, step70469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14592 : Forces 13 101 8 [1,3,0,0,6,0,0,5,7,0,0,2] [] Required := by
  refine splitGap ?_ step32867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32868⟩, step32869⟩, True.intro⟩, step32870⟩, step32871⟩, True.intro⟩, True.intro⟩, step32872⟩, step32873⟩, True.intro⟩
  decide +kernel

theorem step32874 : Forces 13 101 9 [1,3,0,0,6,0,0,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step70470 : Forces 13 101 10 [1,3,8,0,6,0,0,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step70471 : Forces 13 101 10 [1,3,8,9,6,0,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step128123 : Forces 13 101 11 [1,3,8,0,6,9,0,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step128124 : Forces 13 101 11 [1,3,8,10,6,9,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step128125 : Forces 13 101 11 [1,3,8,0,6,9,10,5,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step128126 : Forces 13 101 11 [1,3,8,0,6,9,0,5,10,7,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step128127 : Forces 13 101 11 [1,3,8,0,6,9,0,5,0,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70472 : Forces 13 101 10 [1,3,8,0,6,9,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128124⟩, True.intro⟩, True.intro⟩, step128125⟩, True.intro⟩, step128126⟩, True.intro⟩, step128127⟩, True.intro⟩
  decide +kernel

theorem step128128 : Forces 13 101 11 [1,3,8,0,6,0,9,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step128129 : Forces 13 101 11 [1,3,8,10,6,0,9,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step371635 : Forces 13 101 14 [1,3,8,0,6,10,9,5,0,7,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step371636 : Forces 13 101 14 [1,3,8,13,6,10,9,5,0,7,0,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step371637 : Forces 13 101 14 [1,3,8,0,6,10,9,5,13,7,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step449671 : Forces 13 101 18 [1,3,8,0,6,10,9,5,0,7,13,2] [17] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step449672 : Forces 13 101 18 [1,3,8,17,6,10,9,5,0,7,13,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step449673 : Forces 13 101 18 [1,3,8,0,6,10,9,5,17,7,13,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step446073 : Forces 13 101 17 [1,3,8,0,6,10,9,5,0,7,13,2] [] Required := by
  refine splitGap ?_ step449671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436913 : Forces 13 101 16 [1,3,8,0,6,10,9,5,0,7,13,2] [] Required := by
  refine advance 4 6 ?_ step446073
  decide +kernel

theorem step415383 : Forces 13 101 15 [1,3,8,0,6,10,9,5,0,7,13,2] [] Required := by
  refine advance 10 12 ?_ step436913
  decide +kernel

theorem step371638 : Forces 13 101 14 [1,3,8,0,6,10,9,5,0,7,13,2] [] Required := by
  refine advance 6 8 ?_ step415383
  decide +kernel

theorem step293184 : Forces 13 101 13 [1,3,8,0,6,10,9,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step371635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371637⟩, True.intro⟩, step371638⟩, True.intro⟩
  decide +kernel

theorem step202626 : Forces 13 101 12 [1,3,8,0,6,10,9,5,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step293184
  decide +kernel

theorem step128130 : Forces 13 101 11 [1,3,8,0,6,10,9,5,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step202626
  decide +kernel

theorem step128131 : Forces 13 101 11 [1,3,8,0,6,0,9,5,10,7,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step128132 : Forces 13 101 11 [1,3,8,0,6,0,9,5,0,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70473 : Forces 13 101 10 [1,3,8,0,6,0,9,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128129⟩, True.intro⟩, step128130⟩, True.intro⟩, True.intro⟩, step128131⟩, True.intro⟩, step128132⟩, True.intro⟩
  decide +kernel

theorem step70474 : Forces 13 101 10 [1,3,8,0,6,0,0,5,9,7,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step70475 : Forces 13 101 10 [1,3,8,0,6,0,0,5,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32875 : Forces 13 101 9 [1,3,8,0,6,0,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step70470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70471⟩, True.intro⟩, step70472⟩, step70473⟩, True.intro⟩, step70474⟩, True.intro⟩, step70475⟩, True.intro⟩
  decide +kernel

theorem step70476 : Forces 13 101 10 [1,3,0,8,6,0,0,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step70477 : Forces 13 101 10 [1,3,9,8,6,0,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step128133 : Forces 13 101 11 [1,3,0,8,6,9,0,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step128134 : Forces 13 101 11 [1,3,10,8,6,9,0,5,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step128135 : Forces 13 101 11 [1,3,0,8,6,9,10,5,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step128136 : Forces 13 101 11 [1,3,0,8,6,9,0,5,10,7,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step202627 : Forces 13 101 12 [1,3,0,8,6,9,0,5,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step202628 : Forces 13 101 12 [1,3,11,8,6,9,0,5,0,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step371639 : Forces 13 101 14 [1,3,0,8,6,9,11,5,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step371640 : Forces 13 101 14 [1,3,13,8,6,9,11,5,0,7,10,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step371641 : Forces 13 101 14 [1,3,0,8,6,9,11,5,13,7,10,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step293185 : Forces 13 101 13 [1,3,0,8,6,9,11,5,0,7,10,2] [] Required := by
  refine splitGap ?_ step371639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202629 : Forces 13 101 12 [1,3,0,8,6,9,11,5,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step293185
  decide +kernel

theorem step202630 : Forces 13 101 12 [1,3,0,8,6,9,0,5,11,7,10,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step128137 : Forces 13 101 11 [1,3,0,8,6,9,0,5,0,7,10,2] [] Required := by
  refine splitGap ?_ step202627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202629⟩, True.intro⟩, step202630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70478 : Forces 13 101 10 [1,3,0,8,6,9,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128135⟩, True.intro⟩, step128136⟩, True.intro⟩, step128137⟩, True.intro⟩
  decide +kernel

theorem step70479 : Forces 13 101 10 [1,3,0,8,6,0,9,5,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step70480 : Forces 13 101 10 [1,3,0,8,6,0,0,5,9,7,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step128138 : Forces 13 101 11 [1,3,0,8,6,0,0,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step128139 : Forces 13 101 11 [1,3,10,8,6,0,0,5,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step128140 : Forces 13 101 11 [1,3,0,8,6,10,0,5,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step293186 : Forces 13 101 13 [1,3,0,8,6,0,10,5,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step293187 : Forces 13 101 13 [1,3,12,8,6,0,10,5,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step293188 : Forces 13 101 13 [1,3,0,8,6,12,10,5,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step293189 : Forces 13 101 13 [1,3,0,8,6,0,10,5,12,7,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step202631 : Forces 13 101 12 [1,3,0,8,6,0,10,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step293186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293187⟩, True.intro⟩, True.intro⟩, step293188⟩, True.intro⟩, True.intro⟩, step293189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128141 : Forces 13 101 11 [1,3,0,8,6,0,10,5,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step202631
  decide +kernel

theorem step128142 : Forces 13 101 11 [1,3,0,8,6,0,0,5,10,7,9,2] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step70481 : Forces 13 101 10 [1,3,0,8,6,0,0,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step128138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128139⟩, True.intro⟩, True.intro⟩, step128140⟩, step128141⟩, True.intro⟩, step128142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32876 : Forces 13 101 9 [1,3,0,8,6,0,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step70476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70477⟩, True.intro⟩, True.intro⟩, step70478⟩, step70479⟩, True.intro⟩, step70480⟩, True.intro⟩, step70481⟩, True.intro⟩
  decide +kernel

theorem step70482 : Forces 13 101 10 [1,3,0,0,6,8,0,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step128143 : Forces 13 101 11 [1,3,9,0,6,8,0,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step128144 : Forces 13 101 11 [1,3,9,10,6,8,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step202632 : Forces 13 101 12 [1,3,9,0,6,8,10,5,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step202633 : Forces 13 101 12 [1,3,9,11,6,8,10,5,0,7,0,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step202634 : Forces 13 101 12 [1,3,9,0,6,8,10,5,11,7,0,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step202635 : Forces 13 101 12 [1,3,9,0,6,8,10,5,0,7,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step128145 : Forces 13 101 11 [1,3,9,0,6,8,10,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step202632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step202633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202634⟩, True.intro⟩, step202635⟩, True.intro⟩
  decide +kernel

theorem step128146 : Forces 13 101 11 [1,3,9,0,6,8,0,5,10,7,0,2] [] Required := by
  refine priced 9998 [(323,p 0x19316a18b48c5a0a94730939478c41862083102),(483,p 0x19316a18b48c5a0a92730839468c41862083102),(1775,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step128147 : Forces 13 101 11 [1,3,9,0,6,8,0,5,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step70483 : Forces 13 101 10 [1,3,9,0,6,8,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128144⟩, True.intro⟩, True.intro⟩, step128145⟩, True.intro⟩, step128146⟩, True.intro⟩, step128147⟩, True.intro⟩
  decide +kernel

theorem step128148 : Forces 13 101 11 [1,3,0,9,6,8,0,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step128149 : Forces 13 101 11 [1,3,10,9,6,8,0,5,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step128150 : Forces 13 101 11 [1,3,0,9,6,8,10,5,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step128151 : Forces 13 101 11 [1,3,0,9,6,8,0,5,10,7,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step202636 : Forces 13 101 12 [1,3,0,9,6,8,0,5,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step202637 : Forces 13 101 12 [1,3,11,9,6,8,0,5,0,7,10,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step202638 : Forces 13 101 12 [1,3,0,9,6,8,11,5,0,7,10,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step202639 : Forces 13 101 12 [1,3,0,9,6,8,0,5,11,7,10,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step128152 : Forces 13 101 11 [1,3,0,9,6,8,0,5,0,7,10,2] [] Required := by
  refine splitGap ?_ step202636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202638⟩, True.intro⟩, step202639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70484 : Forces 13 101 10 [1,3,0,9,6,8,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128150⟩, True.intro⟩, step128151⟩, True.intro⟩, step128152⟩, True.intro⟩
  decide +kernel

theorem step70485 : Forces 13 101 10 [1,3,0,0,6,8,9,5,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step70486 : Forces 13 101 10 [1,3,0,0,6,8,0,5,9,7,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step128153 : Forces 13 101 11 [1,3,0,0,6,8,0,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step128154 : Forces 13 101 11 [1,3,10,0,6,8,0,5,0,7,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step128155 : Forces 13 101 11 [1,3,0,10,6,8,0,5,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step128156 : Forces 13 101 11 [1,3,0,0,6,8,10,5,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step293190 : Forces 13 101 13 [1,3,0,0,6,8,0,5,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step293191 : Forces 13 101 13 [1,3,12,0,6,8,0,5,10,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step293192 : Forces 13 101 13 [1,3,0,12,6,8,0,5,10,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step293193 : Forces 13 101 13 [1,3,0,0,6,8,12,5,10,7,9,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step202640 : Forces 13 101 12 [1,3,0,0,6,8,0,5,10,7,9,2] [] Required := by
  refine splitGap ?_ step293190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293191⟩, step293192⟩, True.intro⟩, True.intro⟩, step293193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128157 : Forces 13 101 11 [1,3,0,0,6,8,0,5,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step202640
  decide +kernel

theorem step70487 : Forces 13 101 10 [1,3,0,0,6,8,0,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step128153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128154⟩, step128155⟩, True.intro⟩, True.intro⟩, step128156⟩, True.intro⟩, step128157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32877 : Forces 13 101 9 [1,3,0,0,6,8,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step70482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70483⟩, step70484⟩, True.intro⟩, True.intro⟩, step70485⟩, True.intro⟩, step70486⟩, True.intro⟩, step70487⟩, True.intro⟩
  decide +kernel

theorem step70488 : Forces 13 101 10 [1,3,0,0,6,0,8,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step70489 : Forces 13 101 10 [1,3,9,0,6,0,8,5,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step128158 : Forces 13 101 11 [1,3,0,9,6,0,8,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128159 : Forces 13 101 11 [1,3,10,9,6,0,8,5,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step202641 : Forces 13 101 12 [1,3,0,9,6,10,8,5,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step202642 : Forces 13 101 12 [1,3,11,9,6,10,8,5,0,7,0,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step202643 : Forces 13 101 12 [1,3,0,9,6,10,8,5,11,7,0,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step202644 : Forces 13 101 12 [1,3,0,9,6,10,8,5,0,7,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step128160 : Forces 13 101 11 [1,3,0,9,6,10,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step202641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202643⟩, True.intro⟩, step202644⟩, True.intro⟩
  decide +kernel

theorem step128161 : Forces 13 101 11 [1,3,0,9,6,0,8,5,10,7,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step202645 : Forces 13 101 12 [1,3,0,9,6,0,8,5,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step202646 : Forces 13 101 12 [1,3,11,9,6,0,8,5,0,7,10,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step202647 : Forces 13 101 12 [1,3,0,9,6,11,8,5,0,7,10,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step202648 : Forces 13 101 12 [1,3,0,9,6,0,8,5,11,7,10,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step128162 : Forces 13 101 11 [1,3,0,9,6,0,8,5,0,7,10,2] [] Required := by
  refine splitGap ?_ step202645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202646⟩, True.intro⟩, True.intro⟩, step202647⟩, True.intro⟩, True.intro⟩, step202648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70490 : Forces 13 101 10 [1,3,0,9,6,0,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128159⟩, True.intro⟩, True.intro⟩, step128160⟩, True.intro⟩, True.intro⟩, step128161⟩, True.intro⟩, step128162⟩, True.intro⟩
  decide +kernel

theorem step128163 : Forces 13 101 11 [1,3,0,0,6,9,8,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step128164 : Forces 13 101 11 [1,3,10,0,6,9,8,5,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step202649 : Forces 13 101 12 [1,3,0,10,6,9,8,5,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step202650 : Forces 13 101 12 [1,3,11,10,6,9,8,5,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step202651 : Forces 13 101 12 [1,3,0,10,6,9,8,5,11,7,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step202652 : Forces 13 101 12 [1,3,0,10,6,9,8,5,0,7,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step128165 : Forces 13 101 11 [1,3,0,10,6,9,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step202649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202651⟩, True.intro⟩, step202652⟩, True.intro⟩
  decide +kernel

theorem step128166 : Forces 13 101 11 [1,3,0,0,6,9,8,5,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step128167 : Forces 13 101 11 [1,3,0,0,6,9,8,5,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step70491 : Forces 13 101 10 [1,3,0,0,6,9,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step128163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128164⟩, step128165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128166⟩, True.intro⟩, step128167⟩, True.intro⟩
  decide +kernel

theorem step70492 : Forces 13 101 10 [1,3,0,0,6,0,8,5,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step128168 : Forces 13 101 11 [1,3,0,0,6,0,8,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step128169 : Forces 13 101 11 [1,3,10,0,6,0,8,5,0,7,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step128170 : Forces 13 101 11 [1,3,0,10,6,0,8,5,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step128171 : Forces 13 101 11 [1,3,0,0,6,10,8,5,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step128172 : Forces 13 101 11 [1,3,0,0,6,0,8,5,10,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step70493 : Forces 13 101 10 [1,3,0,0,6,0,8,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step128168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128169⟩, step128170⟩, True.intro⟩, step128171⟩, True.intro⟩, True.intro⟩, step128172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32878 : Forces 13 101 9 [1,3,0,0,6,0,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step70488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70489⟩, step70490⟩, True.intro⟩, step70491⟩, True.intro⟩, True.intro⟩, step70492⟩, True.intro⟩, step70493⟩, True.intro⟩
  decide +kernel

theorem step32879 : Forces 13 101 9 [1,3,0,0,6,0,0,5,8,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step70494 : Forces 13 101 10 [1,3,0,0,6,0,0,5,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step70495 : Forces 13 101 10 [1,3,9,0,6,0,0,5,0,7,8,2] [] Required := by
  refine priced 9998 [(526,p 0xc98941344831468a41852082902),(1053,p 0xa9294113463142908),(1053,p 0x1294913463142908),(1052,p 0x1294913463142108)] ?_
  decide +kernel

theorem step70496 : Forces 13 101 10 [1,3,0,9,6,0,0,5,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step70497 : Forces 13 101 10 [1,3,0,0,6,9,0,5,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step202653 : Forces 13 101 12 [1,3,0,0,6,0,9,5,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step202654 : Forces 13 101 12 [1,3,11,0,6,0,9,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step202655 : Forces 13 101 12 [1,3,0,11,6,0,9,5,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step202656 : Forces 13 101 12 [1,3,0,0,6,11,9,5,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step202657 : Forces 13 101 12 [1,3,0,0,6,0,9,5,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step128173 : Forces 13 101 11 [1,3,0,0,6,0,9,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step202653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202654⟩, step202655⟩, True.intro⟩, step202656⟩, True.intro⟩, True.intro⟩, step202657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70498 : Forces 13 101 10 [1,3,0,0,6,0,9,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step128173
  decide +kernel

theorem step70499 : Forces 13 101 10 [1,3,0,0,6,0,0,5,9,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x2a990628d2c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step32880 : Forces 13 101 9 [1,3,0,0,6,0,0,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step70494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70495⟩, step70496⟩, True.intro⟩, step70497⟩, step70498⟩, True.intro⟩, step70499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14593 : Forces 13 101 8 [1,3,0,0,6,0,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step32874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32875⟩, step32876⟩, True.intro⟩, step32877⟩, step32878⟩, True.intro⟩, step32879⟩, True.intro⟩, step32880⟩, True.intro⟩
  decide +kernel

end Pure13L101
