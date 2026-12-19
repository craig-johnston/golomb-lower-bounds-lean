import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5339 : Forces 13 101 7 [1,0,0,0,0,2,0,0,4,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step58266 : Forces 13 101 10 [1,6,0,0,0,2,0,0,4,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110553 : Forces 13 101 11 [1,6,9,0,0,2,0,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step110554 : Forces 13 101 11 [1,6,9,10,0,2,0,0,4,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step177616 : Forces 13 101 12 [1,6,9,0,10,2,0,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step177617 : Forces 13 101 12 [1,6,9,11,10,2,0,0,4,0,5,3] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step406996 : Forces 13 101 15 [1,6,9,0,10,2,11,0,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step406997 : Forces 13 101 15 [1,6,9,14,10,2,11,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step406998 : Forces 13 101 15 [1,6,9,0,10,2,11,14,4,0,5,3] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step406999 : Forces 13 101 15 [1,6,9,0,10,2,11,0,4,14,5,3] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step355296 : Forces 13 101 14 [1,6,9,0,10,2,11,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step406996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406998⟩, True.intro⟩, step406999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265501 : Forces 13 101 13 [1,6,9,0,10,2,11,0,4,0,5,3] [] Required := by
  refine advance 5 7 ?_ step355296
  decide +kernel

theorem step177618 : Forces 13 101 12 [1,6,9,0,10,2,11,0,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step265501
  decide +kernel

theorem step177619 : Forces 13 101 12 [1,6,9,0,10,2,0,11,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step177620 : Forces 13 101 12 [1,6,9,0,10,2,0,0,4,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step110555 : Forces 13 101 11 [1,6,9,0,10,2,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step177616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177617⟩, True.intro⟩, True.intro⟩, step177618⟩, step177619⟩, True.intro⟩, step177620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177621 : Forces 13 101 12 [1,6,9,0,0,2,10,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step177622 : Forces 13 101 12 [1,6,9,11,0,2,10,0,4,0,5,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step407000 : Forces 13 101 15 [1,6,9,0,11,2,10,0,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407001 : Forces 13 101 15 [1,6,9,14,11,2,10,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step407002 : Forces 13 101 15 [1,6,9,0,11,2,10,14,4,0,5,3] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step407003 : Forces 13 101 15 [1,6,9,0,11,2,10,0,4,14,5,3] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step355297 : Forces 13 101 14 [1,6,9,0,11,2,10,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step407000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407002⟩, True.intro⟩, step407003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265502 : Forces 13 101 13 [1,6,9,0,11,2,10,0,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step355297
  decide +kernel

theorem step177623 : Forces 13 101 12 [1,6,9,0,11,2,10,0,4,0,5,3] [] Required := by
  refine advance 5 7 ?_ step265502
  decide +kernel

theorem step177624 : Forces 13 101 12 [1,6,9,0,0,2,10,11,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step177625 : Forces 13 101 12 [1,6,9,0,0,2,10,0,4,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step110556 : Forces 13 101 11 [1,6,9,0,0,2,10,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step177621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177622⟩, step177623⟩, True.intro⟩, True.intro⟩, step177624⟩, True.intro⟩, step177625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177626 : Forces 13 101 12 [1,6,9,0,0,2,0,10,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step265503 : Forces 13 101 13 [1,6,9,11,0,2,0,10,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265504 : Forces 13 101 13 [1,6,9,11,12,2,0,10,4,0,5,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step265505 : Forces 13 101 13 [1,6,9,11,0,2,12,10,4,0,5,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step265506 : Forces 13 101 13 [1,6,9,11,0,2,0,10,4,12,5,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step177627 : Forces 13 101 12 [1,6,9,11,0,2,0,10,4,0,5,3] [] Required := by
  refine splitGap ?_ step265503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265504⟩, True.intro⟩, step265505⟩, True.intro⟩, True.intro⟩, step265506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265507 : Forces 13 101 13 [1,6,9,0,11,2,0,10,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step265508 : Forces 13 101 13 [1,6,9,12,11,2,0,10,4,0,5,3] [] Required := by
  refine priced 10003 [(303,p 0xc98a48c520992730939439c8),(758,p 0x64c52462904c939841ca),(454,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step265509 : Forces 13 101 13 [1,6,9,0,11,2,12,10,4,0,5,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step265510 : Forces 13 101 13 [1,6,9,0,11,2,0,10,4,12,5,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step177628 : Forces 13 101 12 [1,6,9,0,11,2,0,10,4,0,5,3] [] Required := by
  refine splitGap ?_ step265507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265508⟩, True.intro⟩, True.intro⟩, step265509⟩, True.intro⟩, True.intro⟩, step265510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177629 : Forces 13 101 12 [1,6,9,0,0,2,11,10,4,0,5,3] [] Required := by
  refine priced 20 [(1,p 0x3262922d482268841842082102),(2,p 0x1931491e68841842082102),(2,p 0x1a2108)] ?_
  decide +kernel

theorem step177630 : Forces 13 101 12 [1,6,9,0,0,2,0,10,4,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step110557 : Forces 13 101 11 [1,6,9,0,0,2,0,10,4,0,5,3] [] Required := by
  refine splitGap ?_ step177626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177627⟩, step177628⟩, True.intro⟩, step177629⟩, True.intro⟩, True.intro⟩, step177630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110558 : Forces 13 101 11 [1,6,9,0,0,2,0,0,4,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step58267 : Forces 13 101 10 [1,6,9,0,0,2,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step110553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110554⟩, step110555⟩, True.intro⟩, step110556⟩, step110557⟩, True.intro⟩, step110558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110559 : Forces 13 101 11 [1,6,0,9,0,2,0,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110560 : Forces 13 101 11 [1,6,10,9,0,2,0,0,4,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step177631 : Forces 13 101 12 [1,6,0,9,10,2,0,0,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step177632 : Forces 13 101 12 [1,6,11,9,10,2,0,0,4,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step407004 : Forces 13 101 15 [1,6,0,9,10,2,11,0,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step407005 : Forces 13 101 15 [1,6,14,9,10,2,11,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step407006 : Forces 13 101 15 [1,6,0,9,10,2,11,14,4,0,5,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40a51c528c3c618830c2)] ?_
  decide +kernel

theorem step407007 : Forces 13 101 15 [1,6,0,9,10,2,11,0,4,14,5,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step355298 : Forces 13 101 14 [1,6,0,9,10,2,11,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step407004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407006⟩, True.intro⟩, step407007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265511 : Forces 13 101 13 [1,6,0,9,10,2,11,0,4,0,5,3] [] Required := by
  refine advance 5 7 ?_ step355298
  decide +kernel

theorem step177633 : Forces 13 101 12 [1,6,0,9,10,2,11,0,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step265511
  decide +kernel

theorem step177634 : Forces 13 101 12 [1,6,0,9,10,2,0,11,4,0,5,3] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c520a92730939439c834618830c2),(536,p 0xc98a48c520992730839439c834418820c2),(178,p 0x64c52462904c939839ca34418820c2)] ?_
  decide +kernel

theorem step177635 : Forces 13 101 12 [1,6,0,9,10,2,0,0,4,11,5,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step110561 : Forces 13 101 11 [1,6,0,9,10,2,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step177631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177633⟩, step177634⟩, True.intro⟩, step177635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110562 : Forces 13 101 11 [1,6,0,9,0,2,10,0,4,0,5,3] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e394834418820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step177636 : Forces 13 101 12 [1,6,0,9,0,2,0,10,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265512 : Forces 13 101 13 [1,6,11,9,0,2,0,10,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265513 : Forces 13 101 13 [1,6,11,9,12,2,0,10,4,0,5,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step265514 : Forces 13 101 13 [1,6,11,9,0,2,12,10,4,0,5,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step265515 : Forces 13 101 13 [1,6,11,9,0,2,0,10,4,12,5,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step177637 : Forces 13 101 12 [1,6,11,9,0,2,0,10,4,0,5,3] [] Required := by
  refine splitGap ?_ step265512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265513⟩, True.intro⟩, step265514⟩, True.intro⟩, True.intro⟩, step265515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177638 : Forces 13 101 12 [1,6,0,9,11,2,0,10,4,0,5,3] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c520a92730939439c834618830c2),(536,p 0xc98a48c520992730839439c834418820c2),(178,p 0x64c52462904c939839ca34418820c2)] ?_
  decide +kernel

theorem step177639 : Forces 13 101 12 [1,6,0,9,0,2,11,10,4,0,5,3] [] Required := by
  refine priced 9997 [(270,p 0xc98a48c520528e29462649483c618830c2),(901,p 0x32629229481e314824418820c2),(180,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step177640 : Forces 13 101 12 [1,6,0,9,0,2,0,10,4,11,5,3] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step110563 : Forces 13 101 11 [1,6,0,9,0,2,0,10,4,0,5,3] [] Required := by
  refine splitGap ?_ step177636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177637⟩, True.intro⟩, step177638⟩, True.intro⟩, step177639⟩, True.intro⟩, True.intro⟩, step177640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110564 : Forces 13 101 11 [1,6,0,9,0,2,0,0,4,10,5,3] [] Required := by
  refine priced 10 [(1,p 0x5d120e61e314824418820c2),(1,p 0x4d120e61e314824318818c2)] ?_
  decide +kernel

theorem step58268 : Forces 13 101 10 [1,6,0,9,0,2,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step110559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110560⟩, True.intro⟩, step110561⟩, True.intro⟩, step110562⟩, step110563⟩, True.intro⟩, step110564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110565 : Forces 13 101 11 [1,6,0,0,9,2,0,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step265516 : Forces 13 101 13 [1,6,10,0,9,2,0,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step265517 : Forces 13 101 13 [1,6,10,12,9,2,0,0,4,0,5,3] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step355299 : Forces 13 101 14 [1,6,10,0,9,2,12,0,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step355300 : Forces 13 101 14 [1,6,10,13,9,2,12,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step355301 : Forces 13 101 14 [1,6,10,0,9,2,12,13,4,0,5,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step355302 : Forces 13 101 14 [1,6,10,0,9,2,12,0,4,13,5,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step265518 : Forces 13 101 13 [1,6,10,0,9,2,12,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step355299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355301⟩, True.intro⟩, step355302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265519 : Forces 13 101 13 [1,6,10,0,9,2,0,12,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step265520 : Forces 13 101 13 [1,6,10,0,9,2,0,0,4,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step177641 : Forces 13 101 12 [1,6,10,0,9,2,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step265516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265517⟩, True.intro⟩, True.intro⟩, step265518⟩, step265519⟩, True.intro⟩, step265520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110566 : Forces 13 101 11 [1,6,10,0,9,2,0,0,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step177641
  decide +kernel

theorem step265521 : Forces 13 101 13 [1,6,0,10,9,2,0,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step265522 : Forces 13 101 13 [1,6,12,10,9,2,0,0,4,0,5,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step355303 : Forces 13 101 14 [1,6,0,10,9,2,12,0,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step355304 : Forces 13 101 14 [1,6,13,10,9,2,12,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step355305 : Forces 13 101 14 [1,6,0,10,9,2,12,13,4,0,5,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a40a51c528c3c618830c2),(2,p 0x64c524529024418820c2)] ?_
  decide +kernel

theorem step355306 : Forces 13 101 14 [1,6,0,10,9,2,12,0,4,13,5,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step265523 : Forces 13 101 13 [1,6,0,10,9,2,12,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step355303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355305⟩, True.intro⟩, step355306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265524 : Forces 13 101 13 [1,6,0,10,9,2,0,12,4,0,5,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730939439c834618830c2),(1,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step265525 : Forces 13 101 13 [1,6,0,10,9,2,0,0,4,12,5,3] [] Required := by
  refine collision 3 6 8 11 21 ?_
  decide +kernel

theorem step177642 : Forces 13 101 12 [1,6,0,10,9,2,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step265521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265523⟩, step265524⟩, True.intro⟩, step265525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110567 : Forces 13 101 11 [1,6,0,10,9,2,0,0,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step177642
  decide +kernel

theorem step355307 : Forces 13 101 14 [1,6,0,0,9,2,10,0,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step407008 : Forces 13 101 15 [1,6,13,0,9,2,10,0,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step433430 : Forces 13 101 16 [1,6,13,14,9,2,10,0,4,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433431 : Forces 13 101 16 [1,6,13,14,9,2,10,15,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step433432 : Forces 13 101 16 [1,6,13,14,9,2,10,0,4,15,5,3] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step407009 : Forces 13 101 15 [1,6,13,14,9,2,10,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step433430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433431⟩, True.intro⟩, step433432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433433 : Forces 13 101 16 [1,6,13,0,9,2,10,14,4,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433434 : Forces 13 101 16 [1,6,13,15,9,2,10,14,4,0,5,3] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step433435 : Forces 13 101 16 [1,6,13,0,9,2,10,14,4,15,5,3] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step407010 : Forces 13 101 15 [1,6,13,0,9,2,10,14,4,0,5,3] [] Required := by
  refine splitGap ?_ step433433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407011 : Forces 13 101 15 [1,6,13,0,9,2,10,0,4,14,5,3] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step355308 : Forces 13 101 14 [1,6,13,0,9,2,10,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step407008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407010⟩, True.intro⟩, step407011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407012 : Forces 13 101 15 [1,6,0,13,9,2,10,0,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step407013 : Forces 13 101 15 [1,6,14,13,9,2,10,0,4,0,5,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step407014 : Forces 13 101 15 [1,6,0,13,9,2,10,14,4,0,5,3] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step407015 : Forces 13 101 15 [1,6,0,13,9,2,10,0,4,14,5,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step355309 : Forces 13 101 14 [1,6,0,13,9,2,10,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step407012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407014⟩, True.intro⟩, step407015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355310 : Forces 13 101 14 [1,6,0,0,9,2,10,13,4,0,5,3] [] Required := by
  refine priced 5000 [(242,p 0xc98a48c520628e314614a2933c718838c2),(161,p 0x19314914a40d24318818c2)] ?_
  decide +kernel

theorem step355311 : Forces 13 101 14 [1,6,0,0,9,2,10,0,4,13,5,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step265526 : Forces 13 101 13 [1,6,0,0,9,2,10,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step355307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355308⟩, step355309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355310⟩, True.intro⟩, step355311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177643 : Forces 13 101 12 [1,6,0,0,9,2,10,0,4,0,5,3] [] Required := by
  refine advance 5 7 ?_ step265526
  decide +kernel

theorem step110568 : Forces 13 101 11 [1,6,0,0,9,2,10,0,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step177643
  decide +kernel

theorem step265527 : Forces 13 101 13 [1,6,0,0,9,2,0,10,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step355312 : Forces 13 101 14 [1,6,12,0,9,2,0,10,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355313 : Forces 13 101 14 [1,6,12,13,9,2,0,10,4,0,5,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step355314 : Forces 13 101 14 [1,6,12,0,9,2,13,10,4,0,5,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52078c41842082102)] ?_
  decide +kernel

theorem step355315 : Forces 13 101 14 [1,6,12,0,9,2,0,10,4,13,5,3] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step265528 : Forces 13 101 13 [1,6,12,0,9,2,0,10,4,0,5,3] [] Required := by
  refine splitGap ?_ step355312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355313⟩, True.intro⟩, True.intro⟩, step355314⟩, True.intro⟩, True.intro⟩, step355315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265529 : Forces 13 101 13 [1,6,0,12,9,2,0,10,4,0,5,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730939439c834618830c2),(1,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step265530 : Forces 13 101 13 [1,6,0,0,9,2,12,10,4,0,5,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step265531 : Forces 13 101 13 [1,6,0,0,9,2,0,10,4,12,5,3] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step177644 : Forces 13 101 12 [1,6,0,0,9,2,0,10,4,0,5,3] [] Required := by
  refine splitGap ?_ step265527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265528⟩, step265529⟩, True.intro⟩, True.intro⟩, step265530⟩, True.intro⟩, True.intro⟩, step265531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110569 : Forces 13 101 11 [1,6,0,0,9,2,0,10,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step177644
  decide +kernel

theorem step110570 : Forces 13 101 11 [1,6,0,0,9,2,0,0,4,10,5,3] [] Required := by
  refine priced 10005 [(541,p 0x65528e612728f34618830c2),(270,p 0x55120e60e728d24318818c2),(540,p 0x4cf1ce60e728d1c318818c2),(271,p 0x2678e73091c318818c2)] ?_
  decide +kernel

theorem step58269 : Forces 13 101 10 [1,6,0,0,9,2,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step110565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110566⟩, step110567⟩, True.intro⟩, True.intro⟩, step110568⟩, step110569⟩, True.intro⟩, step110570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110571 : Forces 13 101 11 [1,6,0,0,0,2,9,0,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step265532 : Forces 13 101 13 [1,6,10,0,0,2,9,0,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step265533 : Forces 13 101 13 [1,6,10,12,0,2,9,0,4,0,5,3] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c3c72902946),(834,p 0x193149264a0e25061e3148)] ?_
  decide +kernel

theorem step355316 : Forces 13 101 14 [1,6,10,0,12,2,9,0,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step355317 : Forces 13 101 14 [1,6,10,13,12,2,9,0,4,0,5,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step355318 : Forces 13 101 14 [1,6,10,0,12,2,9,13,4,0,5,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step355319 : Forces 13 101 14 [1,6,10,0,12,2,9,0,4,13,5,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step265534 : Forces 13 101 13 [1,6,10,0,12,2,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step355316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355318⟩, True.intro⟩, step355319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265535 : Forces 13 101 13 [1,6,10,0,0,2,9,12,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step265536 : Forces 13 101 13 [1,6,10,0,0,2,9,0,4,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step177645 : Forces 13 101 12 [1,6,10,0,0,2,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step265532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265533⟩, step265534⟩, True.intro⟩, True.intro⟩, step265535⟩, True.intro⟩, step265536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110572 : Forces 13 101 11 [1,6,10,0,0,2,9,0,4,0,5,3] [] Required := by
  refine advance 5 7 ?_ step177645
  decide +kernel

theorem step110573 : Forces 13 101 11 [1,6,0,10,0,2,9,0,4,0,5,3] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e394834418820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step355320 : Forces 13 101 14 [1,6,0,0,10,2,9,0,4,0,5,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step407016 : Forces 13 101 15 [1,6,13,0,10,2,9,0,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step433436 : Forces 13 101 16 [1,6,13,14,10,2,9,0,4,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433437 : Forces 13 101 16 [1,6,13,14,10,2,9,15,4,0,5,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step433438 : Forces 13 101 16 [1,6,13,14,10,2,9,0,4,15,5,3] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step407017 : Forces 13 101 15 [1,6,13,14,10,2,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step433436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433437⟩, True.intro⟩, step433438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433439 : Forces 13 101 16 [1,6,13,0,10,2,9,14,4,0,5,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433440 : Forces 13 101 16 [1,6,13,15,10,2,9,14,4,0,5,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step433441 : Forces 13 101 16 [1,6,13,0,10,2,9,14,4,15,5,3] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step407018 : Forces 13 101 15 [1,6,13,0,10,2,9,14,4,0,5,3] [] Required := by
  refine splitGap ?_ step433439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407019 : Forces 13 101 15 [1,6,13,0,10,2,9,0,4,14,5,3] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step355321 : Forces 13 101 14 [1,6,13,0,10,2,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step407016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407018⟩, True.intro⟩, step407019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407020 : Forces 13 101 15 [1,6,0,13,10,2,9,0,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step407021 : Forces 13 101 15 [1,6,14,13,10,2,9,0,4,0,5,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step407022 : Forces 13 101 15 [1,6,0,13,10,2,9,14,4,0,5,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step407023 : Forces 13 101 15 [1,6,0,13,10,2,9,0,4,14,5,3] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step355322 : Forces 13 101 14 [1,6,0,13,10,2,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step407020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407022⟩, True.intro⟩, step407023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355323 : Forces 13 101 14 [1,6,0,0,10,2,9,13,4,0,5,3] [] Required := by
  refine priced 5000 [(242,p 0xc98a48c520628e314614a2933c718838c2),(161,p 0x19314914a40d24318818c2)] ?_
  decide +kernel

theorem step355324 : Forces 13 101 14 [1,6,0,0,10,2,9,0,4,13,5,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step265537 : Forces 13 101 13 [1,6,0,0,10,2,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step355320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355321⟩, step355322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355323⟩, True.intro⟩, step355324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177646 : Forces 13 101 12 [1,6,0,0,10,2,9,0,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step265537
  decide +kernel

theorem step110574 : Forces 13 101 11 [1,6,0,0,10,2,9,0,4,0,5,3] [] Required := by
  refine advance 5 7 ?_ step177646
  decide +kernel

theorem step110575 : Forces 13 101 11 [1,6,0,0,0,2,9,10,4,0,5,3] [] Required := by
  refine priced 9999 [(119,p 0x19314918a40c51c628c5533c718838c2),(1071,p 0x64c524529044d24418820c2),(596,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step110576 : Forces 13 101 11 [1,6,0,0,0,2,9,0,4,10,5,3] [] Required := by
  refine priced 9999 [(1333,p 0x54941c4a0c3cf24418820c2),(667,p 0x42103c91c318818c2)] ?_
  decide +kernel

theorem step58270 : Forces 13 101 10 [1,6,0,0,0,2,9,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step110571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110572⟩, step110573⟩, step110574⟩, True.intro⟩, True.intro⟩, step110575⟩, True.intro⟩, step110576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110577 : Forces 13 101 11 [1,6,0,0,0,2,0,9,4,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step177647 : Forces 13 101 12 [1,6,10,0,0,2,0,9,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step265538 : Forces 13 101 13 [1,6,10,11,0,2,0,9,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265539 : Forces 13 101 13 [1,6,10,11,12,2,0,9,4,0,5,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730939439c8),(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step265540 : Forces 13 101 13 [1,6,10,11,0,2,12,9,4,0,5,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step265541 : Forces 13 101 13 [1,6,10,11,0,2,0,9,4,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step177648 : Forces 13 101 12 [1,6,10,11,0,2,0,9,4,0,5,3] [] Required := by
  refine splitGap ?_ step265538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265539⟩, True.intro⟩, step265540⟩, True.intro⟩, True.intro⟩, step265541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177649 : Forces 13 101 12 [1,6,10,0,11,2,0,9,4,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step177650 : Forces 13 101 12 [1,6,10,0,0,2,11,9,4,0,5,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step177651 : Forces 13 101 12 [1,6,10,0,0,2,0,9,4,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step110578 : Forces 13 101 11 [1,6,10,0,0,2,0,9,4,0,5,3] [] Required := by
  refine splitGap ?_ step177647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177648⟩, step177649⟩, True.intro⟩, step177650⟩, True.intro⟩, True.intro⟩, step177651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177652 : Forces 13 101 12 [1,6,0,10,0,2,0,9,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265542 : Forces 13 101 13 [1,6,11,10,0,2,0,9,4,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265543 : Forces 13 101 13 [1,6,11,10,12,2,0,9,4,0,5,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730939439c8),(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step265544 : Forces 13 101 13 [1,6,11,10,0,2,12,9,4,0,5,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step265545 : Forces 13 101 13 [1,6,11,10,0,2,0,9,4,12,5,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step177653 : Forces 13 101 12 [1,6,11,10,0,2,0,9,4,0,5,3] [] Required := by
  refine splitGap ?_ step265542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265543⟩, True.intro⟩, step265544⟩, True.intro⟩, True.intro⟩, step265545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177654 : Forces 13 101 12 [1,6,0,10,11,2,0,9,4,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step177655 : Forces 13 101 12 [1,6,0,10,0,2,11,9,4,0,5,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step177656 : Forces 13 101 12 [1,6,0,10,0,2,0,9,4,11,5,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110579 : Forces 13 101 11 [1,6,0,10,0,2,0,9,4,0,5,3] [] Required := by
  refine splitGap ?_ step177652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177653⟩, True.intro⟩, step177654⟩, True.intro⟩, step177655⟩, True.intro⟩, True.intro⟩, step177656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177657 : Forces 13 101 12 [1,6,0,0,10,2,0,9,4,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step407024 : Forces 13 101 15 [1,6,11,0,10,2,0,9,4,0,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step407025 : Forces 13 101 15 [1,6,11,14,10,2,0,9,4,0,5,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step407026 : Forces 13 101 15 [1,6,11,0,10,2,14,9,4,0,5,3] [] Required := by
  refine priced 9997 [(345,p 0x326292314814a38a51878c41862083102),(689,p 0xc98a48c52068c41842082102)] ?_
  decide +kernel

theorem step407027 : Forces 13 101 15 [1,6,11,0,10,2,0,9,4,14,5,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step355325 : Forces 13 101 14 [1,6,11,0,10,2,0,9,4,0,5,3] [] Required := by
  refine splitGap ?_ step407024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407025⟩, True.intro⟩, True.intro⟩, step407026⟩, True.intro⟩, True.intro⟩, step407027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265546 : Forces 13 101 13 [1,6,11,0,10,2,0,9,4,0,5,3] [] Required := by
  refine advance 7 9 ?_ step355325
  decide +kernel

theorem step177658 : Forces 13 101 12 [1,6,11,0,10,2,0,9,4,0,5,3] [] Required := by
  refine advance 4 6 ?_ step265546
  decide +kernel

theorem step177659 : Forces 13 101 12 [1,6,0,11,10,2,0,9,4,0,5,3] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c520a92730939439c834618830c2),(536,p 0xc98a48c520992730839439c834418820c2),(178,p 0x64c52462904c939839ca34418820c2)] ?_
  decide +kernel

theorem step177660 : Forces 13 101 12 [1,6,0,0,10,2,11,9,4,0,5,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step177661 : Forces 13 101 12 [1,6,0,0,10,2,0,9,4,11,5,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step110580 : Forces 13 101 11 [1,6,0,0,10,2,0,9,4,0,5,3] [] Required := by
  refine splitGap ?_ step177657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177658⟩, step177659⟩, True.intro⟩, True.intro⟩, step177660⟩, True.intro⟩, True.intro⟩, step177661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110581 : Forces 13 101 11 [1,6,0,0,0,2,10,9,4,0,5,3] [] Required := by
  refine priced 9999 [(119,p 0x19314918a40c51c628c5533c718838c2),(1071,p 0x64c524529044d24418820c2),(596,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step110582 : Forces 13 101 11 [1,6,0,0,0,2,0,9,4,10,5,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58271 : Forces 13 101 10 [1,6,0,0,0,2,0,9,4,0,5,3] [] Required := by
  refine splitGap ?_ step110577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110578⟩, step110579⟩, step110580⟩, True.intro⟩, step110581⟩, True.intro⟩, True.intro⟩, step110582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58272 : Forces 13 101 10 [1,6,0,0,0,2,0,0,4,9,5,3] [] Required := by
  refine priced 99 [(5,p 0xca641cc3cd24418820c2),(7,p 0x9a641cc3cd24418820c2),(3,p 0x9a241cc3cd1c318818c2),(6,p 0x99e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step26756 : Forces 13 101 9 [1,6,0,0,0,2,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step58266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58267⟩, step58268⟩, step58269⟩, True.intro⟩, step58270⟩, step58271⟩, True.intro⟩, step58272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12213 : Forces 13 101 8 [1,6,0,0,0,2,0,0,4,0,5,3] [] Required := by
  refine advance 10 12 ?_ step26756
  decide +kernel

theorem step5340 : Forces 13 101 7 [1,6,0,0,0,2,0,0,4,0,5,3] [] Required := by
  refine advance 0 2 ?_ step12213
  decide +kernel

theorem step12214 : Forces 13 101 8 [1,0,6,0,0,2,0,0,4,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step12215 : Forces 13 101 8 [1,7,6,0,0,2,0,0,4,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12216 : Forces 13 101 8 [1,0,6,7,0,2,0,0,4,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x32629255324e61e314818a3122082)] ?_
  decide +kernel

theorem step12217 : Forces 13 101 8 [1,0,6,0,7,2,0,0,4,0,5,3] [] Required := by
  refine priced 50 [(2,p 0x32629265528e612728f1c831a3082),(2,p 0x3262925d324e610728d1883122082),(2,p 0x3262924d11ce60e728b10830e1882),(5,p 0xa1082)] ?_
  decide +kernel

theorem step12218 : Forces 13 101 8 [1,0,6,0,0,2,7,0,4,0,5,3] [] Required := by
  refine priced 10000 [(526,p 0x32629254941c4a0c44f1883122082),(527,p 0x3262924c941c4a0c3cd1083122082),(526,p 0x3262924c941c420c3cd10830e1882),(789,p 0xa1082)] ?_
  decide +kernel

theorem step12219 : Forces 13 101 8 [1,0,6,0,0,2,0,7,4,0,5,3] [] Required := by
  refine priced 9999 [(270,p 0x32629231482a49cc4d11c831a3082),(811,p 0x32629231482649cc44d1483122082),(270,p 0x10840a1082),(946,p 0xa1082)] ?_
  decide +kernel

theorem step12220 : Forces 13 101 8 [1,0,6,0,0,2,0,0,4,7,5,3] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4d11c831a3082),(128,p 0xcae59cc45118831a3082),(45,p 0xcaa51cc44f18831a3082),(21,p 0xca241cc44f1883122082),(12,p 0xca241cc44d1083122082),(145,p 0xca241cc3cd1083122082),(762,p 0xaa241cc3cd1083122082),(21,p 0xaa241cc3cd10830e1882),(157,p 0x2a890730f18840e1882),(20,p 0x26890730f18840e1882),(140,p 0x22890730f18840e1882),(66,p 0x22890730d10840e1882),(140,p 0x2278e730d10840e1882)] ?_
  decide +kernel

theorem step5341 : Forces 13 101 7 [1,0,6,0,0,2,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step12214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12215⟩, True.intro⟩, step12216⟩, step12217⟩, True.intro⟩, step12218⟩, step12219⟩, True.intro⟩, step12220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5342 : Forces 13 101 7 [1,0,0,6,0,2,0,0,4,0,5,3] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082)] ?_
  decide +kernel

theorem step5343 : Forces 13 101 7 [1,0,0,0,6,2,0,0,4,0,5,3] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step5344 : Forces 13 101 7 [1,0,0,0,0,2,6,0,4,0,5,3] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step5345 : Forces 13 101 7 [1,0,0,0,0,2,0,6,4,0,5,3] [] Required := by
  refine priced 80 [(1,p 0x64c524629064b3989a679a3082),(1,p 0x64c52462905ca3989a269a3082),(6,p 0x64c52462904c939889a6922082),(2,p 0x1238a1082),(5,p 0x38a1082),(2,p 0xa1082)] ?_
  decide +kernel

theorem step5346 : Forces 13 101 7 [1,0,0,0,0,2,0,0,4,6,5,3] [] Required := by
  refine priced 9997 [(45,p 0x195cb3989a279a3082),(128,p 0x195cb3988a269a3082),(45,p 0x1954a39889e69a3082),(21,p 0x1944839889e6922082),(12,p 0x1944839889a4922082),(145,p 0x1944839879a4922082),(762,p 0x1544839879a4922082),(21,p 0x1544839879a48e1882),(157,p 0x1544839879a38e1882),(20,p 0x1344839879a38e1882),(140,p 0x1144839879a38e1882),(66,p 0x1144839869238e1882),(140,p 0x113c739869238e1882)] ?_
  decide +kernel

theorem step1996 : Forces 13 101 6 [1,0,0,0,0,2,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step5339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5340⟩, step5341⟩, step5342⟩, step5343⟩, True.intro⟩, step5344⟩, step5345⟩, True.intro⟩, step5346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1997 : Forces 13 101 6 [1,0,0,0,0,2,0,0,0,4,0,3] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594c939889e5962882),(1,p 0x3262d46534c839879a4922082),(1,p 0x3262d44d344739869638e1882)] ?_
  decide +kernel

end Pure13L101
