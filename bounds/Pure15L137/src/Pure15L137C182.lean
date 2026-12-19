import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5890 : Forces 15 137 11 [1,3,0,0,0,8,0,0,6,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa49cc44f34518828c2),(2,p 0x3a73165cb524aa641cc3cd24418820c2),(2,p 0x731854a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step13557 : Forces 15 137 12 [1,3,10,0,0,8,0,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e62278c41852082902),(2,p 0x1d398b2e5a9255320e61e68841842082102),(2,p 0x398c2a52924d11ce61a2108)] ?_
  decide +kernel

theorem step13558 : Forces 15 137 12 [1,3,10,11,0,8,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xe9cc59d31492ea92730f18a40c51862883142),(1,p 0xe9cc5992d492e992730f18a40c51852882942),(2,p 0x1d398b2e5a9255320e61e3148),(1,p 0x1d318b2e5a925511ce61a2948)] ?_
  decide +kernel

theorem step24254 : Forces 15 137 13 [1,3,10,0,11,8,0,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step24255 : Forces 15 137 13 [1,3,10,12,11,8,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step39696 : Forces 15 137 16 [1,3,10,0,11,8,12,0,6,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39697 : Forces 15 137 16 [1,3,10,15,11,8,12,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41377 : Forces 15 137 17 [1,3,10,0,11,8,12,15,6,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41378 : Forces 15 137 17 [1,3,10,16,11,8,12,15,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 27 ?_
  decide +kernel

theorem step41379 : Forces 15 137 17 [1,3,10,0,11,8,12,15,6,16,9,0,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step41380 : Forces 15 137 17 [1,3,10,0,11,8,12,15,6,0,9,16,5,2] [] Required := by
  refine collision 7 9 11 13 21 ?_
  decide +kernel

theorem step39698 : Forces 15 137 16 [1,3,10,0,11,8,12,15,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41379⟩, True.intro⟩, step41380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39699 : Forces 15 137 16 [1,3,10,0,11,8,12,0,6,15,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc4972d0712830941478c41862083102),(1,p 0xc6304210)] ?_
  decide +kernel

theorem step39700 : Forces 15 137 16 [1,3,10,0,11,8,12,0,6,0,9,15,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step37150 : Forces 15 137 15 [1,3,10,0,11,8,12,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39698⟩, True.intro⟩, step39699⟩, True.intro⟩, step39700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32444 : Forces 15 137 14 [1,3,10,0,11,8,12,0,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37150
  decide +kernel

theorem step24256 : Forces 15 137 13 [1,3,10,0,11,8,12,0,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32444
  decide +kernel

theorem step39701 : Forces 15 137 16 [1,3,10,0,11,8,0,12,6,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39702 : Forces 15 137 16 [1,3,10,15,11,8,0,12,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41381 : Forces 15 137 17 [1,3,10,0,11,8,15,12,6,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41382 : Forces 15 137 17 [1,3,10,16,11,8,15,12,6,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 27 ?_
  decide +kernel

theorem step41383 : Forces 15 137 17 [1,3,10,0,11,8,15,12,6,16,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 34 ?_
  decide +kernel

theorem step41384 : Forces 15 137 17 [1,3,10,0,11,8,15,12,6,0,9,16,5,2] [] Required := by
  refine collision 5 7 11 14 23 ?_
  decide +kernel

theorem step39703 : Forces 15 137 16 [1,3,10,0,11,8,15,12,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41383⟩, True.intro⟩, step41384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39704 : Forces 15 137 16 [1,3,10,0,11,8,0,12,6,15,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e624a94730939478c41862083102),(1,p 0xc63039ce)] ?_
  decide +kernel

theorem step41385 : Forces 15 137 17 [1,3,10,0,11,8,0,12,6,0,9,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe98a48b520a92730839478c41852082902),(2,p 0xb96a48a520990730739468841842082102),(2,p 0x2a52924473982108)] ?_
  decide +kernel

theorem step41386 : Forces 15 137 17 [1,3,10,16,11,8,0,12,6,0,9,15,5,2] [] Required := by
  refine collision 1 4 10 13 29 ?_
  decide +kernel

theorem step41387 : Forces 15 137 17 [1,3,10,0,11,8,16,12,6,0,9,15,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step41388 : Forces 15 137 17 [1,3,10,0,11,8,0,12,6,16,9,15,5,2] [] Required := by
  refine collision 8 10 11 14 22 ?_
  decide +kernel

theorem step39705 : Forces 15 137 16 [1,3,10,0,11,8,0,12,6,0,9,15,5,2] [] Required := by
  refine splitGap ?_ step41385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41386⟩, True.intro⟩, True.intro⟩, step41387⟩, True.intro⟩, True.intro⟩, step41388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37151 : Forces 15 137 15 [1,3,10,0,11,8,0,12,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39702⟩, True.intro⟩, True.intro⟩, step39703⟩, True.intro⟩, True.intro⟩, step39704⟩, True.intro⟩, step39705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32445 : Forces 15 137 14 [1,3,10,0,11,8,0,12,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37151
  decide +kernel

theorem step24257 : Forces 15 137 13 [1,3,10,0,11,8,0,12,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32445
  decide +kernel

theorem step24258 : Forces 15 137 13 [1,3,10,0,11,8,0,0,6,12,9,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e62c731439892ea92730939478c41862083102),(370,p 0x1cc6134473982108)] ?_
  decide +kernel

theorem step24259 : Forces 15 137 13 [1,3,10,0,11,8,0,0,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13559 : Forces 15 137 12 [1,3,10,0,11,8,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24255⟩, True.intro⟩, True.intro⟩, step24256⟩, step24257⟩, True.intro⟩, step24258⟩, True.intro⟩, step24259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24260 : Forces 15 137 13 [1,3,10,0,0,8,11,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step24261 : Forces 15 137 13 [1,3,10,12,0,8,11,0,6,0,9,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x74e62ce9ca4972d071483131ca40e51872883942),(1087,p 0xe9cc5972d492a4a0e21061e3148),(218,p 0x74c62cb96a49321071e2948)] ?_
  decide +kernel

theorem step39706 : Forces 15 137 16 [1,3,10,0,12,8,11,0,6,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39707 : Forces 15 137 16 [1,3,10,15,12,8,11,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41389 : Forces 15 137 17 [1,3,10,0,12,8,11,15,6,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41390 : Forces 15 137 17 [1,3,10,16,12,8,11,15,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step41391 : Forces 15 137 17 [1,3,10,0,12,8,11,15,6,16,9,0,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step41392 : Forces 15 137 17 [1,3,10,0,12,8,11,15,6,0,9,16,5,2] [] Required := by
  refine collision 7 9 11 13 21 ?_
  decide +kernel

theorem step39708 : Forces 15 137 16 [1,3,10,0,12,8,11,15,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41391⟩, True.intro⟩, step41392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39709 : Forces 15 137 16 [1,3,10,0,12,8,11,0,6,15,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc4972d0714830941478c41862083102)] ?_
  decide +kernel

theorem step39710 : Forces 15 137 16 [1,3,10,0,12,8,11,0,6,0,9,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step37152 : Forces 15 137 15 [1,3,10,0,12,8,11,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39708⟩, True.intro⟩, step39709⟩, True.intro⟩, step39710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32446 : Forces 15 137 14 [1,3,10,0,12,8,11,0,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37152
  decide +kernel

theorem step24262 : Forces 15 137 13 [1,3,10,0,12,8,11,0,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32446
  decide +kernel

theorem step24263 : Forces 15 137 13 [1,3,10,0,0,8,11,12,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x6318294a162108),(1429,p 0xa528294a)] ?_
  decide +kernel

theorem step24264 : Forces 15 137 13 [1,3,10,0,0,8,11,0,6,12,9,0,5,2] [] Required := by
  refine priced 10002 [(472,p 0x74e62c731439892e5a0e29062678c41862083102),(94,p 0x74e62c731439892e520e29062278c41862083102),(189,p 0x3a7316358a2a4a0e21061e68841842082102),(94,p 0x1d398b2a4a0e21061e68841842082102),(189,p 0x1d398b2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step24265 : Forces 15 137 13 [1,3,10,0,0,8,11,0,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13560 : Forces 15 137 12 [1,3,10,0,0,8,11,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24261⟩, step24262⟩, True.intro⟩, True.intro⟩, step24263⟩, True.intro⟩, step24264⟩, True.intro⟩, step24265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24266 : Forces 15 137 13 [1,3,10,0,0,8,0,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step24267 : Forces 15 137 13 [1,3,10,12,0,8,0,11,6,0,9,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x3a731664b5245a904c939878c520528c2944),(527,p 0x3a73165cb5245a904c939878c520528c2944),(526,p 0x1d398b2e5a922d482641cc3462902946)] ?_
  decide +kernel

theorem step39711 : Forces 15 137 16 [1,3,10,0,12,8,0,11,6,0,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39712 : Forces 15 137 16 [1,3,10,15,12,8,0,11,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41393 : Forces 15 137 17 [1,3,10,0,12,8,15,11,6,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41394 : Forces 15 137 17 [1,3,10,16,12,8,15,11,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step41395 : Forces 15 137 17 [1,3,10,0,12,8,15,11,6,16,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e62478c41862083102)] ?_
  decide +kernel

theorem step41396 : Forces 15 137 17 [1,3,10,0,12,8,15,11,6,0,9,16,5,2] [] Required := by
  refine collision 5 7 11 14 23 ?_
  decide +kernel

theorem step39713 : Forces 15 137 16 [1,3,10,0,12,8,15,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41395⟩, True.intro⟩, step41396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39714 : Forces 15 137 16 [1,3,10,0,12,8,0,11,6,15,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e624a94730939478c41862083102),(1,p 0xc63039ce)] ?_
  decide +kernel

theorem step39715 : Forces 15 137 16 [1,3,10,0,12,8,0,11,6,0,9,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step37153 : Forces 15 137 15 [1,3,10,0,12,8,0,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step39711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39712⟩, True.intro⟩, True.intro⟩, step39713⟩, True.intro⟩, True.intro⟩, step39714⟩, True.intro⟩, step39715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32447 : Forces 15 137 14 [1,3,10,0,12,8,0,11,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37153
  decide +kernel

theorem step24268 : Forces 15 137 13 [1,3,10,0,12,8,0,11,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32447
  decide +kernel

theorem step24269 : Forces 15 137 13 [1,3,10,0,0,8,12,11,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x6318294a162108),(1429,p 0xa528294a)] ?_
  decide +kernel

theorem step24270 : Forces 15 137 13 [1,3,10,0,0,8,0,11,6,12,9,0,5,2] [] Required := by
  refine priced 9999 [(678,p 0x74e62c7314398918c4172ce62678c41862083102),(169,p 0x1d398b18c5111ce61a58841842082102)] ?_
  decide +kernel

theorem step24271 : Forces 15 137 13 [1,3,10,0,0,8,0,11,6,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step13561 : Forces 15 137 12 [1,3,10,0,0,8,0,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24267⟩, step24268⟩, True.intro⟩, step24269⟩, True.intro⟩, True.intro⟩, step24270⟩, True.intro⟩, step24271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13562 : Forces 15 137 12 [1,3,10,0,0,8,0,0,6,11,9,0,5,2] [] Required := by
  refine priced 10002 [(526,p 0xe9cc58e62873125d728e62678c41862083102),(176,p 0xe9cc58e62873125d524e61e68c41852082902),(263,p 0x3a731655320e61e58841842082102)] ?_
  decide +kernel

theorem step13563 : Forces 15 137 12 [1,3,10,0,0,8,0,0,6,0,9,11,5,2] [] Required := by
  refine priced 10000 [(1739,p 0x2e5a924d11ce61e58841842082102),(435,p 0x2e52924d11ce61a2108),(435,p 0x2a52924d11ce61a2108),(434,p 0xa94a4931ce71a2108)] ?_
  decide +kernel

theorem step5891 : Forces 15 137 11 [1,3,10,0,0,8,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13558⟩, step13559⟩, True.intro⟩, step13560⟩, step13561⟩, True.intro⟩, step13562⟩, True.intro⟩, step13563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5892 : Forces 15 137 11 [1,3,0,10,0,8,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 10001 [(68,p 0x1d398b3a72926572ce62641483c618830c2),(69,p 0x1d398b3a729265528e62641483c618830c2),(68,p 0x1d398b3a72925d528e626414834618830c2),(69,p 0x1d398b3a72925d528e622394834618830c2),(137,p 0x1d398b3a72925d524e622394834618830c2),(822,p 0x1d398b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step13564 : Forces 15 137 12 [1,3,0,0,10,8,0,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step24272 : Forces 15 137 13 [1,3,11,0,10,8,0,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step24273 : Forces 15 137 13 [1,3,11,12,10,8,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step32448 : Forces 15 137 14 [1,3,11,0,10,8,12,0,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32449 : Forces 15 137 14 [1,3,11,13,10,8,12,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41397 : Forces 15 137 17 [1,3,11,0,10,8,12,13,6,0,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41398 : Forces 15 137 17 [1,3,11,16,10,8,12,13,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step41399 : Forces 15 137 17 [1,3,11,0,10,8,12,13,6,16,9,0,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step41400 : Forces 15 137 17 [1,3,11,0,10,8,12,13,6,0,9,16,5,2] [] Required := by
  refine collision 4 7 10 13 30 ?_
  decide +kernel

theorem step39716 : Forces 15 137 16 [1,3,11,0,10,8,12,13,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step41397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41399⟩, True.intro⟩, step41400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37154 : Forces 15 137 15 [1,3,11,0,10,8,12,13,6,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39716
  decide +kernel

theorem step32450 : Forces 15 137 14 [1,3,11,0,10,8,12,13,6,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37154
  decide +kernel

theorem step32451 : Forces 15 137 14 [1,3,11,0,10,8,12,0,6,13,9,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step32452 : Forces 15 137 14 [1,3,11,0,10,8,12,0,6,0,9,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step24274 : Forces 15 137 13 [1,3,11,0,10,8,12,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32450⟩, True.intro⟩, step32451⟩, True.intro⟩, step32452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24275 : Forces 15 137 13 [1,3,11,0,10,8,0,12,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step24276 : Forces 15 137 13 [1,3,11,0,10,8,0,0,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step24277 : Forces 15 137 13 [1,3,11,0,10,8,0,0,6,0,9,12,5,2] [] Required := by
  refine priced 3 [(1,p 0x2e52924d11ce6162106)] ?_
  decide +kernel

theorem step13565 : Forces 15 137 12 [1,3,11,0,10,8,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24273⟩, True.intro⟩, True.intro⟩, step24274⟩, step24275⟩, True.intro⟩, step24276⟩, True.intro⟩, step24277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13566 : Forces 15 137 12 [1,3,0,11,10,8,0,0,6,0,9,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc59d39492ea92730939441c834618830c2),(222,p 0xe9cc5992d492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step24278 : Forces 15 137 13 [1,3,0,0,10,8,11,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32453 : Forces 15 137 14 [1,3,12,0,10,8,11,0,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32454 : Forces 15 137 14 [1,3,12,13,10,8,11,0,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step32455 : Forces 15 137 14 [1,3,12,0,10,8,11,13,6,0,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32456 : Forces 15 137 14 [1,3,12,0,10,8,11,0,6,13,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step32457 : Forces 15 137 14 [1,3,12,0,10,8,11,0,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step24279 : Forces 15 137 13 [1,3,12,0,10,8,11,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32455⟩, True.intro⟩, step32456⟩, True.intro⟩, step32457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24280 : Forces 15 137 13 [1,3,0,12,10,8,11,0,6,0,9,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x74e62ce9ca4992d071483094144a083c718838c2),(2,p 0x74e62ce9ca497290714830941442083c618830c2),(1,p 0x3a731664b524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step24281 : Forces 15 137 13 [1,3,0,0,10,8,11,12,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step24282 : Forces 15 137 13 [1,3,0,0,10,8,11,0,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step24283 : Forces 15 137 13 [1,3,0,0,10,8,11,0,6,0,9,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13567 : Forces 15 137 12 [1,3,0,0,10,8,11,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24279⟩, step24280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24281⟩, True.intro⟩, step24282⟩, True.intro⟩, step24283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24284 : Forces 15 137 13 [1,3,0,0,10,8,0,11,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32458 : Forces 15 137 14 [1,3,12,0,10,8,0,11,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32459 : Forces 15 137 14 [1,3,12,13,10,8,0,11,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step37155 : Forces 15 137 15 [1,3,12,0,10,8,13,11,6,0,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37156 : Forces 15 137 15 [1,3,12,14,10,8,13,11,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step37157 : Forces 15 137 15 [1,3,12,0,10,8,13,11,6,14,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step37158 : Forces 15 137 15 [1,3,12,0,10,8,13,11,6,0,9,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step32460 : Forces 15 137 14 [1,3,12,0,10,8,13,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step37155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37157⟩, True.intro⟩, step37158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32461 : Forces 15 137 14 [1,3,12,0,10,8,0,11,6,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step32462 : Forces 15 137 14 [1,3,12,0,10,8,0,11,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step24285 : Forces 15 137 13 [1,3,12,0,10,8,0,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32459⟩, True.intro⟩, True.intro⟩, step32460⟩, True.intro⟩, True.intro⟩, step32461⟩, True.intro⟩, step32462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24286 : Forces 15 137 13 [1,3,0,12,10,8,0,11,6,0,9,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24287 : Forces 15 137 13 [1,3,0,0,10,8,12,11,6,0,9,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x3a731674e5245a902d4714a30f34618830c2),(917,p 0xe9cc5972d4914a40d24418820c2),(83,p 0xe9cc5972d4914a40b1c318818c2)] ?_
  decide +kernel

theorem step24288 : Forces 15 137 13 [1,3,0,0,10,8,0,11,6,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step24289 : Forces 15 137 13 [1,3,0,0,10,8,0,11,6,0,9,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step13568 : Forces 15 137 12 [1,3,0,0,10,8,0,11,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24285⟩, step24286⟩, True.intro⟩, True.intro⟩, step24287⟩, True.intro⟩, True.intro⟩, step24288⟩, True.intro⟩, step24289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13569 : Forces 15 137 12 [1,3,0,0,10,8,0,0,6,11,9,0,5,2] [] Required := by
  refine priced 10004 [(217,p 0xe9cc58e62873126572ce614728f34618830c2),(326,p 0xe9cc58e62873125d524e610728f34518828c2),(327,p 0xe9cc58e62863125d524e610728f34518828c2)] ?_
  decide +kernel

theorem step13570 : Forces 15 137 12 [1,3,0,0,10,8,0,0,6,0,9,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step5893 : Forces 15 137 11 [1,3,0,0,10,8,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13565⟩, step13566⟩, True.intro⟩, True.intro⟩, step13567⟩, step13568⟩, True.intro⟩, step13569⟩, True.intro⟩, step13570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13571 : Forces 15 137 12 [1,3,0,0,0,8,10,0,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step24290 : Forces 15 137 13 [1,3,11,0,0,8,10,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step24291 : Forces 15 137 13 [1,3,11,12,0,8,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x74e62ce9ca4972d071483131ca40e51872883942),(1087,p 0xe9cc5972d492a4a0e21061e3148),(218,p 0x74c62cb96a49321071e2948)] ?_
  decide +kernel

theorem step32463 : Forces 15 137 14 [1,3,11,0,12,8,10,0,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32464 : Forces 15 137 14 [1,3,11,13,12,8,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step32465 : Forces 15 137 14 [1,3,11,0,12,8,10,13,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52068841842082102),(1666,p 0x5294)] ?_
  decide +kernel

theorem step32466 : Forces 15 137 14 [1,3,11,0,12,8,10,0,6,13,9,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step32467 : Forces 15 137 14 [1,3,11,0,12,8,10,0,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24292 : Forces 15 137 13 [1,3,11,0,12,8,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32465⟩, True.intro⟩, step32466⟩, True.intro⟩, step32467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24293 : Forces 15 137 13 [1,3,11,0,0,8,10,12,6,0,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24294 : Forces 15 137 13 [1,3,11,0,0,8,10,0,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step24295 : Forces 15 137 13 [1,3,11,0,0,8,10,0,6,0,9,12,5,2] [] Required := by
  refine priced 10001 [(833,p 0x192d492a4a0e21061e68841842082102),(834,p 0xb96a49321071e58841842082102),(833,p 0xa94a49321071a2108)] ?_
  decide +kernel

theorem step13572 : Forces 15 137 12 [1,3,11,0,0,8,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24291⟩, step24292⟩, True.intro⟩, True.intro⟩, step24293⟩, True.intro⟩, step24294⟩, True.intro⟩, step24295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13573 : Forces 15 137 12 [1,3,0,11,0,8,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39492e5a0e290626414834618830c2),(209,p 0xe9cc59d39492e520e250622394834618830c2),(833,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24296 : Forces 15 137 13 [1,3,0,0,11,8,10,0,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32468 : Forces 15 137 14 [1,3,12,0,11,8,10,0,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32469 : Forces 15 137 14 [1,3,12,13,11,8,10,0,6,0,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step32470 : Forces 15 137 14 [1,3,12,0,11,8,10,13,6,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step32471 : Forces 15 137 14 [1,3,12,0,11,8,10,0,6,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32472 : Forces 15 137 14 [1,3,12,0,11,8,10,0,6,0,9,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step24297 : Forces 15 137 13 [1,3,12,0,11,8,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32470⟩, True.intro⟩, step32471⟩, True.intro⟩, step32472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24298 : Forces 15 137 13 [1,3,0,12,11,8,10,0,6,0,9,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x74e62ce9ca4992d071483094144a083c718838c2),(2,p 0x74e62ce9ca497290714830941442083c618830c2),(1,p 0x3a731664b524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step24299 : Forces 15 137 13 [1,3,0,0,11,8,10,12,6,0,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24300 : Forces 15 137 13 [1,3,0,0,11,8,10,0,6,12,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step24301 : Forces 15 137 13 [1,3,0,0,11,8,10,0,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13574 : Forces 15 137 12 [1,3,0,0,11,8,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24297⟩, step24298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24299⟩, True.intro⟩, step24300⟩, True.intro⟩, step24301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13575 : Forces 15 137 12 [1,3,0,0,0,8,10,11,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step13576 : Forces 15 137 12 [1,3,0,0,0,8,10,0,6,11,9,0,5,2] [] Required := by
  refine priced 9997 [(500,p 0xe9cc58e62873125cb41c5a0c4cf34618830c2),(333,p 0xe9cc58e62873125ca41c4a0c3cf2c518828c2)] ?_
  decide +kernel

theorem step13577 : Forces 15 137 12 [1,3,0,0,0,8,10,0,6,0,9,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step5894 : Forces 15 137 11 [1,3,0,0,0,8,10,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13572⟩, step13573⟩, step13574⟩, True.intro⟩, True.intro⟩, step13575⟩, True.intro⟩, step13576⟩, True.intro⟩, step13577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13578 : Forces 15 137 12 [1,3,0,0,0,8,0,10,6,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step24302 : Forces 15 137 13 [1,3,11,0,0,8,0,10,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step24303 : Forces 15 137 13 [1,3,11,12,0,8,0,10,6,0,9,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x3a731664b5245a904c939878c520528c2944),(527,p 0x3a73165cb5245a904c939878c520528c2944),(526,p 0x1d398b2e5a922d482641cc3462902946)] ?_
  decide +kernel

theorem step32473 : Forces 15 137 14 [1,3,11,0,12,8,0,10,6,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32474 : Forces 15 137 14 [1,3,11,13,12,8,0,10,6,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step32475 : Forces 15 137 14 [1,3,11,0,12,8,13,10,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52068841842082102),(1666,p 0x5294)] ?_
  decide +kernel

theorem step32476 : Forces 15 137 14 [1,3,11,0,12,8,0,10,6,13,9,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step32477 : Forces 15 137 14 [1,3,11,0,12,8,0,10,6,0,9,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24304 : Forces 15 137 13 [1,3,11,0,12,8,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32474⟩, True.intro⟩, True.intro⟩, step32475⟩, True.intro⟩, True.intro⟩, step32476⟩, True.intro⟩, step32477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24305 : Forces 15 137 13 [1,3,11,0,0,8,12,10,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x6318294a162108),(1429,p 0xa528294a)] ?_
  decide +kernel

theorem step24306 : Forces 15 137 13 [1,3,11,0,0,8,0,10,6,12,9,0,5,2] [] Required := by
  refine priced 9999 [(678,p 0x74e62c7314398918c4172ce62678c41862083102),(169,p 0x1d398b18c5111ce61a58841842082102)] ?_
  decide +kernel

theorem step24307 : Forces 15 137 13 [1,3,11,0,0,8,0,10,6,0,9,12,5,2] [] Required := by
  refine priced 10000 [(690,p 0x192d4914a41320e61e68841842082102),(344,p 0x172d4914a41320e61e68841842082102),(690,p 0x172d4914a41120e61a58841842082102),(345,p 0xa94a4911ce61a2108)] ?_
  decide +kernel

theorem step13579 : Forces 15 137 12 [1,3,11,0,0,8,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24303⟩, step24304⟩, True.intro⟩, step24305⟩, True.intro⟩, True.intro⟩, step24306⟩, True.intro⟩, step24307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13580 : Forces 15 137 12 [1,3,0,11,0,8,0,10,6,0,9,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step24308 : Forces 15 137 13 [1,3,0,0,11,8,0,10,6,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step24309 : Forces 15 137 13 [1,3,12,0,11,8,0,10,6,0,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step24310 : Forces 15 137 13 [1,3,0,12,11,8,0,10,6,0,9,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24311 : Forces 15 137 13 [1,3,0,0,11,8,12,10,6,0,9,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x3a731674e5245a902d4714a30f34618830c2),(917,p 0xe9cc5972d4914a40d24418820c2),(83,p 0xe9cc5972d4914a40b1c318818c2)] ?_
  decide +kernel

theorem step24312 : Forces 15 137 13 [1,3,0,0,11,8,0,10,6,12,9,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step24313 : Forces 15 137 13 [1,3,0,0,11,8,0,10,6,0,9,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13581 : Forces 15 137 12 [1,3,0,0,11,8,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24309⟩, step24310⟩, True.intro⟩, True.intro⟩, step24311⟩, True.intro⟩, True.intro⟩, step24312⟩, True.intro⟩, step24313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13582 : Forces 15 137 12 [1,3,0,0,0,8,11,10,6,0,9,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step13583 : Forces 15 137 12 [1,3,0,0,0,8,0,10,6,11,9,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step13584 : Forces 15 137 12 [1,3,0,0,0,8,0,10,6,0,9,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5895 : Forces 15 137 11 [1,3,0,0,0,8,0,10,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13579⟩, step13580⟩, step13581⟩, True.intro⟩, step13582⟩, True.intro⟩, True.intro⟩, step13583⟩, True.intro⟩, step13584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5896 : Forces 15 137 11 [1,3,0,0,0,8,0,0,6,10,9,0,5,2] [] Required := by
  refine priced 9997 [(395,p 0x1d398b1cc50e624cae59cc4cf34618830c2),(131,p 0x1d398b1cc50e624baa49cc44f34518828c2),(132,p 0x1d398b1cc50e624baa49cc3cf34518828c2),(131,p 0x1d398b1cc50c624baa49cc3cf34518828c2),(395,p 0xc63089e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step5897 : Forces 15 137 11 [1,3,0,0,0,8,0,0,6,0,9,10,5,2] [] Required := by
  refine priced 10002 [(233,p 0x74e524caa49cc4cf34618830c2),(67,p 0x74e524ba649cc44f34618830c2),(100,p 0x74c524aa649cc44f24418820c2),(767,p 0x5cb524aa641cc3cd24418820c2),(400,p 0x5ca5249a239cc34b1c318818c2),(133,p 0x739c294a)] ?_
  decide +kernel

theorem step2524 : Forces 15 137 10 [1,3,0,0,0,8,0,0,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step5890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5891⟩, step5892⟩, step5893⟩, True.intro⟩, step5894⟩, step5895⟩, True.intro⟩, step5896⟩, True.intro⟩, step5897⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
