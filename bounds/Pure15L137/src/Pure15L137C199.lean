import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6090 : Forces 15 137 11 [1,3,0,0,0,9,0,0,6,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa49cc44f34518828c2),(2,p 0x1d5cb524aa641cc3cd24418820c2),(2,p 0x1754a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step6091 : Forces 15 137 11 [1,3,10,0,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step14089 : Forces 15 137 12 [1,3,0,10,0,9,0,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step14090 : Forces 15 137 12 [1,3,11,10,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14091 : Forces 15 137 12 [1,3,0,10,11,9,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(323,p 0x75d39492ea94730939441c834618830c2),(322,p 0x75d39492ea92730939441c834618830c2),(323,p 0x3ab94a4954c839839ca2c418820c2)] ?_
  decide +kernel

theorem step25102 : Forces 15 137 13 [1,3,0,10,0,9,11,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25103 : Forces 15 137 13 [1,3,12,10,0,9,11,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37392 : Forces 15 137 15 [1,3,0,10,12,9,11,0,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step37393 : Forces 15 137 15 [1,3,14,10,12,9,11,0,6,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a),(2,p 0xeae5a9254941c420c),(2,p 0x5d5294926420e)] ?_
  decide +kernel

theorem step37394 : Forces 15 137 15 [1,3,0,10,12,9,11,14,6,0,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step37395 : Forces 15 137 15 [1,3,0,10,12,9,11,0,6,14,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step37396 : Forces 15 137 15 [1,3,0,10,12,9,11,0,6,0,14,8,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step33049 : Forces 15 137 14 [1,3,0,10,12,9,11,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37394⟩, True.intro⟩, step37395⟩, step37396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25104 : Forces 15 137 13 [1,3,0,10,12,9,11,0,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33049
  decide +kernel

theorem step25105 : Forces 15 137 13 [1,3,0,10,0,9,11,12,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step37397 : Forces 15 137 15 [1,3,0,10,0,9,11,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37398 : Forces 15 137 15 [1,3,14,10,0,9,11,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step41534 : Forces 15 137 17 [1,3,0,10,14,9,11,0,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41535 : Forces 15 137 17 [1,3,16,10,14,9,11,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step41536 : Forces 15 137 17 [1,3,0,10,14,9,11,16,6,12,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 34 ?_
  decide +kernel

theorem step41537 : Forces 15 137 17 [1,3,0,10,14,9,11,0,6,12,16,8,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step39886 : Forces 15 137 16 [1,3,0,10,14,9,11,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41536⟩, True.intro⟩, True.intro⟩, step41537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37399 : Forces 15 137 15 [1,3,0,10,14,9,11,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39886
  decide +kernel

theorem step37400 : Forces 15 137 15 [1,3,0,10,0,9,11,14,6,12,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step37401 : Forces 15 137 15 [1,3,0,10,0,9,11,0,6,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33050 : Forces 15 137 14 [1,3,0,10,0,9,11,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step37397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37398⟩, True.intro⟩, step37399⟩, True.intro⟩, True.intro⟩, step37400⟩, True.intro⟩, True.intro⟩, step37401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25106 : Forces 15 137 13 [1,3,0,10,0,9,11,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33050
  decide +kernel

theorem step25107 : Forces 15 137 13 [1,3,0,10,0,9,11,0,6,0,12,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step14092 : Forces 15 137 12 [1,3,0,10,0,9,11,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25103⟩, True.intro⟩, step25104⟩, True.intro⟩, True.intro⟩, step25105⟩, True.intro⟩, step25106⟩, step25107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25108 : Forces 15 137 13 [1,3,0,10,0,9,0,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step25109 : Forces 15 137 13 [1,3,12,10,0,9,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37402 : Forces 15 137 15 [1,3,0,10,12,9,0,11,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step37403 : Forces 15 137 15 [1,3,14,10,12,9,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step37404 : Forces 15 137 15 [1,3,0,10,12,9,14,11,6,0,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step37405 : Forces 15 137 15 [1,3,0,10,12,9,0,11,6,14,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step37406 : Forces 15 137 15 [1,3,0,10,12,9,0,11,6,0,14,8,5,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step33051 : Forces 15 137 14 [1,3,0,10,12,9,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37404⟩, True.intro⟩, True.intro⟩, step37405⟩, step37406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25110 : Forces 15 137 13 [1,3,0,10,12,9,0,11,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33051
  decide +kernel

theorem step25111 : Forces 15 137 13 [1,3,0,10,0,9,12,11,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step37407 : Forces 15 137 15 [1,3,0,10,0,9,0,11,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step37408 : Forces 15 137 15 [1,3,14,10,0,9,0,11,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step37409 : Forces 15 137 15 [1,3,0,10,14,9,0,11,6,12,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac39ce1c318818c2),(667,p 0x39ce)] ?_
  decide +kernel

theorem step41538 : Forces 15 137 17 [1,3,0,10,0,9,14,11,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41539 : Forces 15 137 17 [1,3,16,10,0,9,14,11,6,12,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step41540 : Forces 15 137 17 [1,3,0,10,16,9,14,11,6,12,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step41541 : Forces 15 137 17 [1,3,0,10,0,9,14,11,6,12,16,8,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step39887 : Forces 15 137 16 [1,3,0,10,0,9,14,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41539⟩, True.intro⟩, step41540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37410 : Forces 15 137 15 [1,3,0,10,0,9,14,11,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39887
  decide +kernel

theorem step37411 : Forces 15 137 15 [1,3,0,10,0,9,0,11,6,12,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step33052 : Forces 15 137 14 [1,3,0,10,0,9,0,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step37407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37408⟩, True.intro⟩, step37409⟩, True.intro⟩, step37410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25112 : Forces 15 137 13 [1,3,0,10,0,9,0,11,6,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33052
  decide +kernel

theorem step25113 : Forces 15 137 13 [1,3,0,10,0,9,0,11,6,0,12,8,5,2] [] Required := by
  refine priced 10002 [(294,p 0x1d394918a41524e622394834518828c2),(1177,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step14093 : Forces 15 137 12 [1,3,0,10,0,9,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25109⟩, True.intro⟩, step25110⟩, True.intro⟩, step25111⟩, True.intro⟩, True.intro⟩, step25112⟩, step25113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25114 : Forces 15 137 13 [1,3,0,10,0,9,0,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step25115 : Forces 15 137 13 [1,3,12,10,0,9,0,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step25116 : Forces 15 137 13 [1,3,0,10,12,9,0,0,6,11,0,8,5,2] [] Required := by
  refine priced 9997 [(127,p 0x3a72d439692ea94730939441c83c618830c2),(506,p 0x3a72d439692ea94730939441c834618830c2),(126,p 0x3a72d439692ea94730839439c834618830c2),(127,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step37412 : Forces 15 137 15 [1,3,0,10,0,9,12,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37413 : Forces 15 137 15 [1,3,14,10,0,9,12,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step37414 : Forces 15 137 15 [1,3,0,10,14,9,12,0,6,11,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(370,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41542 : Forces 15 137 17 [1,3,0,10,0,9,12,14,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41543 : Forces 15 137 17 [1,3,16,10,0,9,12,14,6,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step41544 : Forces 15 137 17 [1,3,0,10,16,9,12,14,6,11,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step41545 : Forces 15 137 17 [1,3,0,10,0,9,12,14,6,11,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step39888 : Forces 15 137 16 [1,3,0,10,0,9,12,14,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41543⟩, True.intro⟩, step41544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37415 : Forces 15 137 15 [1,3,0,10,0,9,12,14,6,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39888
  decide +kernel

theorem step37416 : Forces 15 137 15 [1,3,0,10,0,9,12,0,6,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33053 : Forces 15 137 14 [1,3,0,10,0,9,12,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step37412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37413⟩, True.intro⟩, step37414⟩, True.intro⟩, True.intro⟩, step37415⟩, True.intro⟩, True.intro⟩, step37416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25117 : Forces 15 137 13 [1,3,0,10,0,9,12,0,6,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33053
  decide +kernel

theorem step37417 : Forces 15 137 15 [1,3,0,10,0,9,0,12,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step37418 : Forces 15 137 15 [1,3,14,10,0,9,0,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step37419 : Forces 15 137 15 [1,3,0,10,14,9,0,12,6,11,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac39ce1c318818c2),(667,p 0x39ce)] ?_
  decide +kernel

theorem step41546 : Forces 15 137 17 [1,3,0,10,0,9,14,12,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41547 : Forces 15 137 17 [1,3,16,10,0,9,14,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step41548 : Forces 15 137 17 [1,3,0,10,16,9,14,12,6,11,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step41549 : Forces 15 137 17 [1,3,0,10,0,9,14,12,6,11,16,8,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step39889 : Forces 15 137 16 [1,3,0,10,0,9,14,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41547⟩, True.intro⟩, step41548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37420 : Forces 15 137 15 [1,3,0,10,0,9,14,12,6,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39889
  decide +kernel

theorem step37421 : Forces 15 137 15 [1,3,0,10,0,9,0,12,6,11,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step33054 : Forces 15 137 14 [1,3,0,10,0,9,0,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step37417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37418⟩, True.intro⟩, step37419⟩, True.intro⟩, step37420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25118 : Forces 15 137 13 [1,3,0,10,0,9,0,12,6,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33054
  decide +kernel

theorem step25119 : Forces 15 137 13 [1,3,0,10,0,9,0,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step14094 : Forces 15 137 12 [1,3,0,10,0,9,0,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step25114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25115⟩, True.intro⟩, step25116⟩, True.intro⟩, step25117⟩, step25118⟩, True.intro⟩, True.intro⟩, step25119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14095 : Forces 15 137 12 [1,3,0,10,0,9,0,0,6,0,11,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x325a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step6092 : Forces 15 137 11 [1,3,0,10,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14090⟩, True.intro⟩, step14091⟩, True.intro⟩, step14092⟩, step14093⟩, True.intro⟩, step14094⟩, step14095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14096 : Forces 15 137 12 [1,3,0,0,10,9,0,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e610728f34518828c2),(2,p 0xeae5a9255320e60e728d24418820c2),(2,p 0x5d529492688e73091c318818c2)] ?_
  decide +kernel

theorem step14097 : Forces 15 137 12 [1,3,11,0,10,9,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14098 : Forces 15 137 12 [1,3,0,11,10,9,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(323,p 0x75d39492ea94730939441c834618830c2),(322,p 0x75d39492ea92730939441c834618830c2),(323,p 0x3ab94a4954c839839ca2c418820c2)] ?_
  decide +kernel

theorem step25120 : Forces 15 137 13 [1,3,0,0,10,9,11,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step25121 : Forces 15 137 13 [1,3,12,0,10,9,11,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step25122 : Forces 15 137 13 [1,3,0,12,10,9,11,0,6,0,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9ca4972907148309414420834618830c2),(1,p 0xeae52924c941c420c24418820c2),(1,p 0x1954a5244a101c318818c2)] ?_
  decide +kernel

theorem step25123 : Forces 15 137 13 [1,3,0,0,10,9,11,12,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(513,p 0x1d74e5245a90294714a31134618830c2),(256,p 0x3ab94a48b1c318818c2),(1026,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step25124 : Forces 15 137 13 [1,3,0,0,10,9,11,0,6,12,0,8,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step25125 : Forces 15 137 13 [1,3,0,0,10,9,11,0,6,0,12,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step14099 : Forces 15 137 12 [1,3,0,0,10,9,11,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25121⟩, step25122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25123⟩, True.intro⟩, step25124⟩, step25125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14100 : Forces 15 137 12 [1,3,0,0,10,9,0,11,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(196,p 0x75d394918a41528e612729134618830c2),(196,p 0x75d394916a41524e612729134618830c2),(196,p 0x75d394916a41524e612728f34618830c2),(98,p 0x1d54a52488e730b1c318818c2),(883,p 0x1954a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step14101 : Forces 15 137 12 [1,3,0,0,10,9,0,0,6,11,0,8,5,2] [] Required := by
  refine priced 10001 [(482,p 0x74e5a872d25d528e612729134618830c2),(241,p 0x74e5a872d25d524e610728f34518828c2),(120,p 0x2d6b2688e73091c318818c2),(482,p 0xb5ac98e73891c318818c2)] ?_
  decide +kernel

theorem step14102 : Forces 15 137 12 [1,3,0,0,10,9,0,0,6,0,11,8,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step6093 : Forces 15 137 11 [1,3,0,0,10,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14097⟩, step14098⟩, True.intro⟩, True.intro⟩, step14099⟩, step14100⟩, True.intro⟩, step14101⟩, step14102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14103 : Forces 15 137 12 [1,3,0,0,0,9,10,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step14104 : Forces 15 137 12 [1,3,11,0,0,9,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step25126 : Forces 15 137 13 [1,3,0,11,0,9,10,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25127 : Forces 15 137 13 [1,3,12,11,0,9,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37422 : Forces 15 137 15 [1,3,0,11,12,9,10,0,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step37423 : Forces 15 137 15 [1,3,14,11,12,9,10,0,6,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a),(2,p 0xeae5a9254941c420c),(2,p 0x5d5294926420e)] ?_
  decide +kernel

theorem step41550 : Forces 15 137 17 [1,3,0,11,12,9,10,14,6,0,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step41551 : Forces 15 137 17 [1,3,16,11,12,9,10,14,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step42364 : Forces 15 137 18 [1,3,0,11,12,9,10,14,6,16,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42365 : Forces 15 137 18 [1,3,17,11,12,9,10,14,6,16,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step42366 : Forces 15 137 18 [1,3,0,11,12,9,10,14,6,16,17,8,5,2] [] Required := by
  refine collision 3 6 10 14 32 ?_
  decide +kernel

theorem step41552 : Forces 15 137 17 [1,3,0,11,12,9,10,14,6,16,0,8,5,2] [] Required := by
  refine splitGap ?_ step42364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41553 : Forces 15 137 17 [1,3,0,11,12,9,10,14,6,0,16,8,5,2] [] Required := by
  refine collision 4 7 10 14 31 ?_
  decide +kernel

theorem step39890 : Forces 15 137 16 [1,3,0,11,12,9,10,14,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step41550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41552⟩, step41553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37424 : Forces 15 137 15 [1,3,0,11,12,9,10,14,6,0,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39890
  decide +kernel

theorem step37425 : Forces 15 137 15 [1,3,0,11,12,9,10,0,6,14,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0x1d396a1cb4972907148309414420834618830c2),(371,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(370,p 0xb5ac4a101c318818c2)] ?_
  decide +kernel

theorem step37426 : Forces 15 137 15 [1,3,0,11,12,9,10,0,6,0,14,8,5,2] [] Required := by
  refine priced 10000 [(526,p 0x74e524b9483894184a0a34518828c2),(790,p 0x2e5a924c941c420c24418820c2),(263,p 0x4210)] ?_
  decide +kernel

theorem step33055 : Forces 15 137 14 [1,3,0,11,12,9,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37424⟩, True.intro⟩, step37425⟩, step37426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25128 : Forces 15 137 13 [1,3,0,11,12,9,10,0,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33055
  decide +kernel

theorem step25129 : Forces 15 137 13 [1,3,0,11,0,9,10,12,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step37427 : Forces 15 137 15 [1,3,0,11,0,9,10,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37428 : Forces 15 137 15 [1,3,14,11,0,9,10,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step41554 : Forces 15 137 17 [1,3,0,11,14,9,10,0,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41555 : Forces 15 137 17 [1,3,16,11,14,9,10,0,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step41556 : Forces 15 137 17 [1,3,0,11,14,9,10,16,6,12,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step41557 : Forces 15 137 17 [1,3,0,11,14,9,10,0,6,12,16,8,5,2] [] Required := by
  refine collision 3 6 8 11 34 ?_
  decide +kernel

theorem step39891 : Forces 15 137 16 [1,3,0,11,14,9,10,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41556⟩, True.intro⟩, True.intro⟩, step41557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37429 : Forces 15 137 15 [1,3,0,11,14,9,10,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39891
  decide +kernel

theorem step41558 : Forces 15 137 17 [1,3,0,11,0,9,10,14,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41559 : Forces 15 137 17 [1,3,16,11,0,9,10,14,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step42367 : Forces 15 137 18 [1,3,0,11,16,9,10,14,6,12,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42368 : Forces 15 137 18 [1,3,17,11,16,9,10,14,6,12,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step42369 : Forces 15 137 18 [1,3,0,11,16,9,10,14,6,12,17,8,5,2] [] Required := by
  refine collision 7 10 10 14 32 ?_
  decide +kernel

theorem step41560 : Forces 15 137 17 [1,3,0,11,16,9,10,14,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step42367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41561 : Forces 15 137 17 [1,3,0,11,0,9,10,14,6,12,16,8,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step39892 : Forces 15 137 16 [1,3,0,11,0,9,10,14,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41559⟩, True.intro⟩, step41560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37430 : Forces 15 137 15 [1,3,0,11,0,9,10,14,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39892
  decide +kernel

theorem step37431 : Forces 15 137 15 [1,3,0,11,0,9,10,0,6,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33056 : Forces 15 137 14 [1,3,0,11,0,9,10,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step37427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37428⟩, True.intro⟩, step37429⟩, True.intro⟩, True.intro⟩, step37430⟩, True.intro⟩, True.intro⟩, step37431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25130 : Forces 15 137 13 [1,3,0,11,0,9,10,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33056
  decide +kernel

theorem step25131 : Forces 15 137 13 [1,3,0,11,0,9,10,0,6,0,12,8,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step14105 : Forces 15 137 12 [1,3,0,11,0,9,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25127⟩, True.intro⟩, step25128⟩, True.intro⟩, True.intro⟩, step25129⟩, True.intro⟩, step25130⟩, step25131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25132 : Forces 15 137 13 [1,3,0,0,11,9,10,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step25133 : Forces 15 137 13 [1,3,12,0,11,9,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37432 : Forces 15 137 15 [1,3,0,12,11,9,10,0,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step37433 : Forces 15 137 15 [1,3,14,12,11,9,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step37434 : Forces 15 137 15 [1,3,0,12,11,9,10,14,6,0,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step37435 : Forces 15 137 15 [1,3,0,12,11,9,10,0,6,14,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step41562 : Forces 15 137 17 [1,3,0,12,11,9,10,0,6,0,14,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74c524b948389418420a34518828c2),(2,p 0x2e5a9254941c420c24418820c2),(2,p 0x15294926420e1c318818c2)] ?_
  decide +kernel

theorem step41563 : Forces 15 137 17 [1,3,16,12,11,9,10,0,6,0,14,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step41564 : Forces 15 137 17 [1,3,0,12,11,9,10,16,6,0,14,8,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step41565 : Forces 15 137 17 [1,3,0,12,11,9,10,0,6,16,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step39893 : Forces 15 137 16 [1,3,0,12,11,9,10,0,6,0,14,8,5,2] [] Required := by
  refine splitGap ?_ step41562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41564⟩, True.intro⟩, step41565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37436 : Forces 15 137 15 [1,3,0,12,11,9,10,0,6,0,14,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39893
  decide +kernel

theorem step33057 : Forces 15 137 14 [1,3,0,12,11,9,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37434⟩, True.intro⟩, step37435⟩, step37436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25134 : Forces 15 137 13 [1,3,0,12,11,9,10,0,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33057
  decide +kernel

theorem step25135 : Forces 15 137 13 [1,3,0,0,11,9,10,12,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(513,p 0x1d74e5245a90294714a31134618830c2),(256,p 0x3ab94a48b1c318818c2),(1026,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step25136 : Forces 15 137 13 [1,3,0,0,11,9,10,0,6,12,0,8,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step25137 : Forces 15 137 13 [1,3,0,0,11,9,10,0,6,0,12,8,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step14106 : Forces 15 137 12 [1,3,0,0,11,9,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25133⟩, step25134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25135⟩, True.intro⟩, step25136⟩, step25137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14107 : Forces 15 137 12 [1,3,0,0,0,9,10,11,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(294,p 0x3ac96a48a520528e44d24418820c2),(882,p 0x1d5cb52452903cd24418820c2),(295,p 0x1d5ca52452903cd24318818c2),(588,p 0x1954a524529034b1c318818c2),(588,p 0x294a162108)] ?_
  decide +kernel

theorem step25138 : Forces 15 137 13 [1,3,0,0,0,9,10,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step25139 : Forces 15 137 13 [1,3,12,0,0,9,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37437 : Forces 15 137 15 [1,3,0,12,0,9,10,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37438 : Forces 15 137 15 [1,3,14,12,0,9,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step37439 : Forces 15 137 15 [1,3,0,12,14,9,10,0,6,11,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(370,p 0xb5ac4a101c318818c2),(370,p 0x4210)] ?_
  decide +kernel

theorem step37440 : Forces 15 137 15 [1,3,0,12,0,9,10,14,6,11,0,8,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0xb5ac294a1c318818c2),(2667,p 0x294a)] ?_
  decide +kernel

theorem step37441 : Forces 15 137 15 [1,3,0,12,0,9,10,0,6,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33058 : Forces 15 137 14 [1,3,0,12,0,9,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step37437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37438⟩, True.intro⟩, step37439⟩, True.intro⟩, True.intro⟩, step37440⟩, True.intro⟩, True.intro⟩, step37441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25140 : Forces 15 137 13 [1,3,0,12,0,9,10,0,6,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33058
  decide +kernel

theorem step25141 : Forces 15 137 13 [1,3,0,0,12,9,10,0,6,11,0,8,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step25142 : Forces 15 137 13 [1,3,0,0,0,9,10,12,6,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step25143 : Forces 15 137 13 [1,3,0,0,0,9,10,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step14108 : Forces 15 137 12 [1,3,0,0,0,9,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step25138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25139⟩, step25140⟩, step25141⟩, True.intro⟩, True.intro⟩, step25142⟩, True.intro⟩, True.intro⟩, step25143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14109 : Forces 15 137 12 [1,3,0,0,0,9,10,0,6,0,11,8,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step6094 : Forces 15 137 11 [1,3,0,0,0,9,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14104⟩, step14105⟩, step14106⟩, True.intro⟩, True.intro⟩, step14107⟩, True.intro⟩, step14108⟩, step14109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14110 : Forces 15 137 12 [1,3,0,0,0,9,0,10,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a49cc44f34518828c2),(2,p 0xeae5a9229482641cc3cd24418820c2),(2,p 0x5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step14111 : Forces 15 137 12 [1,3,11,0,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step25144 : Forces 15 137 13 [1,3,0,11,0,9,0,10,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step25145 : Forces 15 137 13 [1,3,12,11,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37442 : Forces 15 137 15 [1,3,0,11,12,9,0,10,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step37443 : Forces 15 137 15 [1,3,14,11,12,9,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c8),(2,p 0x1d5cb52452904c839839ca),(2,p 0x5d529492239cc)] ?_
  decide +kernel

theorem step37444 : Forces 15 137 15 [1,3,0,11,12,9,14,10,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step37445 : Forces 15 137 15 [1,3,0,11,12,9,0,10,6,14,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac39ce1c318818c2),(667,p 0x39ce)] ?_
  decide +kernel

theorem step37446 : Forces 15 137 15 [1,3,0,11,12,9,0,10,6,0,14,8,5,2] [] Required := by
  refine priced 9997 [(333,p 0xe9ca48c520a92730939439c834618830c2),(1000,p 0x5cb52452904c839839ca24418820c2),(334,p 0xa52839ce)] ?_
  decide +kernel

theorem step33059 : Forces 15 137 14 [1,3,0,11,12,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37444⟩, True.intro⟩, True.intro⟩, step37445⟩, step37446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25146 : Forces 15 137 13 [1,3,0,11,12,9,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33059
  decide +kernel

theorem step25147 : Forces 15 137 13 [1,3,0,11,0,9,12,10,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step25148 : Forces 15 137 13 [1,3,0,11,0,9,0,10,6,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step25149 : Forces 15 137 13 [1,3,0,11,0,9,0,10,6,0,12,8,5,2] [] Required := by
  refine priced 10002 [(294,p 0x1d394918a41524e622394834518828c2),(1177,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step14112 : Forces 15 137 12 [1,3,0,11,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25145⟩, True.intro⟩, step25146⟩, True.intro⟩, step25147⟩, True.intro⟩, True.intro⟩, step25148⟩, step25149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25150 : Forces 15 137 13 [1,3,0,0,11,9,0,10,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step25151 : Forces 15 137 13 [1,3,12,0,11,9,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37447 : Forces 15 137 15 [1,3,0,12,11,9,0,10,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step37448 : Forces 15 137 15 [1,3,14,12,11,9,0,10,6,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c8),(2,p 0x1d5cb52452904c839839ca),(2,p 0x5d529492239cc)] ?_
  decide +kernel

theorem step37449 : Forces 15 137 15 [1,3,0,12,11,9,14,10,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step37450 : Forces 15 137 15 [1,3,0,12,11,9,0,10,6,14,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step37451 : Forces 15 137 15 [1,3,0,12,11,9,0,10,6,0,14,8,5,2] [] Required := by
  refine priced 10006 [(556,p 0xe9ca48c520a92730939439c834618830c2),(1111,p 0x1529492239cc1c318818c2),(555,p 0x39ce)] ?_
  decide +kernel

theorem step33060 : Forces 15 137 14 [1,3,0,12,11,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37449⟩, True.intro⟩, True.intro⟩, step37450⟩, step37451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25152 : Forces 15 137 13 [1,3,0,12,11,9,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33060
  decide +kernel

theorem step25153 : Forces 15 137 13 [1,3,0,0,11,9,12,10,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(513,p 0x1d74e5245a90294714a31134618830c2),(256,p 0x3ab94a48b1c318818c2),(1026,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step25154 : Forces 15 137 13 [1,3,0,0,11,9,0,10,6,12,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d439691ab41528e612729134618830c2),(2,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step25155 : Forces 15 137 13 [1,3,0,0,11,9,0,10,6,0,12,8,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step14113 : Forces 15 137 12 [1,3,0,0,11,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25151⟩, step25152⟩, True.intro⟩, True.intro⟩, step25153⟩, True.intro⟩, True.intro⟩, step25154⟩, step25155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14114 : Forces 15 137 12 [1,3,0,0,0,9,11,10,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(294,p 0x3ac96a48a520528e44d24418820c2),(882,p 0x1d5cb52452903cd24418820c2),(295,p 0x1d5ca52452903cd24318818c2),(588,p 0x1954a524529034b1c318818c2),(588,p 0x294a162108)] ?_
  decide +kernel

theorem step14115 : Forces 15 137 12 [1,3,0,0,0,9,0,10,6,11,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x74e5a872d239682e51cc4d134618830c2),(256,p 0x2d6b2239cc34b1c318818c2),(513,p 0x2d6b2239cc3491c318818c2),(513,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step14116 : Forces 15 137 12 [1,3,0,0,0,9,0,10,6,0,11,8,5,2] [] Required := by
  refine priced 4998 [(128,p 0x3a729239482e51cc4d134618830c2),(513,p 0x2e5a9229482641cc3cd24418820c2),(128,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step6095 : Forces 15 137 11 [1,3,0,0,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14111⟩, step14112⟩, step14113⟩, True.intro⟩, step14114⟩, True.intro⟩, True.intro⟩, step14115⟩, step14116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6096 : Forces 15 137 11 [1,3,0,0,0,9,0,0,6,10,0,8,5,2] [] Required := by
  refine priced 10003 [(370,p 0xe9cb50e5a4baa51cc44f34618830c2),(371,p 0xe9cb50e5a4baa51cc44f2c518828c2),(370,p 0xb5ac99e39cc2c91c318818c2),(1111,p 0x44739c59218c6)] ?_
  decide +kernel

theorem step6097 : Forces 15 137 11 [1,3,0,0,0,9,0,0,6,0,10,8,5,2] [] Required := by
  refine priced 10002 [(233,p 0x74e524caa49cc4cf34618830c2),(67,p 0x74e524ba649cc44f34618830c2),(100,p 0x74c524aa649cc44f24418820c2),(767,p 0x5cb524aa641cc3cd24418820c2),(400,p 0x5ca5249a239cc34b1c318818c2),(133,p 0x739c294a)] ?_
  decide +kernel

theorem step2566 : Forces 15 137 10 [1,3,0,0,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step6090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6091⟩, step6092⟩, step6093⟩, True.intro⟩, step6094⟩, step6095⟩, True.intro⟩, step6096⟩, step6097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
