import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step14047 : Forces 15 137 12 [1,3,0,9,0,10,0,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step14048 : Forces 15 137 12 [1,3,11,9,0,10,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14049 : Forces 15 137 12 [1,3,0,9,11,10,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(323,p 0x75d39492ea94730939441c834618830c2),(322,p 0x75d39492ea92730939441c834618830c2),(323,p 0x3ab94a4954c839839ca2c418820c2)] ?_
  decide +kernel

theorem step24994 : Forces 15 137 13 [1,3,0,9,0,10,11,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24995 : Forces 15 137 13 [1,3,12,9,0,10,11,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step24996 : Forces 15 137 13 [1,3,0,9,12,10,11,0,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step24997 : Forces 15 137 13 [1,3,0,9,0,10,11,12,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step37277 : Forces 15 137 15 [1,3,0,9,0,10,11,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37278 : Forces 15 137 15 [1,3,14,9,0,10,11,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step41466 : Forces 15 137 17 [1,3,0,9,14,10,11,0,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41467 : Forces 15 137 17 [1,3,16,9,14,10,11,0,6,12,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0xe9cb50e5a4a948389418420a),(2000,p 0xb5ac4a10)] ?_
  decide +kernel

theorem step41468 : Forces 15 137 17 [1,3,0,9,14,10,11,16,6,12,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 33 ?_
  decide +kernel

theorem step41469 : Forces 15 137 17 [1,3,0,9,14,10,11,0,6,12,16,8,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step39866 : Forces 15 137 16 [1,3,0,9,14,10,11,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41468⟩, True.intro⟩, True.intro⟩, step41469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37279 : Forces 15 137 15 [1,3,0,9,14,10,11,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39866
  decide +kernel

theorem step41470 : Forces 15 137 17 [1,3,0,9,0,10,11,14,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41471 : Forces 15 137 17 [1,3,16,9,0,10,11,14,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step41472 : Forces 15 137 17 [1,3,0,9,16,10,11,14,6,12,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step41473 : Forces 15 137 17 [1,3,0,9,0,10,11,14,6,12,16,8,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step39867 : Forces 15 137 16 [1,3,0,9,0,10,11,14,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41471⟩, True.intro⟩, step41472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37280 : Forces 15 137 15 [1,3,0,9,0,10,11,14,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39867
  decide +kernel

theorem step37281 : Forces 15 137 15 [1,3,0,9,0,10,11,0,6,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33026 : Forces 15 137 14 [1,3,0,9,0,10,11,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step37277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37278⟩, True.intro⟩, step37279⟩, True.intro⟩, True.intro⟩, step37280⟩, True.intro⟩, True.intro⟩, step37281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24998 : Forces 15 137 13 [1,3,0,9,0,10,11,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33026
  decide +kernel

theorem step24999 : Forces 15 137 13 [1,3,0,9,0,10,11,0,6,0,12,8,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step14050 : Forces 15 137 12 [1,3,0,9,0,10,11,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step24994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24995⟩, True.intro⟩, step24996⟩, True.intro⟩, True.intro⟩, step24997⟩, True.intro⟩, step24998⟩, step24999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25000 : Forces 15 137 13 [1,3,0,9,0,10,0,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step25001 : Forces 15 137 13 [1,3,12,9,0,10,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37282 : Forces 15 137 15 [1,3,0,9,12,10,0,11,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step37283 : Forces 15 137 15 [1,3,14,9,12,10,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step37284 : Forces 15 137 15 [1,3,0,9,12,10,14,11,6,0,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step37285 : Forces 15 137 15 [1,3,0,9,12,10,0,11,6,14,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step37286 : Forces 15 137 15 [1,3,0,9,12,10,0,11,6,0,14,8,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step33027 : Forces 15 137 14 [1,3,0,9,12,10,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37284⟩, True.intro⟩, True.intro⟩, step37285⟩, step37286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25002 : Forces 15 137 13 [1,3,0,9,12,10,0,11,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33027
  decide +kernel

theorem step25003 : Forces 15 137 13 [1,3,0,9,0,10,12,11,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step37287 : Forces 15 137 15 [1,3,0,9,0,10,0,11,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step37288 : Forces 15 137 15 [1,3,14,9,0,10,0,11,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step37289 : Forces 15 137 15 [1,3,0,9,14,10,0,11,6,12,0,8,5,2] [] Required := by
  refine priced 9997 [(357,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(357,p 0x1d396a1cb48c5a0a94730839439c834618830c2),(1429,p 0x739c18c6)] ?_
  decide +kernel

theorem step41474 : Forces 15 137 17 [1,3,0,9,0,10,14,11,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41475 : Forces 15 137 17 [1,3,16,9,0,10,14,11,6,12,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step41476 : Forces 15 137 17 [1,3,0,9,16,10,14,11,6,12,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step41477 : Forces 15 137 17 [1,3,0,9,0,10,14,11,6,12,16,8,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step39868 : Forces 15 137 16 [1,3,0,9,0,10,14,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41475⟩, True.intro⟩, step41476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37290 : Forces 15 137 15 [1,3,0,9,0,10,14,11,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39868
  decide +kernel

theorem step37291 : Forces 15 137 15 [1,3,0,9,0,10,0,11,6,12,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step33028 : Forces 15 137 14 [1,3,0,9,0,10,0,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step37287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37288⟩, True.intro⟩, step37289⟩, True.intro⟩, step37290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25004 : Forces 15 137 13 [1,3,0,9,0,10,0,11,6,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33028
  decide +kernel

theorem step25005 : Forces 15 137 13 [1,3,0,9,0,10,0,11,6,0,12,8,5,2] [] Required := by
  refine priced 10002 [(294,p 0x1d394918a41524e622394834518828c2),(1177,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step14051 : Forces 15 137 12 [1,3,0,9,0,10,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25001⟩, True.intro⟩, step25002⟩, True.intro⟩, step25003⟩, True.intro⟩, True.intro⟩, step25004⟩, step25005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25006 : Forces 15 137 13 [1,3,0,9,0,10,0,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step25007 : Forces 15 137 13 [1,3,12,9,0,10,0,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step25008 : Forces 15 137 13 [1,3,0,9,12,10,0,0,6,11,0,8,5,2] [] Required := by
  refine priced 9997 [(127,p 0x3a72d439692ea94730939441c83c618830c2),(506,p 0x3a72d439692ea94730939441c834618830c2),(126,p 0x3a72d439692ea94730839439c834618830c2),(127,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step37292 : Forces 15 137 15 [1,3,0,9,0,10,12,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37293 : Forces 15 137 15 [1,3,14,9,0,10,12,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step37294 : Forces 15 137 15 [1,3,0,9,14,10,12,0,6,11,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step41478 : Forces 15 137 17 [1,3,0,9,0,10,12,14,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41479 : Forces 15 137 17 [1,3,16,9,0,10,12,14,6,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step41480 : Forces 15 137 17 [1,3,0,9,16,10,12,14,6,11,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step41481 : Forces 15 137 17 [1,3,0,9,0,10,12,14,6,11,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step39869 : Forces 15 137 16 [1,3,0,9,0,10,12,14,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41479⟩, True.intro⟩, step41480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37295 : Forces 15 137 15 [1,3,0,9,0,10,12,14,6,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39869
  decide +kernel

theorem step37296 : Forces 15 137 15 [1,3,0,9,0,10,12,0,6,11,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step33029 : Forces 15 137 14 [1,3,0,9,0,10,12,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step37292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37293⟩, True.intro⟩, step37294⟩, True.intro⟩, True.intro⟩, step37295⟩, True.intro⟩, True.intro⟩, step37296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25009 : Forces 15 137 13 [1,3,0,9,0,10,12,0,6,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33029
  decide +kernel

theorem step37297 : Forces 15 137 15 [1,3,0,9,0,10,0,12,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step37298 : Forces 15 137 15 [1,3,14,9,0,10,0,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step37299 : Forces 15 137 15 [1,3,0,9,14,10,0,12,6,11,0,8,5,2] [] Required := by
  refine priced 9997 [(357,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(357,p 0x1d396a1cb48c5a0a94730839439c834618830c2),(1429,p 0x739c18c6)] ?_
  decide +kernel

theorem step41482 : Forces 15 137 17 [1,3,0,9,0,10,14,12,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41483 : Forces 15 137 17 [1,3,16,9,0,10,14,12,6,11,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step41484 : Forces 15 137 17 [1,3,0,9,16,10,14,12,6,11,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step41485 : Forces 15 137 17 [1,3,0,9,0,10,14,12,6,11,16,8,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step39870 : Forces 15 137 16 [1,3,0,9,0,10,14,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41483⟩, True.intro⟩, step41484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37300 : Forces 15 137 15 [1,3,0,9,0,10,14,12,6,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39870
  decide +kernel

theorem step37301 : Forces 15 137 15 [1,3,0,9,0,10,0,12,6,11,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step33030 : Forces 15 137 14 [1,3,0,9,0,10,0,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step37297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37298⟩, True.intro⟩, step37299⟩, True.intro⟩, step37300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25010 : Forces 15 137 13 [1,3,0,9,0,10,0,12,6,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33030
  decide +kernel

theorem step25011 : Forces 15 137 13 [1,3,0,9,0,10,0,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step14052 : Forces 15 137 12 [1,3,0,9,0,10,0,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step25006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25007⟩, True.intro⟩, step25008⟩, True.intro⟩, step25009⟩, step25010⟩, True.intro⟩, True.intro⟩, step25011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14053 : Forces 15 137 12 [1,3,0,9,0,10,0,0,6,0,11,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x325a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step6077 : Forces 15 137 11 [1,3,0,9,0,10,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14048⟩, True.intro⟩, step14049⟩, True.intro⟩, step14050⟩, step14051⟩, True.intro⟩, step14052⟩, step14053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14054 : Forces 15 137 12 [1,3,0,9,0,0,10,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14055 : Forces 15 137 12 [1,3,11,9,0,0,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step25012 : Forces 15 137 13 [1,3,0,9,11,0,10,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step25013 : Forces 15 137 13 [1,3,12,9,11,0,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37302 : Forces 15 137 15 [1,3,0,9,11,12,10,0,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step37303 : Forces 15 137 15 [1,3,14,9,11,12,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step37304 : Forces 15 137 15 [1,3,0,9,11,12,10,14,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step37305 : Forces 15 137 15 [1,3,0,9,11,12,10,0,6,14,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step37306 : Forces 15 137 15 [1,3,0,9,11,12,10,0,6,0,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step33031 : Forces 15 137 14 [1,3,0,9,11,12,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37304⟩, True.intro⟩, step37305⟩, step37306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25014 : Forces 15 137 13 [1,3,0,9,11,12,10,0,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33031
  decide +kernel

theorem step37307 : Forces 15 137 15 [1,3,0,9,11,0,10,12,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step37308 : Forces 15 137 15 [1,3,14,9,11,0,10,12,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step41486 : Forces 15 137 17 [1,3,0,9,11,14,10,12,6,0,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step41487 : Forces 15 137 17 [1,3,16,9,11,14,10,12,6,0,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step41488 : Forces 15 137 17 [1,3,0,9,11,14,10,12,6,16,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step41489 : Forces 15 137 17 [1,3,0,9,11,14,10,12,6,0,16,8,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step39871 : Forces 15 137 16 [1,3,0,9,11,14,10,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step41486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41488⟩, step41489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37309 : Forces 15 137 15 [1,3,0,9,11,14,10,12,6,0,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39871
  decide +kernel

theorem step37310 : Forces 15 137 15 [1,3,0,9,11,0,10,12,6,14,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step37311 : Forces 15 137 15 [1,3,0,9,11,0,10,12,6,0,14,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step33032 : Forces 15 137 14 [1,3,0,9,11,0,10,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37308⟩, True.intro⟩, True.intro⟩, step37309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37310⟩, step37311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25015 : Forces 15 137 13 [1,3,0,9,11,0,10,12,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33032
  decide +kernel

theorem step25016 : Forces 15 137 13 [1,3,0,9,11,0,10,0,6,12,0,8,5,2] [] Required := by
  refine priced 10002 [(968,p 0x3a72d431692a520e4c731439882c518828c2),(322,p 0x16b59321071e318a24318818c2),(1291,p 0x8420318c)] ?_
  decide +kernel

theorem step25017 : Forces 15 137 13 [1,3,0,9,11,0,10,0,6,0,12,8,5,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step14056 : Forces 15 137 12 [1,3,0,9,11,0,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25013⟩, True.intro⟩, True.intro⟩, step25014⟩, True.intro⟩, step25015⟩, True.intro⟩, step25016⟩, step25017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25018 : Forces 15 137 13 [1,3,0,9,0,11,10,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step25019 : Forces 15 137 13 [1,3,12,9,0,11,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step25020 : Forces 15 137 13 [1,3,0,9,12,11,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step25021 : Forces 15 137 13 [1,3,0,9,0,11,10,12,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step37312 : Forces 15 137 15 [1,3,0,9,0,11,10,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37313 : Forces 15 137 15 [1,3,14,9,0,11,10,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step41490 : Forces 15 137 17 [1,3,0,9,14,11,10,0,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41491 : Forces 15 137 17 [1,3,16,9,14,11,10,0,6,12,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step41492 : Forces 15 137 17 [1,3,0,9,14,11,10,16,6,12,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step41493 : Forces 15 137 17 [1,3,0,9,14,11,10,0,6,12,16,8,5,2] [] Required := by
  refine collision 3 6 8 11 34 ?_
  decide +kernel

theorem step39872 : Forces 15 137 16 [1,3,0,9,14,11,10,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41492⟩, True.intro⟩, True.intro⟩, step41493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37314 : Forces 15 137 15 [1,3,0,9,14,11,10,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39872
  decide +kernel

theorem step41494 : Forces 15 137 17 [1,3,0,9,0,11,10,14,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41495 : Forces 15 137 17 [1,3,16,9,0,11,10,14,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step42339 : Forces 15 137 18 [1,3,0,9,16,11,10,14,6,12,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42340 : Forces 15 137 18 [1,3,17,9,16,11,10,14,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step42341 : Forces 15 137 18 [1,3,0,9,16,11,10,14,6,12,17,8,5,2] [] Required := by
  refine collision 7 10 10 14 32 ?_
  decide +kernel

theorem step41496 : Forces 15 137 17 [1,3,0,9,16,11,10,14,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step42339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41497 : Forces 15 137 17 [1,3,0,9,0,11,10,14,6,12,16,8,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step39873 : Forces 15 137 16 [1,3,0,9,0,11,10,14,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step41494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41495⟩, True.intro⟩, step41496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37315 : Forces 15 137 15 [1,3,0,9,0,11,10,14,6,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39873
  decide +kernel

theorem step37316 : Forces 15 137 15 [1,3,0,9,0,11,10,0,6,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33033 : Forces 15 137 14 [1,3,0,9,0,11,10,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step37312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37313⟩, True.intro⟩, step37314⟩, True.intro⟩, True.intro⟩, step37315⟩, True.intro⟩, True.intro⟩, step37316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25022 : Forces 15 137 13 [1,3,0,9,0,11,10,0,6,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33033
  decide +kernel

theorem step25023 : Forces 15 137 13 [1,3,0,9,0,11,10,0,6,0,12,8,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step14057 : Forces 15 137 12 [1,3,0,9,0,11,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25019⟩, True.intro⟩, step25020⟩, True.intro⟩, True.intro⟩, step25021⟩, True.intro⟩, step25022⟩, step25023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25024 : Forces 15 137 13 [1,3,0,9,0,0,10,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step25025 : Forces 15 137 13 [1,3,12,9,0,0,10,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step25026 : Forces 15 137 13 [1,3,0,9,12,0,10,11,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step25027 : Forces 15 137 13 [1,3,0,9,0,12,10,11,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step37317 : Forces 15 137 15 [1,3,0,9,0,0,10,11,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step37318 : Forces 15 137 15 [1,3,14,9,0,0,10,11,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step37319 : Forces 15 137 15 [1,3,0,9,14,0,10,11,6,12,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a45ad04c831439882c518828c2),(834,p 0xb5ac318c1c318818c2),(1666,p 0x318c)] ?_
  decide +kernel

theorem step37320 : Forces 15 137 15 [1,3,0,9,0,14,10,11,6,12,0,8,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0xb5ac294a1c318818c2),(2667,p 0x294a)] ?_
  decide +kernel

theorem step37321 : Forces 15 137 15 [1,3,0,9,0,0,10,11,6,12,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step33034 : Forces 15 137 14 [1,3,0,9,0,0,10,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step37317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37318⟩, True.intro⟩, step37319⟩, step37320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25028 : Forces 15 137 13 [1,3,0,9,0,0,10,11,6,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33034
  decide +kernel

theorem step25029 : Forces 15 137 13 [1,3,0,9,0,0,10,11,6,0,12,8,5,2] [] Required := by
  refine collision 6 9 10 14 27 ?_
  decide +kernel

theorem step14058 : Forces 15 137 12 [1,3,0,9,0,0,10,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25025⟩, True.intro⟩, step25026⟩, step25027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25028⟩, step25029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25030 : Forces 15 137 13 [1,3,0,9,0,0,10,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step25031 : Forces 15 137 13 [1,3,12,9,0,0,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step25032 : Forces 15 137 13 [1,3,0,9,12,0,10,0,6,11,0,8,5,2] [] Required := by
  refine priced 10002 [(968,p 0x3a72d431692a520e4c731439882c518828c2),(322,p 0x16b59321071e318a24318818c2),(1291,p 0x8420318c)] ?_
  decide +kernel

theorem step37322 : Forces 15 137 15 [1,3,0,9,0,12,10,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37323 : Forces 15 137 15 [1,3,14,9,0,12,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step41498 : Forces 15 137 17 [1,3,0,9,14,12,10,0,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step41499 : Forces 15 137 17 [1,3,16,9,14,12,10,0,6,11,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x74e5a862d254a41c4a0c),(1667,p 0xb5ac4a10)] ?_
  decide +kernel

theorem step41500 : Forces 15 137 17 [1,3,0,9,14,12,10,16,6,11,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step41501 : Forces 15 137 17 [1,3,0,9,14,12,10,0,6,11,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 35 ?_
  decide +kernel

theorem step39874 : Forces 15 137 16 [1,3,0,9,14,12,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41500⟩, True.intro⟩, True.intro⟩, step41501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37324 : Forces 15 137 15 [1,3,0,9,14,12,10,0,6,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39874
  decide +kernel

theorem step41502 : Forces 15 137 17 [1,3,0,9,0,12,10,14,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41503 : Forces 15 137 17 [1,3,16,9,0,12,10,14,6,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step42508 : Forces 15 137 19 [1,3,0,9,16,12,10,14,6,11,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42509 : Forces 15 137 19 [1,3,18,9,16,12,10,14,6,11,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step42510 : Forces 15 137 19 [1,3,0,9,16,12,10,14,6,11,18,8,5,2] [] Required := by
  refine collision 7 10 10 13 31 ?_
  decide +kernel

theorem step42342 : Forces 15 137 18 [1,3,0,9,16,12,10,14,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41504 : Forces 15 137 17 [1,3,0,9,16,12,10,14,6,11,0,8,5,2] [] Required := by
  refine advance 8 10 ?_ step42342
  decide +kernel

theorem step41505 : Forces 15 137 17 [1,3,0,9,0,12,10,14,6,11,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step39875 : Forces 15 137 16 [1,3,0,9,0,12,10,14,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step41502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41503⟩, True.intro⟩, step41504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37325 : Forces 15 137 15 [1,3,0,9,0,12,10,14,6,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39875
  decide +kernel

theorem step37326 : Forces 15 137 15 [1,3,0,9,0,12,10,0,6,11,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step33035 : Forces 15 137 14 [1,3,0,9,0,12,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step37322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37323⟩, True.intro⟩, step37324⟩, True.intro⟩, True.intro⟩, step37325⟩, True.intro⟩, True.intro⟩, step37326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25033 : Forces 15 137 13 [1,3,0,9,0,12,10,0,6,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33035
  decide +kernel

theorem step25034 : Forces 15 137 13 [1,3,0,9,0,0,10,12,6,11,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x1d396a1cb48b5a09a239482c518828c2),(1,p 0xe98b50b5a489e314824418820c2),(5,p 0x34529418c6)] ?_
  decide +kernel

theorem step25035 : Forces 15 137 13 [1,3,0,9,0,0,10,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14059 : Forces 15 137 12 [1,3,0,9,0,0,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step25030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25031⟩, True.intro⟩, step25032⟩, step25033⟩, True.intro⟩, step25034⟩, True.intro⟩, True.intro⟩, step25035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14060 : Forces 15 137 12 [1,3,0,9,0,0,10,0,6,0,11,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72925ca41c99e39482c518828c2),(4,p 0x2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step6078 : Forces 15 137 11 [1,3,0,9,0,0,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14055⟩, True.intro⟩, step14056⟩, step14057⟩, True.intro⟩, step14058⟩, True.intro⟩, step14059⟩, step14060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14061 : Forces 15 137 12 [1,3,0,9,0,0,0,10,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a9a2394834518828c2),(2,p 0xeae5a9229482689e314824418820c2),(2,p 0x1754a52489e314a1c318818c2)] ?_
  decide +kernel

theorem step14062 : Forces 15 137 12 [1,3,11,9,0,0,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step25036 : Forces 15 137 13 [1,3,0,9,11,0,0,10,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step25037 : Forces 15 137 13 [1,3,12,9,11,0,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37327 : Forces 15 137 15 [1,3,0,9,11,12,0,10,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step37328 : Forces 15 137 15 [1,3,14,9,11,12,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step42343 : Forces 15 137 18 [1,3,0,9,11,12,14,10,6,0,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step42344 : Forces 15 137 18 [1,3,17,9,11,12,14,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step42345 : Forces 15 137 18 [1,3,0,9,11,12,14,10,6,17,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step42346 : Forces 15 137 18 [1,3,0,9,11,12,14,10,6,0,17,8,5,2] [] Required := by
  refine collision 3 6 10 14 32 ?_
  decide +kernel

theorem step41506 : Forces 15 137 17 [1,3,0,9,11,12,14,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42345⟩, step42346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39876 : Forces 15 137 16 [1,3,0,9,11,12,14,10,6,0,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step41506
  decide +kernel

theorem step37329 : Forces 15 137 15 [1,3,0,9,11,12,14,10,6,0,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39876
  decide +kernel

theorem step37330 : Forces 15 137 15 [1,3,0,9,11,12,0,10,6,14,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step37331 : Forces 15 137 15 [1,3,0,9,11,12,0,10,6,0,14,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0xe9ca48c520a92730939441c834618830c2),(833,p 0x2e529229482641cc24418820c2),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step33036 : Forces 15 137 14 [1,3,0,9,11,12,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37329⟩, True.intro⟩, True.intro⟩, step37330⟩, step37331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25038 : Forces 15 137 13 [1,3,0,9,11,12,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33036
  decide +kernel

theorem step37332 : Forces 15 137 15 [1,3,0,9,11,0,12,10,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step37333 : Forces 15 137 15 [1,3,14,9,11,0,12,10,6,0,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c99062873103186),(2,p 0x1d5cb52452904473143188),(2,p 0x5d529491e318a)] ?_
  decide +kernel

theorem step42347 : Forces 15 137 18 [1,3,0,9,11,14,12,10,6,0,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step42348 : Forces 15 137 18 [1,3,17,9,11,14,12,10,6,0,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step42511 : Forces 15 137 19 [1,3,0,9,11,14,12,10,6,17,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42512 : Forces 15 137 19 [1,3,18,9,11,14,12,10,6,17,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step42513 : Forces 15 137 19 [1,3,0,9,11,14,12,10,6,17,18,8,5,2] [] Required := by
  refine collision 7 10 10 14 33 ?_
  decide +kernel

theorem step42349 : Forces 15 137 18 [1,3,0,9,11,14,12,10,6,17,0,8,5,2] [] Required := by
  refine splitGap ?_ step42511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42350 : Forces 15 137 18 [1,3,0,9,11,14,12,10,6,0,17,8,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step41507 : Forces 15 137 17 [1,3,0,9,11,14,12,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42349⟩, step42350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39877 : Forces 15 137 16 [1,3,0,9,11,14,12,10,6,0,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step41507
  decide +kernel

theorem step37334 : Forces 15 137 15 [1,3,0,9,11,14,12,10,6,0,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39877
  decide +kernel

theorem step37335 : Forces 15 137 15 [1,3,0,9,11,0,12,10,6,14,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step37336 : Forces 15 137 15 [1,3,0,9,11,0,12,10,6,0,14,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step33037 : Forces 15 137 14 [1,3,0,9,11,0,12,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37333⟩, True.intro⟩, True.intro⟩, step37334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37335⟩, step37336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25039 : Forces 15 137 13 [1,3,0,9,11,0,12,10,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33037
  decide +kernel

theorem step25040 : Forces 15 137 13 [1,3,0,9,11,0,0,10,6,12,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x3a72d4356916b4154c8314398834518828c2),(769,p 0x2d6b1e318c1c318818c2),(1539,p 0x1e318c)] ?_
  decide +kernel

theorem step25041 : Forces 15 137 13 [1,3,0,9,11,0,0,10,6,0,12,8,5,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step14063 : Forces 15 137 12 [1,3,0,9,11,0,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25037⟩, True.intro⟩, True.intro⟩, step25038⟩, step25039⟩, True.intro⟩, True.intro⟩, step25040⟩, step25041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25042 : Forces 15 137 13 [1,3,0,9,0,11,0,10,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step25043 : Forces 15 137 13 [1,3,12,9,0,11,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step37337 : Forces 15 137 15 [1,3,0,9,12,11,0,10,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step37338 : Forces 15 137 15 [1,3,14,9,12,11,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step37339 : Forces 15 137 15 [1,3,0,9,12,11,14,10,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d5ca524529024418820c2),(1666,p 0x2e5294),(1667,p 0x5294)] ?_
  decide +kernel

theorem step37340 : Forces 15 137 15 [1,3,0,9,12,11,0,10,6,14,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac39ce1c318818c2),(667,p 0x39ce)] ?_
  decide +kernel

theorem step37341 : Forces 15 137 15 [1,3,0,9,12,11,0,10,6,0,14,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0xe9ca48c520a92730939441c834618830c2),(833,p 0x2e529229482641cc24418820c2),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step33038 : Forces 15 137 14 [1,3,0,9,12,11,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step37337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37339⟩, True.intro⟩, True.intro⟩, step37340⟩, step37341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25044 : Forces 15 137 13 [1,3,0,9,12,11,0,10,6,0,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33038
  decide +kernel

theorem step25045 : Forces 15 137 13 [1,3,0,9,0,11,12,10,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step25046 : Forces 15 137 13 [1,3,0,9,0,11,0,10,6,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step25047 : Forces 15 137 13 [1,3,0,9,0,11,0,10,6,0,12,8,5,2] [] Required := by
  refine priced 10002 [(294,p 0x1d394918a41524e622394834518828c2),(1177,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step14064 : Forces 15 137 12 [1,3,0,9,0,11,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25043⟩, True.intro⟩, step25044⟩, True.intro⟩, step25045⟩, True.intro⟩, True.intro⟩, step25046⟩, step25047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25048 : Forces 15 137 13 [1,3,0,9,0,0,11,10,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step25049 : Forces 15 137 13 [1,3,12,9,0,0,11,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step25050 : Forces 15 137 13 [1,3,0,9,12,0,11,10,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step25051 : Forces 15 137 13 [1,3,0,9,0,12,11,10,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step25052 : Forces 15 137 13 [1,3,0,9,0,0,11,10,6,12,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x1d396a1cb48b5a09a239482c518828c2),(1,p 0xe98b50b5a489e314824418820c2),(5,p 0x34529418c6)] ?_
  decide +kernel

theorem step25053 : Forces 15 137 13 [1,3,0,9,0,0,11,10,6,0,12,8,5,2] [] Required := by
  refine collision 6 9 10 14 27 ?_
  decide +kernel

theorem step14065 : Forces 15 137 12 [1,3,0,9,0,0,11,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25049⟩, True.intro⟩, step25050⟩, step25051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25052⟩, step25053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14066 : Forces 15 137 12 [1,3,0,9,0,0,0,10,6,11,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a86ad22d682a99e31482c518828c2),(1111,p 0xb5ac79a294a1c318818c2),(2963,p 0x79a294a)] ?_
  decide +kernel

theorem step14067 : Forces 15 137 12 [1,3,0,9,0,0,0,10,6,0,11,8,5,2] [] Required := by
  refine priced 9996 [(123,p 0x3a729239482eaa6414834618830c2),(124,p 0x3a62922d482a9a231482c518828c2),(247,p 0x325a9229482689e314824418820c2),(741,p 0x2e5a9229482689e314824418820c2),(246,p 0x2e5a9229482689a314824418820c2)] ?_
  decide +kernel

theorem step6079 : Forces 15 137 11 [1,3,0,9,0,0,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14062⟩, True.intro⟩, step14063⟩, step14064⟩, step14065⟩, True.intro⟩, True.intro⟩, step14066⟩, step14067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6080 : Forces 15 137 11 [1,3,0,9,0,0,0,0,6,10,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0xe9cb50e5a4baa99e39482c518828c2),(3077,p 0x44f34529418c6)] ?_
  decide +kernel

theorem step6081 : Forces 15 137 11 [1,3,0,9,0,0,0,0,6,0,10,8,5,2] [] Required := by
  refine priced 10000 [(435,p 0x74e524ba69a2394834518828c2),(869,p 0x5cb524aa689e314824418820c2),(435,p 0x14a5133cd2c529018c6)] ?_
  decide +kernel

end Pure15L137
