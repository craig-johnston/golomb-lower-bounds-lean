import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4586 : Forces 15 137 11 [1,3,0,6,0,0,0,0,9,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa9a2394834518828c2),(2,p 0x1d5cb524aa689e314824418820c2),(2,p 0x5d529492689e314a1c318818c2)] ?_
  decide +kernel

theorem step4587 : Forces 15 137 11 [1,3,10,6,0,0,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step4588 : Forces 15 137 11 [1,3,0,6,10,0,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0xeba62925d54c8314398834518828c2),(527,p 0xeb25a9255344731439882c518828c2),(526,p 0x5ca52889e318c),(526,p 0xa52889e318c)] ?_
  decide +kernel

theorem step10085 : Forces 15 137 12 [1,3,0,6,0,10,0,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step10086 : Forces 15 137 12 [1,3,11,6,0,10,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step10087 : Forces 15 137 12 [1,3,0,6,11,10,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10006 [(313,p 0x75d31492ea92730939441c834618830c2),(312,p 0x75d31492ea92730839439c834518828c2),(313,p 0x75d31492aa92730839439c834518828c2)] ?_
  decide +kernel

theorem step19258 : Forces 15 137 13 [1,3,0,6,0,10,11,0,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step19259 : Forces 15 137 13 [1,3,12,6,0,10,11,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19260 : Forces 15 137 13 [1,3,0,6,12,10,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca497290714830941442083c618830c2),(322,p 0x3ae9ca4972907148309414420834618830c2),(323,p 0xeae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step19261 : Forces 15 137 13 [1,3,0,6,0,10,11,12,9,0,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19262 : Forces 15 137 13 [1,3,0,6,0,10,11,0,9,12,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step19263 : Forces 15 137 13 [1,3,0,6,0,10,11,0,9,0,12,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d31492e520e250622394834518828c2),(1,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step10088 : Forces 15 137 12 [1,3,0,6,0,10,11,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step19258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19259⟩, True.intro⟩, step19260⟩, True.intro⟩, True.intro⟩, step19261⟩, True.intro⟩, step19262⟩, step19263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19264 : Forces 15 137 13 [1,3,0,6,0,10,0,11,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step19265 : Forces 15 137 13 [1,3,12,6,0,10,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19266 : Forces 15 137 13 [1,3,0,6,12,10,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 9997 [(417,p 0x3ae9ca48b520a92730939441c834618830c2),(416,p 0x3ae98a48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step19267 : Forces 15 137 13 [1,3,0,6,0,10,12,11,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae529229481e314824418820c2),(1666,p 0x5ca528294a),(1667,p 0x5294)] ?_
  decide +kernel

theorem step35897 : Forces 15 137 15 [1,3,0,6,0,10,0,11,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35898 : Forces 15 137 15 [1,3,14,6,0,10,0,11,9,12,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step35899 : Forces 15 137 15 [1,3,0,6,14,10,0,11,9,12,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step40582 : Forces 15 137 17 [1,3,0,6,0,10,14,11,9,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40583 : Forces 15 137 17 [1,3,16,6,0,10,14,11,9,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step40584 : Forces 15 137 17 [1,3,0,6,16,10,14,11,9,12,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 32 ?_
  decide +kernel

theorem step40585 : Forces 15 137 17 [1,3,0,6,0,10,14,11,9,12,16,8,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step38756 : Forces 15 137 16 [1,3,0,6,0,10,14,11,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step40582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40583⟩, True.intro⟩, step40584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35900 : Forces 15 137 15 [1,3,0,6,0,10,14,11,9,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step38756
  decide +kernel

theorem step35901 : Forces 15 137 15 [1,3,0,6,0,10,0,11,9,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step29738 : Forces 15 137 14 [1,3,0,6,0,10,0,11,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step35897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35898⟩, True.intro⟩, step35899⟩, True.intro⟩, step35900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19268 : Forces 15 137 13 [1,3,0,6,0,10,0,11,9,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step29738
  decide +kernel

theorem step19269 : Forces 15 137 13 [1,3,0,6,0,10,0,11,9,0,12,8,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step10089 : Forces 15 137 12 [1,3,0,6,0,10,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step19264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19265⟩, True.intro⟩, step19266⟩, True.intro⟩, step19267⟩, True.intro⟩, True.intro⟩, step19268⟩, step19269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19270 : Forces 15 137 13 [1,3,0,6,0,10,0,0,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step19271 : Forces 15 137 13 [1,3,12,6,0,10,0,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19272 : Forces 15 137 13 [1,3,0,6,12,10,0,0,9,11,0,8,5,2] [] Required := by
  refine priced 102 [(7,p 0x3a72d439692ea94730939441c834618830c2),(1,p 0x3a72d431692aa92730739439c834618830c2),(1,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step35902 : Forces 15 137 15 [1,3,0,6,0,10,12,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35903 : Forces 15 137 15 [1,3,14,6,0,10,12,0,9,11,0,8,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step35904 : Forces 15 137 15 [1,3,0,6,14,10,12,0,9,11,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step40586 : Forces 15 137 17 [1,3,0,6,0,10,12,14,9,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40587 : Forces 15 137 17 [1,3,16,6,0,10,12,14,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step40588 : Forces 15 137 17 [1,3,0,6,16,10,12,14,9,11,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step40589 : Forces 15 137 17 [1,3,0,6,0,10,12,14,9,11,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 35 ?_
  decide +kernel

theorem step38757 : Forces 15 137 16 [1,3,0,6,0,10,12,14,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step40586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40587⟩, True.intro⟩, step40588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35905 : Forces 15 137 15 [1,3,0,6,0,10,12,14,9,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step38757
  decide +kernel

theorem step35906 : Forces 15 137 15 [1,3,0,6,0,10,12,0,9,11,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step29739 : Forces 15 137 14 [1,3,0,6,0,10,12,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step35902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35903⟩, True.intro⟩, step35904⟩, True.intro⟩, True.intro⟩, step35905⟩, True.intro⟩, True.intro⟩, step35906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19273 : Forces 15 137 13 [1,3,0,6,0,10,12,0,9,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step29739
  decide +kernel

theorem step35907 : Forces 15 137 15 [1,3,0,6,0,10,0,12,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35908 : Forces 15 137 15 [1,3,14,6,0,10,0,12,9,11,0,8,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step35909 : Forces 15 137 15 [1,3,0,6,14,10,0,12,9,11,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step40590 : Forces 15 137 17 [1,3,0,6,0,10,14,12,9,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40591 : Forces 15 137 17 [1,3,16,6,0,10,14,12,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step40592 : Forces 15 137 17 [1,3,0,6,16,10,14,12,9,11,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 32 ?_
  decide +kernel

theorem step40593 : Forces 15 137 17 [1,3,0,6,0,10,14,12,9,11,16,8,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step38758 : Forces 15 137 16 [1,3,0,6,0,10,14,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step40590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40591⟩, True.intro⟩, step40592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35910 : Forces 15 137 15 [1,3,0,6,0,10,14,12,9,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step38758
  decide +kernel

theorem step35911 : Forces 15 137 15 [1,3,0,6,0,10,0,12,9,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step29740 : Forces 15 137 14 [1,3,0,6,0,10,0,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step35907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35908⟩, True.intro⟩, step35909⟩, True.intro⟩, step35910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19274 : Forces 15 137 13 [1,3,0,6,0,10,0,12,9,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step29740
  decide +kernel

theorem step19275 : Forces 15 137 13 [1,3,0,6,0,10,0,0,9,11,12,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step10090 : Forces 15 137 12 [1,3,0,6,0,10,0,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step19270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19271⟩, True.intro⟩, step19272⟩, True.intro⟩, step19273⟩, step19274⟩, True.intro⟩, True.intro⟩, step19275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10091 : Forces 15 137 12 [1,3,0,6,0,10,0,0,9,0,11,8,5,2] [] Required := by
  refine priced 9997 [(222,p 0x3a72925d524e626394834618830c2),(222,p 0x3a72925d324e62239482c518828c2),(889,p 0x2e5a9255320e61e314824418820c2),(223,p 0x44739c294a)] ?_
  decide +kernel

theorem step4589 : Forces 15 137 11 [1,3,0,6,0,10,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step10085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10086⟩, True.intro⟩, step10087⟩, True.intro⟩, step10088⟩, step10089⟩, True.intro⟩, step10090⟩, step10091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10092 : Forces 15 137 12 [1,3,0,6,0,0,10,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step10093 : Forces 15 137 12 [1,3,11,6,0,0,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step10094 : Forces 15 137 12 [1,3,0,6,11,0,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 61 [(4,p 0x75d31492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c731439882c518828c2),(1,p 0x7592d492a520e4c731439882c418820c2)] ?_
  decide +kernel

theorem step19276 : Forces 15 137 13 [1,3,0,6,0,11,10,0,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step19277 : Forces 15 137 13 [1,3,12,6,0,11,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19278 : Forces 15 137 13 [1,3,0,6,12,11,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca497290714830941442083c618830c2),(322,p 0x3ae9ca4972907148309414420834618830c2),(323,p 0xeae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step19279 : Forces 15 137 13 [1,3,0,6,0,11,10,12,9,0,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19280 : Forces 15 137 13 [1,3,0,6,0,11,10,0,9,12,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step19281 : Forces 15 137 13 [1,3,0,6,0,11,10,0,9,0,12,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d31492e520e250622394834518828c2),(1,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step10095 : Forces 15 137 12 [1,3,0,6,0,11,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step19276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19277⟩, True.intro⟩, step19278⟩, True.intro⟩, True.intro⟩, step19279⟩, True.intro⟩, step19280⟩, step19281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10096 : Forces 15 137 12 [1,3,0,6,0,0,10,11,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(667,p 0x75d314914a40a51c9a239482c518828c2),(666,p 0x3ab94a48a52089a314824418820c2),(667,p 0x294a1a294a)] ?_
  decide +kernel

theorem step10097 : Forces 15 137 12 [1,3,0,6,0,0,10,0,9,11,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a85ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step10098 : Forces 15 137 12 [1,3,0,6,0,0,10,0,9,0,11,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a62925ca41c9a2394834518828c2),(1,p 0x2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step4590 : Forces 15 137 11 [1,3,0,6,0,0,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step10092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10093⟩, True.intro⟩, step10094⟩, step10095⟩, True.intro⟩, step10096⟩, True.intro⟩, step10097⟩, step10098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10099 : Forces 15 137 12 [1,3,0,6,0,0,0,10,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a9a2394834518828c2),(2,p 0xeae5a9229482689e314824418820c2),(2,p 0x1754a52489e314a1c318818c2)] ?_
  decide +kernel

theorem step10100 : Forces 15 137 12 [1,3,11,6,0,0,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step19282 : Forces 15 137 13 [1,3,0,6,11,0,0,10,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step19283 : Forces 15 137 13 [1,3,12,6,11,0,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19284 : Forces 15 137 13 [1,3,0,6,11,12,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 9997 [(417,p 0x3ae9ca48b520a92730939441c834618830c2),(416,p 0x3ae98a48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step19285 : Forces 15 137 13 [1,3,0,6,11,0,12,10,9,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ae96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19286 : Forces 15 137 13 [1,3,0,6,11,0,0,10,9,12,0,8,5,2] [] Required := by
  refine priced 9999 [(690,p 0x3a72d4316916b4154c8314398834518828c2),(344,p 0x1d316a16b49344731431882c518828c2),(1035,p 0x1e318c)] ?_
  decide +kernel

theorem step19287 : Forces 15 137 13 [1,3,0,6,11,0,0,10,9,0,12,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a4154c8314398834518828c2),(1,p 0x172d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step10101 : Forces 15 137 12 [1,3,0,6,11,0,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step19282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19283⟩, True.intro⟩, True.intro⟩, step19284⟩, step19285⟩, True.intro⟩, True.intro⟩, step19286⟩, step19287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19288 : Forces 15 137 13 [1,3,0,6,0,11,0,10,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step19289 : Forces 15 137 13 [1,3,12,6,0,11,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19290 : Forces 15 137 13 [1,3,0,6,12,11,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(645,p 0x3ae9ca48b520a92730939441c834618830c2),(323,p 0x1d5ca52452904c839839ca2c418820c2),(322,p 0xa52839ce)] ?_
  decide +kernel

theorem step19291 : Forces 15 137 13 [1,3,0,6,0,11,12,10,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae529229481e314824418820c2),(1666,p 0x5ca528294a),(1667,p 0x5294)] ?_
  decide +kernel

theorem step35912 : Forces 15 137 15 [1,3,0,6,0,11,0,10,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35913 : Forces 15 137 15 [1,3,14,6,0,11,0,10,9,12,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step35914 : Forces 15 137 15 [1,3,0,6,14,11,0,10,9,12,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step35915 : Forces 15 137 15 [1,3,0,6,0,11,14,10,9,12,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a1a314824418820c2),(3333,p 0x294a)] ?_
  decide +kernel

theorem step35916 : Forces 15 137 15 [1,3,0,6,0,11,0,10,9,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step29741 : Forces 15 137 14 [1,3,0,6,0,11,0,10,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step35912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35913⟩, True.intro⟩, step35914⟩, True.intro⟩, step35915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19292 : Forces 15 137 13 [1,3,0,6,0,11,0,10,9,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step29741
  decide +kernel

theorem step19293 : Forces 15 137 13 [1,3,0,6,0,11,0,10,9,0,12,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a41524e622394834518828c2),(1,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step10102 : Forces 15 137 12 [1,3,0,6,0,11,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step19288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19289⟩, True.intro⟩, step19290⟩, True.intro⟩, step19291⟩, True.intro⟩, True.intro⟩, step19292⟩, step19293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10103 : Forces 15 137 12 [1,3,0,6,0,0,11,10,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(667,p 0x75d314914a40a51c9a239482c518828c2),(666,p 0x3ab94a48a52089a314824418820c2),(667,p 0x294a1a294a)] ?_
  decide +kernel

theorem step19294 : Forces 15 137 13 [1,3,0,6,0,0,0,10,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step19295 : Forces 15 137 13 [1,3,12,6,0,0,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19296 : Forces 15 137 13 [1,3,0,6,12,0,0,10,9,11,0,8,5,2] [] Required := by
  refine priced 9999 [(690,p 0x3a72d4316916b4154c8314398834518828c2),(344,p 0x1d316a16b49344731431882c518828c2),(1035,p 0x1e318c)] ?_
  decide +kernel

theorem step35917 : Forces 15 137 15 [1,3,0,6,0,12,0,10,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35918 : Forces 15 137 15 [1,3,14,6,0,12,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step35919 : Forces 15 137 15 [1,3,0,6,14,12,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step35920 : Forces 15 137 15 [1,3,0,6,0,12,14,10,9,11,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a1a314824418820c2),(3333,p 0x294a)] ?_
  decide +kernel

theorem step35921 : Forces 15 137 15 [1,3,0,6,0,12,0,10,9,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step29742 : Forces 15 137 14 [1,3,0,6,0,12,0,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step35917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35918⟩, True.intro⟩, step35919⟩, True.intro⟩, step35920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19297 : Forces 15 137 13 [1,3,0,6,0,12,0,10,9,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step29742
  decide +kernel

theorem step19298 : Forces 15 137 13 [1,3,0,6,0,0,12,10,9,11,0,8,5,2] [] Required := by
  refine priced 10001 [(167,p 0x1d396a1cb48b5a09a239482c518828c2),(500,p 0xe9cb50b5a499e39482c518828c2),(666,p 0x74b5a889a314824418820c2),(1167,p 0x1a294a)] ?_
  decide +kernel

theorem step19299 : Forces 15 137 13 [1,3,0,6,0,0,0,10,9,11,12,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step10104 : Forces 15 137 12 [1,3,0,6,0,0,0,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step19294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19295⟩, True.intro⟩, step19296⟩, step19297⟩, step19298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10105 : Forces 15 137 12 [1,3,0,6,0,0,0,10,9,0,11,8,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step4591 : Forces 15 137 11 [1,3,0,6,0,0,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step10099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10100⟩, True.intro⟩, step10101⟩, step10102⟩, step10103⟩, True.intro⟩, True.intro⟩, step10104⟩, step10105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10106 : Forces 15 137 12 [1,3,0,6,0,0,0,0,9,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4baa9a2394834518828c2),(2,p 0xe96b50b5a4aa689e314824418820c2),(2,p 0x2d6b2689e314a1c318818c2)] ?_
  decide +kernel

theorem step10107 : Forces 15 137 12 [1,3,11,6,0,0,0,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step10108 : Forces 15 137 12 [1,3,0,6,11,0,0,0,9,10,0,8,5,2] [] Required := by
  refine priced 10003 [(167,p 0x74e5a872d25d5549314418834618830c2),(500,p 0x74e5a862d25d54c8314398834518828c2),(333,p 0x74c5a85ad255544731439882c518828c2),(167,p 0x89e318c)] ?_
  decide +kernel

theorem step19300 : Forces 15 137 13 [1,3,0,6,0,11,0,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step19301 : Forces 15 137 13 [1,3,12,6,0,11,0,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19302 : Forces 15 137 13 [1,3,0,6,12,11,0,0,9,10,0,8,5,2] [] Required := by
  refine priced 102 [(7,p 0x3a72d439692ea94730939441c834618830c2),(1,p 0x3a72d431692aa92730739439c834618830c2),(1,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step19303 : Forces 15 137 13 [1,3,0,6,0,11,12,0,9,10,0,8,5,2] [] Required := by
  refine priced 33 [(3,p 0x3a72d431692a520e25061e39482c518828c2),(1,p 0xc96b51321071a294824418820c2),(3,p 0x8420294a),(3,p 0x4210)] ?_
  decide +kernel

theorem step35922 : Forces 15 137 15 [1,3,0,6,0,11,0,12,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35923 : Forces 15 137 15 [1,3,14,6,0,11,0,12,9,10,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step35924 : Forces 15 137 15 [1,3,0,6,14,11,0,12,9,10,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step40594 : Forces 15 137 17 [1,3,0,6,0,11,14,12,9,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40595 : Forces 15 137 17 [1,3,16,6,0,11,14,12,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step42126 : Forces 15 137 18 [1,3,0,6,16,11,14,12,9,10,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42127 : Forces 15 137 18 [1,3,17,6,16,11,14,12,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step42128 : Forces 15 137 18 [1,3,0,6,16,11,14,12,9,10,17,8,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step40596 : Forces 15 137 17 [1,3,0,6,16,11,14,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40597 : Forces 15 137 17 [1,3,0,6,0,11,14,12,9,10,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step38759 : Forces 15 137 16 [1,3,0,6,0,11,14,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step40594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40595⟩, True.intro⟩, step40596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35925 : Forces 15 137 15 [1,3,0,6,0,11,14,12,9,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step38759
  decide +kernel

theorem step35926 : Forces 15 137 15 [1,3,0,6,0,11,0,12,9,10,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step29743 : Forces 15 137 14 [1,3,0,6,0,11,0,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step35922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35923⟩, True.intro⟩, step35924⟩, True.intro⟩, step35925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19304 : Forces 15 137 13 [1,3,0,6,0,11,0,12,9,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step29743
  decide +kernel

theorem step19305 : Forces 15 137 13 [1,3,0,6,0,11,0,0,9,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step10109 : Forces 15 137 12 [1,3,0,6,0,11,0,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step19300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19301⟩, True.intro⟩, step19302⟩, True.intro⟩, step19303⟩, step19304⟩, True.intro⟩, True.intro⟩, step19305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10110 : Forces 15 137 12 [1,3,0,6,0,0,11,0,9,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a85ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step19306 : Forces 15 137 13 [1,3,0,6,0,0,0,11,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step19307 : Forces 15 137 13 [1,3,12,6,0,0,0,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19308 : Forces 15 137 13 [1,3,0,6,12,0,0,11,9,10,0,8,5,2] [] Required := by
  refine priced 9999 [(690,p 0x3a72d4316916b4154c8314398834518828c2),(344,p 0x1d316a16b49344731431882c518828c2),(1035,p 0x1e318c)] ?_
  decide +kernel

theorem step35927 : Forces 15 137 15 [1,3,0,6,0,12,0,11,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35928 : Forces 15 137 15 [1,3,14,6,0,12,0,11,9,10,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step35929 : Forces 15 137 15 [1,3,0,6,14,12,0,11,9,10,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step40598 : Forces 15 137 17 [1,3,0,6,0,12,14,11,9,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40599 : Forces 15 137 17 [1,3,16,6,0,12,14,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40600 : Forces 15 137 17 [1,3,0,6,16,12,14,11,9,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 34 ?_
  decide +kernel

theorem step40601 : Forces 15 137 17 [1,3,0,6,0,12,14,11,9,10,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 34 ?_
  decide +kernel

theorem step38760 : Forces 15 137 16 [1,3,0,6,0,12,14,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step40598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40599⟩, True.intro⟩, step40600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35930 : Forces 15 137 15 [1,3,0,6,0,12,14,11,9,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step38760
  decide +kernel

theorem step35931 : Forces 15 137 15 [1,3,0,6,0,12,0,11,9,10,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step29744 : Forces 15 137 14 [1,3,0,6,0,12,0,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step35927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35928⟩, True.intro⟩, step35929⟩, True.intro⟩, step35930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19309 : Forces 15 137 13 [1,3,0,6,0,12,0,11,9,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step29744
  decide +kernel

theorem step19310 : Forces 15 137 13 [1,3,0,6,0,0,12,11,9,10,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cb50c5a499e39482c518828c2),(417,p 0x6cb5a879a294824418820c2),(1250,p 0x1a294a),(833,p 0x318c)] ?_
  decide +kernel

theorem step19311 : Forces 15 137 13 [1,3,0,6,0,0,0,11,9,10,12,8,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step10111 : Forces 15 137 12 [1,3,0,6,0,0,0,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step19306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19307⟩, True.intro⟩, step19308⟩, step19309⟩, step19310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10112 : Forces 15 137 12 [1,3,0,6,0,0,0,0,9,10,11,8,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step4592 : Forces 15 137 11 [1,3,0,6,0,0,0,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step10106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10107⟩, True.intro⟩, step10108⟩, step10109⟩, step10110⟩, step10111⟩, True.intro⟩, True.intro⟩, step10112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4593 : Forces 15 137 11 [1,3,0,6,0,0,0,0,9,0,10,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x74c524baa9a2394834518828c2),(1,p 0x5cb524aa689e314824418820c2)] ?_
  decide +kernel

theorem step2235 : Forces 15 137 10 [1,3,0,6,0,0,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step4586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4587⟩, True.intro⟩, step4588⟩, step4589⟩, step4590⟩, step4591⟩, True.intro⟩, step4592⟩, step4593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
