import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5850 : Forces 15 137 11 [1,3,0,9,0,8,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d524e622394834518828c2),(2,p 0x3aeae5a9255320e61e314824418820c2),(2,p 0xeaea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step5851 : Forces 15 137 11 [1,3,10,9,0,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3aeae5a9255320e61e3148),(1667,p 0x3abae52924cf1ce61a2948),(833,p 0xb94a5113c7398294a)] ?_
  decide +kernel

theorem step5852 : Forces 15 137 11 [1,3,0,9,10,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1d75d39492ea92730939441c834618830c2),(277,p 0x1d75d31492aa92730939441c834618830c2)] ?_
  decide +kernel

theorem step13438 : Forces 15 137 12 [1,3,0,9,0,8,10,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step13439 : Forces 15 137 12 [1,3,11,9,0,8,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeaeb94a49321071a2948)] ?_
  decide +kernel

theorem step13440 : Forces 15 137 12 [1,3,0,9,11,8,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 87 [(3,p 0xebae9ca4992d0714830a4144a083c718838c2),(2,p 0xebae9ca495290714830941442083c718838c2),(2,p 0x3aeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step13441 : Forces 15 137 12 [1,3,0,9,0,8,10,11,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step24122 : Forces 15 137 13 [1,3,0,9,0,8,10,0,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24123 : Forces 15 137 13 [1,3,12,9,0,8,10,0,6,11,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b51321071a2948)] ?_
  decide +kernel

theorem step24124 : Forces 15 137 13 [1,3,0,9,12,8,10,0,6,11,0,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0x75d396a1cb497290714830941442083c718838c2),(571,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24125 : Forces 15 137 13 [1,3,0,9,0,8,10,12,6,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24126 : Forces 15 137 13 [1,3,0,9,0,8,10,0,6,11,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24127 : Forces 15 137 13 [1,3,0,9,0,8,10,0,6,11,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step13442 : Forces 15 137 12 [1,3,0,9,0,8,10,0,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step24122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24123⟩, True.intro⟩, step24124⟩, True.intro⟩, True.intro⟩, step24125⟩, True.intro⟩, True.intro⟩, step24126⟩, step24127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13443 : Forces 15 137 12 [1,3,0,9,0,8,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39492e5a0e290626414834618830c2),(209,p 0xe9cc59d39492e520e250622394834618830c2),(833,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13444 : Forces 15 137 12 [1,3,0,9,0,8,10,0,6,0,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step5853 : Forces 15 137 11 [1,3,0,9,0,8,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13439⟩, True.intro⟩, step13440⟩, True.intro⟩, True.intro⟩, step13441⟩, True.intro⟩, step13442⟩, step13443⟩, step13444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13445 : Forces 15 137 12 [1,3,0,9,0,8,0,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step13446 : Forces 15 137 12 [1,3,11,9,0,8,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(435,p 0xebab96a48a520990730f18a40a51852882942),(435,p 0x1d7572d4914a41320e61e3148),(434,p 0x1d6d72d4914a41320e61a3148),(870,p 0x1d5d7294914a4111ce61a2948)] ?_
  decide +kernel

theorem step13447 : Forces 15 137 12 [1,3,0,9,11,8,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13448 : Forces 15 137 12 [1,3,0,9,0,8,11,10,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step13449 : Forces 15 137 12 [1,3,0,9,0,8,0,10,6,11,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xeba72d4396918b41728e626414834618830c2),(1,p 0xeba72d4396918b41528e626414834618830c2),(2,p 0x75b2d6a16b49320e61a314824418820c2),(1,p 0x3ac96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step13450 : Forces 15 137 12 [1,3,0,9,0,8,0,10,6,0,11,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step13451 : Forces 15 137 12 [1,3,0,9,0,8,0,10,6,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5854 : Forces 15 137 11 [1,3,0,9,0,8,0,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13446⟩, True.intro⟩, step13447⟩, True.intro⟩, step13448⟩, True.intro⟩, True.intro⟩, step13449⟩, step13450⟩, step13451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13452 : Forces 15 137 12 [1,3,0,9,0,8,0,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step13453 : Forces 15 137 12 [1,3,11,9,0,8,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0xeba72d435692ea94730f1ca40c51862883142),(92,p 0x1d74b5a85ad25511ce61a2948),(833,p 0x1d5cb5a85ad25511ce61a2948),(186,p 0xe96b593447398314a),(92,p 0xe96b5933c7398314a)] ?_
  decide +kernel

theorem step13454 : Forces 15 137 12 [1,3,0,9,11,8,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0xeba72d439692ea94730939441c834618830c2),(1,p 0xeba62d42d692a990730739439c834618830c2),(1,p 0x1d2d6b2639ce1c318818c2)] ?_
  decide +kernel

theorem step24128 : Forces 15 137 13 [1,3,0,9,0,8,11,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24129 : Forces 15 137 13 [1,3,12,9,0,8,11,0,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step24130 : Forces 15 137 13 [1,3,0,9,12,8,11,0,6,10,0,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0x75d396a1cb497290714830941442083c718838c2),(571,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24131 : Forces 15 137 13 [1,3,0,9,0,8,11,12,6,10,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(625,p 0xeba5ad42d691e314824418820c2),(208,p 0x7572d6a1a294824418820c2)] ?_
  decide +kernel

theorem step24132 : Forces 15 137 13 [1,3,0,9,0,8,11,0,6,10,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24133 : Forces 15 137 13 [1,3,0,9,0,8,11,0,6,10,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13455 : Forces 15 137 12 [1,3,0,9,0,8,11,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step24128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24129⟩, True.intro⟩, step24130⟩, True.intro⟩, True.intro⟩, step24131⟩, True.intro⟩, True.intro⟩, step24132⟩, step24133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24134 : Forces 15 137 13 [1,3,0,9,0,8,0,11,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step24135 : Forces 15 137 13 [1,3,12,9,0,8,0,11,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step24136 : Forces 15 137 13 [1,3,0,9,12,8,0,11,6,10,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb48c5a0a94730939441c834618830c2),(222,p 0x7572d6a2239cc24418820c2),(222,p 0x1d2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step24137 : Forces 15 137 13 [1,3,0,9,0,8,12,11,6,10,0,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(625,p 0xeba5ad42d691e314824418820c2),(208,p 0x7572d6a1a294824418820c2)] ?_
  decide +kernel

theorem step24138 : Forces 15 137 13 [1,3,0,9,0,8,0,11,6,10,12,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x74e62c731439891cc4172ce626414834618830c2),(416,p 0x1d398b1cc51524e622314834518828c2),(417,p 0xe9ac59320e61a314824418820c2)] ?_
  decide +kernel

theorem step24139 : Forces 15 137 13 [1,3,0,9,0,8,0,11,6,10,0,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step13456 : Forces 15 137 12 [1,3,0,9,0,8,0,11,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step24134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24135⟩, True.intro⟩, step24136⟩, True.intro⟩, step24137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24138⟩, step24139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13457 : Forces 15 137 12 [1,3,0,9,0,8,0,0,6,10,11,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc58e62873125d728e622394834618830c2),(333,p 0x3a731655320e61a314824418820c2)] ?_
  decide +kernel

theorem step13458 : Forces 15 137 12 [1,3,0,9,0,8,0,0,6,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step5855 : Forces 15 137 11 [1,3,0,9,0,8,0,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step13452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13453⟩, True.intro⟩, step13454⟩, True.intro⟩, step13455⟩, step13456⟩, True.intro⟩, True.intro⟩, step13457⟩, step13458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5856 : Forces 15 137 11 [1,3,0,9,0,8,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 10001 [(68,p 0x1d398b3a72926572ce62641483c618830c2),(69,p 0x1d398b3a729265528e62641483c618830c2),(68,p 0x1d398b3a72925d528e626414834618830c2),(69,p 0x1d398b3a72925d528e622394834618830c2),(137,p 0x1d398b3a72925d524e622394834618830c2),(822,p 0x1d398b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step13459 : Forces 15 137 12 [1,3,0,9,0,8,0,0,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step13460 : Forces 15 137 12 [1,3,11,9,0,8,0,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step13461 : Forces 15 137 12 [1,3,0,9,11,8,0,0,6,0,0,10,5,2] [] Required := by
  refine priced 10003 [(217,p 0x75d39492ea94730939441c83c618830c2),(435,p 0x75d39492ea92730939441c834618830c2),(218,p 0x7592d492a992730739439c82c518828c2)] ?_
  decide +kernel

theorem step24140 : Forces 15 137 13 [1,3,0,9,0,8,11,0,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24141 : Forces 15 137 13 [1,3,12,9,0,8,11,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step24142 : Forces 15 137 13 [1,3,0,9,12,8,11,0,6,0,0,10,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9ca4972907128309414420834618830c2),(1,p 0x1d64b524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step24143 : Forces 15 137 13 [1,3,0,9,0,8,11,12,6,0,0,10,5,2] [] Required := by
  refine priced 9996 [(333,p 0x3ae9aa48b520528e294626414834618830c2),(1000,p 0xeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step32382 : Forces 15 137 14 [1,3,0,9,0,8,11,0,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32383 : Forces 15 137 14 [1,3,13,9,0,8,11,0,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32384 : Forces 15 137 14 [1,3,0,9,13,8,11,0,6,12,0,10,5,2] [] Required := by
  refine priced 5001 [(345,p 0x1d396a1cb4972907148309414420834618830c2),(43,p 0x74e5a862d254a41c4a0c34618830c2),(86,p 0xb5ac4a1024318818c2)] ?_
  decide +kernel

theorem step32385 : Forces 15 137 14 [1,3,0,9,0,8,11,13,6,12,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32386 : Forces 15 137 14 [1,3,0,9,0,8,11,0,6,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24144 : Forces 15 137 13 [1,3,0,9,0,8,11,0,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step32382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32383⟩, True.intro⟩, step32384⟩, True.intro⟩, True.intro⟩, step32385⟩, True.intro⟩, True.intro⟩, step32386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24145 : Forces 15 137 13 [1,3,0,9,0,8,11,0,6,0,12,10,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13462 : Forces 15 137 12 [1,3,0,9,0,8,11,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step24140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24141⟩, True.intro⟩, step24142⟩, True.intro⟩, True.intro⟩, step24143⟩, True.intro⟩, step24144⟩, step24145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13463 : Forces 15 137 12 [1,3,0,9,0,8,0,11,6,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step13464 : Forces 15 137 12 [1,3,0,9,0,8,0,0,6,11,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step13465 : Forces 15 137 12 [1,3,0,9,0,8,0,0,6,0,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x325a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step5857 : Forces 15 137 11 [1,3,0,9,0,8,0,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step13459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13460⟩, True.intro⟩, step13461⟩, True.intro⟩, step13462⟩, step13463⟩, True.intro⟩, step13464⟩, step13465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2519 : Forces 15 137 10 [1,3,0,9,0,8,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5851⟩, True.intro⟩, step5852⟩, True.intro⟩, step5853⟩, step5854⟩, True.intro⟩, step5855⟩, step5856⟩, step5857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5858 : Forces 15 137 11 [1,3,0,0,9,8,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d524e610728f34518828c2),(2,p 0x3aeae5a9255320e60e728d24418820c2),(2,p 0x1d5d529492688e73091c318818c2)] ?_
  decide +kernel

theorem step5859 : Forces 15 137 11 [1,3,10,0,9,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(290,p 0x1d75d39492ea92730939478c41862083102),(435,p 0x1d75d35492ea92730939478c41862083102),(434,p 0xeaea94a4934473982108),(145,p 0x3ab94a5133c73982108),(435,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step5860 : Forces 15 137 11 [1,3,0,10,9,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1d75d39492ea92730939441c834618830c2),(277,p 0x1d75d31492aa92730939441c834618830c2)] ?_
  decide +kernel

theorem step13466 : Forces 15 137 12 [1,3,0,0,9,8,10,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250610828f34518828c2),(2,p 0xebab96a495250710830d24418820c2),(2,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step13467 : Forces 15 137 12 [1,3,11,0,9,8,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(405,p 0xebae9ca497290714830941478e41862083102),(271,p 0xebae98a497290712830941478c41862083102),(540,p 0x3abaa52924c841c2108),(270,p 0x3ab94a5094202108)] ?_
  decide +kernel

theorem step13468 : Forces 15 137 12 [1,3,0,11,9,8,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 87 [(3,p 0xebae9ca4992d0714830a4144a083c718838c2),(2,p 0xebae9ca495290714830941442083c718838c2),(2,p 0x3aeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step13469 : Forces 15 137 12 [1,3,0,0,9,8,10,11,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step13470 : Forces 15 137 12 [1,3,0,0,9,8,10,0,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step24146 : Forces 15 137 13 [1,3,0,0,9,8,10,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32387 : Forces 15 137 14 [1,3,12,0,9,8,10,0,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32388 : Forces 15 137 14 [1,3,12,13,9,8,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step32389 : Forces 15 137 14 [1,3,12,0,9,8,10,13,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1d398b3a6a922d4816a38a51878c41862083102),(967,p 0x74e62cb96a48a52068841842082102),(645,p 0xc6305294)] ?_
  decide +kernel

theorem step32390 : Forces 15 137 14 [1,3,12,0,9,8,10,0,6,13,11,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step32391 : Forces 15 137 14 [1,3,12,0,9,8,10,0,6,0,11,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step24147 : Forces 15 137 13 [1,3,12,0,9,8,10,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step32387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32389⟩, True.intro⟩, step32390⟩, True.intro⟩, step32391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24148 : Forces 15 137 13 [1,3,0,12,9,8,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x74e62ce9ca4992d071483094144a083c718838c2),(2,p 0x74e62ce9ca497290714830941442083c618830c2),(1,p 0x3a731664b524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step24149 : Forces 15 137 13 [1,3,0,0,9,8,10,12,6,0,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24150 : Forces 15 137 13 [1,3,0,0,9,8,10,0,6,12,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step24151 : Forces 15 137 13 [1,3,0,0,9,8,10,0,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step13471 : Forces 15 137 12 [1,3,0,0,9,8,10,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24147⟩, step24148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24149⟩, True.intro⟩, step24150⟩, True.intro⟩, step24151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13472 : Forces 15 137 12 [1,3,0,0,9,8,10,0,6,0,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step5861 : Forces 15 137 11 [1,3,0,0,9,8,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13467⟩, step13468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13469⟩, True.intro⟩, step13470⟩, step13471⟩, step13472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13473 : Forces 15 137 12 [1,3,0,0,9,8,0,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step13474 : Forces 15 137 12 [1,3,11,0,9,8,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(167,p 0xebae98a48b520a94730939478c41862083102),(500,p 0xebae98a48b520a92730939468c41862083102),(166,p 0xebab96a48a520992730839468a41852082902),(334,p 0x3ab94a50739c2108),(1333,p 0x195ca52839ce)] ?_
  decide +kernel

theorem step13475 : Forces 15 137 12 [1,3,0,11,9,8,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13476 : Forces 15 137 12 [1,3,0,0,9,8,11,10,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step13477 : Forces 15 137 12 [1,3,0,0,9,8,0,10,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step24152 : Forces 15 137 13 [1,3,0,0,9,8,0,10,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step24153 : Forces 15 137 13 [1,3,12,0,9,8,0,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step24154 : Forces 15 137 13 [1,3,0,12,9,8,0,10,6,0,11,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24155 : Forces 15 137 13 [1,3,0,0,9,8,12,10,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0x3a731674e52462902d4714a30f34618830c2),(139,p 0x1d398b325a922d4814a38d2c518828c2),(833,p 0xe9cc5972d4914a40d24418820c2),(139,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step24156 : Forces 15 137 13 [1,3,0,0,9,8,0,10,6,12,11,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step24157 : Forces 15 137 13 [1,3,0,0,9,8,0,10,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step13478 : Forces 15 137 12 [1,3,0,0,9,8,0,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24153⟩, step24154⟩, True.intro⟩, True.intro⟩, step24155⟩, True.intro⟩, True.intro⟩, step24156⟩, True.intro⟩, step24157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13479 : Forces 15 137 12 [1,3,0,0,9,8,0,10,6,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5862 : Forces 15 137 11 [1,3,0,0,9,8,0,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13474⟩, step13475⟩, True.intro⟩, True.intro⟩, step13476⟩, True.intro⟩, True.intro⟩, step13477⟩, step13478⟩, step13479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5863 : Forces 15 137 11 [1,3,0,0,9,8,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 9998 [(89,p 0x1d74e5a872d26572ce61472933c618830c2),(90,p 0x1d74e5a872d25d528e614728f34618830c2),(535,p 0x1d74e5a872d25d524e612728f34618830c2),(447,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step13480 : Forces 15 137 12 [1,3,0,0,9,8,0,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step24158 : Forces 15 137 13 [1,3,11,0,9,8,0,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step24159 : Forces 15 137 13 [1,3,11,12,9,8,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step32392 : Forces 15 137 14 [1,3,11,0,9,8,12,0,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32393 : Forces 15 137 14 [1,3,11,13,9,8,12,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41369 : Forces 15 137 17 [1,3,11,0,9,8,12,13,6,0,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41370 : Forces 15 137 17 [1,3,11,16,9,8,12,13,6,0,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step41371 : Forces 15 137 17 [1,3,11,0,9,8,12,13,6,16,10,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0x1d398b1cc50e62478c41862083102),(323,p 0xe9cc58c62858841842082102)] ?_
  decide +kernel

theorem step41372 : Forces 15 137 17 [1,3,11,0,9,8,12,13,6,0,10,16,5,2] [] Required := by
  refine collision 5 8 10 14 33 ?_
  decide +kernel

theorem step39684 : Forces 15 137 16 [1,3,11,0,9,8,12,13,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step41369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41371⟩, True.intro⟩, step41372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37142 : Forces 15 137 15 [1,3,11,0,9,8,12,13,6,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39684
  decide +kernel

theorem step32394 : Forces 15 137 14 [1,3,11,0,9,8,12,13,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37142
  decide +kernel

theorem step32395 : Forces 15 137 14 [1,3,11,0,9,8,12,0,6,13,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step32396 : Forces 15 137 14 [1,3,11,0,9,8,12,0,6,0,10,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step24160 : Forces 15 137 13 [1,3,11,0,9,8,12,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32394⟩, True.intro⟩, step32395⟩, True.intro⟩, step32396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32397 : Forces 15 137 14 [1,3,11,0,9,8,0,12,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32398 : Forces 15 137 14 [1,3,11,13,9,8,0,12,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41373 : Forces 15 137 17 [1,3,11,0,9,8,13,12,6,0,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41374 : Forces 15 137 17 [1,3,11,16,9,8,13,12,6,0,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step41375 : Forces 15 137 17 [1,3,11,0,9,8,13,12,6,16,10,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0x1d398b1cc50e62478c41862083102),(323,p 0xe9cc58c62858841842082102)] ?_
  decide +kernel

theorem step41376 : Forces 15 137 17 [1,3,11,0,9,8,13,12,6,0,10,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step39685 : Forces 15 137 16 [1,3,11,0,9,8,13,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step41373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41375⟩, True.intro⟩, step41376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37143 : Forces 15 137 15 [1,3,11,0,9,8,13,12,6,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39685
  decide +kernel

theorem step32399 : Forces 15 137 14 [1,3,11,0,9,8,13,12,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37143
  decide +kernel

theorem step32400 : Forces 15 137 14 [1,3,11,0,9,8,0,12,6,13,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step32401 : Forces 15 137 14 [1,3,11,0,9,8,0,12,6,0,10,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step24161 : Forces 15 137 13 [1,3,11,0,9,8,0,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32398⟩, True.intro⟩, True.intro⟩, step32399⟩, True.intro⟩, True.intro⟩, step32400⟩, True.intro⟩, step32401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24162 : Forces 15 137 13 [1,3,11,0,9,8,0,0,6,12,10,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e62c731439892ea92730939478c41862083102),(370,p 0x1cc6134473982108)] ?_
  decide +kernel

theorem step24163 : Forces 15 137 13 [1,3,11,0,9,8,0,0,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step13481 : Forces 15 137 12 [1,3,11,0,9,8,0,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step24158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24159⟩, True.intro⟩, True.intro⟩, step24160⟩, step24161⟩, True.intro⟩, step24162⟩, True.intro⟩, step24163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13482 : Forces 15 137 12 [1,3,0,11,9,8,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc59d39492ea92730939441c834618830c2),(222,p 0xe9cc5992d492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step24164 : Forces 15 137 13 [1,3,0,0,9,8,11,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32402 : Forces 15 137 14 [1,3,12,0,9,8,11,0,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32403 : Forces 15 137 14 [1,3,12,13,9,8,11,0,6,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step32404 : Forces 15 137 14 [1,3,12,0,9,8,11,13,6,0,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32405 : Forces 15 137 14 [1,3,12,0,9,8,11,0,6,13,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step32406 : Forces 15 137 14 [1,3,12,0,9,8,11,0,6,0,10,13,5,2] [] Required := by
  refine collision 4 7 10 13 28 ?_
  decide +kernel

theorem step24165 : Forces 15 137 13 [1,3,12,0,9,8,11,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32404⟩, True.intro⟩, step32405⟩, True.intro⟩, step32406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24166 : Forces 15 137 13 [1,3,0,12,9,8,11,0,6,0,10,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x74e62ce9ca4992d071483094144a083c718838c2),(2,p 0x74e62ce9ca497290714830941442083c618830c2),(1,p 0x3a731664b524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step24167 : Forces 15 137 13 [1,3,0,0,9,8,11,12,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(351,p 0x3a731674e5245a902d4714a30f34618830c2),(877,p 0xe9cc5972d4914a40d24418820c2),(176,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step24168 : Forces 15 137 13 [1,3,0,0,9,8,11,0,6,12,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step24169 : Forces 15 137 13 [1,3,0,0,9,8,11,0,6,0,10,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13483 : Forces 15 137 12 [1,3,0,0,9,8,11,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step24164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24165⟩, step24166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24167⟩, True.intro⟩, step24168⟩, True.intro⟩, step24169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13484 : Forces 15 137 12 [1,3,0,0,9,8,0,11,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step13485 : Forces 15 137 12 [1,3,0,0,9,8,0,0,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step13486 : Forces 15 137 12 [1,3,0,0,9,8,0,0,6,0,10,11,5,2] [] Required := by
  refine priced 9999 [(526,p 0x3a72925d524e612728f34618830c2),(351,p 0x2e5a9255320e60e728d24418820c2),(351,p 0x2e52924d31ce60e728b1c318818c2),(176,p 0x1529492678e730b1c318818c2)] ?_
  decide +kernel

theorem step5864 : Forces 15 137 11 [1,3,0,0,9,8,0,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step13480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13481⟩, step13482⟩, True.intro⟩, True.intro⟩, step13483⟩, step13484⟩, True.intro⟩, step13485⟩, True.intro⟩, step13486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5865 : Forces 15 137 11 [1,3,0,0,9,8,0,0,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step2520 : Forces 15 137 10 [1,3,0,0,9,8,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5859⟩, step5860⟩, True.intro⟩, True.intro⟩, step5861⟩, step5862⟩, True.intro⟩, step5863⟩, step5864⟩, step5865⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
