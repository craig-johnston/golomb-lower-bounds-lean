import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5746 : Forces 15 137 11 [1,3,0,8,0,0,9,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a2394834518828c2),(2,p 0x3aeae5a9254941c89e314824418820c2),(2,p 0xeaea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step5747 : Forces 15 137 11 [1,3,10,8,0,0,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3abae52924c841c79a2948)] ?_
  decide +kernel

theorem step5748 : Forces 15 137 11 [1,3,0,8,10,0,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x1d75d31492a520e4c831439882c518828c2),(370,p 0x1d7592d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13186 : Forces 15 137 12 [1,3,0,8,0,10,9,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step13187 : Forces 15 137 12 [1,3,11,8,0,10,9,0,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step13188 : Forces 15 137 12 [1,3,0,8,11,10,9,0,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step13189 : Forces 15 137 12 [1,3,0,8,0,10,9,11,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step23748 : Forces 15 137 13 [1,3,0,8,0,10,9,0,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23749 : Forces 15 137 13 [1,3,12,8,0,10,9,0,6,11,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b51321071a2948)] ?_
  decide +kernel

theorem step23750 : Forces 15 137 13 [1,3,0,8,12,10,9,0,6,11,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step23751 : Forces 15 137 13 [1,3,0,8,0,10,9,12,6,11,0,0,5,2] [] Required := by
  refine priced 9996 [(222,p 0x3ae9cb50e5a462d02d672a49483c718838c2),(1111,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step23752 : Forces 15 137 13 [1,3,0,8,0,10,9,0,6,11,12,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x74e62c731439892e5a0e290622394834618830c2),(333,p 0x74e62c731431892e520e25061e39482c518828c2),(167,p 0x1d318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step23753 : Forces 15 137 13 [1,3,0,8,0,10,9,0,6,11,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13190 : Forces 15 137 12 [1,3,0,8,0,10,9,0,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step23748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23749⟩, True.intro⟩, step23750⟩, True.intro⟩, True.intro⟩, step23751⟩, True.intro⟩, True.intro⟩, step23752⟩, step23753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13191 : Forces 15 137 12 [1,3,0,8,0,10,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39492e5a0e290626414834618830c2),(209,p 0xe9cc59d39492e520e250622394834618830c2),(833,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step23754 : Forces 15 137 13 [1,3,0,8,0,10,9,0,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23755 : Forces 15 137 13 [1,3,12,8,0,10,9,0,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step23756 : Forces 15 137 13 [1,3,0,8,12,10,9,0,6,0,0,11,5,2] [] Required := by
  refine priced 10004 [(185,p 0x3ae9ca4992d071483094144a083c718838c2),(185,p 0x3ae9ca497290714830941442083c718838c2),(186,p 0x3ae9ca4972907148309414420834618830c2),(370,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step23757 : Forces 15 137 13 [1,3,0,8,0,10,9,12,6,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step23758 : Forces 15 137 13 [1,3,0,8,0,10,9,0,6,12,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step23759 : Forces 15 137 13 [1,3,0,8,0,10,9,0,6,0,12,11,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13192 : Forces 15 137 12 [1,3,0,8,0,10,9,0,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step23754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23755⟩, True.intro⟩, step23756⟩, True.intro⟩, True.intro⟩, step23757⟩, True.intro⟩, step23758⟩, step23759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5749 : Forces 15 137 11 [1,3,0,8,0,10,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13187⟩, True.intro⟩, step13188⟩, True.intro⟩, True.intro⟩, step13189⟩, True.intro⟩, step13190⟩, step13191⟩, step13192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13193 : Forces 15 137 12 [1,3,0,8,0,0,9,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c9a2394834518828c2),(2,p 0xebab96a48a52089e314824418820c2),(2,p 0x1d5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step13194 : Forces 15 137 12 [1,3,11,8,0,0,9,10,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step13195 : Forces 15 137 12 [1,3,0,8,11,0,9,10,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step13196 : Forces 15 137 12 [1,3,0,8,0,11,9,10,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step13197 : Forces 15 137 12 [1,3,0,8,0,0,9,10,6,11,0,0,5,2] [] Required := by
  refine priced 10000 [(756,p 0x75d396a18b48b5a0aa239482c518828c2),(84,p 0x3ae98b50b5a499e39482c518828c2),(84,p 0x3ae96b50b5a499e31482c418820c2),(84,p 0x1d64b5a879a294824418820c2),(253,p 0x74b5ac79a294824318818c2),(84,p 0x74b5ac796294824318818c2)] ?_
  decide +kernel

theorem step13198 : Forces 15 137 12 [1,3,0,8,0,0,9,10,6,0,11,0,5,2] [] Required := by
  refine priced 10005 [(17,p 0xe9cc59d394918a40b51c9a639482c518828c2),(445,p 0xe9cc59d314916a40a51c9a639482c518828c2),(17,p 0xe9cc59d314916a40a51c99e31482c518828c2),(16,p 0xe9cc5992d4916a40a51c99e31482c518828c2),(165,p 0xe9cc5972d4916a40a51c99e31482c518828c2),(660,p 0x74e62cb96a48a52089e314824418820c2),(17,p 0x74e62cb96a48a520796294824418820c2)] ?_
  decide +kernel

theorem step13199 : Forces 15 137 12 [1,3,0,8,0,0,9,10,6,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5750 : Forces 15 137 11 [1,3,0,8,0,0,9,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13194⟩, True.intro⟩, step13195⟩, step13196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13197⟩, step13198⟩, step13199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13200 : Forces 15 137 12 [1,3,0,8,0,0,9,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13201 : Forces 15 137 12 [1,3,11,8,0,0,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x1d64b5a85ad254941c79a2948),(384,p 0x1d64b5a85ad24c841c79a2948),(385,p 0x1d5cb5a85ad24c841c79a2948),(769,p 0xeae5ad44c841c79a2948),(1154,p 0xeae5ad44c841c7962948),(1923,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step13202 : Forces 15 137 12 [1,3,0,8,11,0,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 9997 [(109,p 0xeba72d43969325a0e54a31449883c718838c2),(328,p 0xeba72d431692e520e4c831439882c518828c2),(55,p 0xeba6ad42d692a520e4c831439882c518828c2),(492,p 0xeba6ad42d692a520e4c731439882c518828c2),(54,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step23760 : Forces 15 137 13 [1,3,0,8,0,11,9,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23761 : Forces 15 137 13 [1,3,12,8,0,11,9,0,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step23762 : Forces 15 137 13 [1,3,0,8,12,11,9,0,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step23763 : Forces 15 137 13 [1,3,0,8,0,11,9,12,6,10,0,0,5,2] [] Required := by
  refine priced 9996 [(222,p 0x3ae9cb50e5a462d02d672a49483c718838c2),(1111,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step23764 : Forces 15 137 13 [1,3,0,8,0,11,9,0,6,10,12,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x74e62c731439892e5a0e290622394834618830c2),(333,p 0x74e62c731431892e520e25061e39482c518828c2),(167,p 0x1d318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step32023 : Forces 15 137 14 [1,3,0,8,0,11,9,0,6,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32024 : Forces 15 137 14 [1,3,13,8,0,11,9,0,6,10,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32025 : Forces 15 137 14 [1,3,0,8,13,11,9,0,6,10,0,12,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step32026 : Forces 15 137 14 [1,3,0,8,0,11,9,13,6,10,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step32027 : Forces 15 137 14 [1,3,0,8,0,11,9,0,6,10,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23765 : Forces 15 137 13 [1,3,0,8,0,11,9,0,6,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step32023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32024⟩, True.intro⟩, step32025⟩, True.intro⟩, True.intro⟩, step32026⟩, True.intro⟩, True.intro⟩, step32027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13203 : Forces 15 137 12 [1,3,0,8,0,11,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step23760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23761⟩, True.intro⟩, step23762⟩, True.intro⟩, True.intro⟩, step23763⟩, True.intro⟩, True.intro⟩, step23764⟩, step23765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13204 : Forces 15 137 12 [1,3,0,8,0,0,9,11,6,10,0,0,5,2] [] Required := by
  refine priced 10000 [(756,p 0x75d396a18b48b5a0aa239482c518828c2),(84,p 0x3ae98b50b5a499e39482c518828c2),(84,p 0x3ae96b50b5a499e31482c418820c2),(84,p 0x1d64b5a879a294824418820c2),(253,p 0x74b5ac79a294824318818c2),(84,p 0x74b5ac796294824318818c2)] ?_
  decide +kernel

theorem step13205 : Forces 15 137 12 [1,3,0,8,0,0,9,0,6,10,11,0,5,2] [] Required := by
  refine priced 10000 [(52,p 0xe9cc58e62873125cb41caa2394834518828c2),(157,p 0xe9cc58e62873125ca41c9a2394834518828c2),(498,p 0xe9cc58e62863125ca41c9a2394834518828c2),(105,p 0xe9cc58e62863125ca41c99e394834518828c2),(52,p 0xe9cc58e62863125ca41c99e39482c518828c2),(235,p 0x3a631654941c89a294824418820c2)] ?_
  decide +kernel

theorem step13206 : Forces 15 137 12 [1,3,0,8,0,0,9,0,6,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step5751 : Forces 15 137 11 [1,3,0,8,0,0,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step13200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13201⟩, True.intro⟩, step13202⟩, step13203⟩, True.intro⟩, step13204⟩, True.intro⟩, True.intro⟩, step13205⟩, step13206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5752 : Forces 15 137 11 [1,3,0,8,0,0,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 10001 [(83,p 0x1d398b3a72925cb41caa641483c718838c2),(334,p 0x1d398b3a62925ca41c9a239482c518828c2),(139,p 0x1d398b3a62925ca41c99e39482c518828c2),(111,p 0x1d398b325a9254a41c99e39482c518828c2),(444,p 0x1d398b2e5a9254941c89e314824418820c2),(139,p 0x1d398b2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step13207 : Forces 15 137 12 [1,3,0,8,0,0,9,0,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13208 : Forces 15 137 12 [1,3,11,8,0,0,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step23766 : Forces 15 137 13 [1,3,0,8,11,0,9,0,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step23767 : Forces 15 137 13 [1,3,12,8,11,0,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23768 : Forces 15 137 13 [1,3,0,8,11,12,9,0,6,0,0,10,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9ca4972907128309414420834618830c2),(1,p 0x1d64b524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step32028 : Forces 15 137 14 [1,3,0,8,11,0,9,12,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32029 : Forces 15 137 14 [1,3,13,8,11,0,9,12,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32030 : Forces 15 137 14 [1,3,0,8,11,13,9,12,6,0,0,10,5,2] [] Required := by
  refine priced 9999 [(333,p 0x75d394918a40b51c528c34618830c2),(667,p 0x3ac96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step32031 : Forces 15 137 14 [1,3,0,8,11,0,9,12,6,13,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step32032 : Forces 15 137 14 [1,3,0,8,11,0,9,12,6,0,13,10,5,2] [] Required := by
  refine priced 10002 [(476,p 0xe98a48b520528e4c831439882c518828c2),(953,p 0x5cb5245290447314318824418820c2)] ?_
  decide +kernel

theorem step23769 : Forces 15 137 13 [1,3,0,8,11,0,9,12,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step32028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32029⟩, True.intro⟩, True.intro⟩, step32030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32031⟩, step32032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23770 : Forces 15 137 13 [1,3,0,8,11,0,9,0,6,12,0,10,5,2] [] Required := by
  refine priced 84 [(1,p 0x3a72d439692e520e549314418834618830c2),(5,p 0x3a72d431692a520e4c831439882c518828c2),(3,p 0x3a62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step23771 : Forces 15 137 13 [1,3,0,8,11,0,9,0,6,0,12,10,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1d31492a520e4c831439882c518828c2),(666,p 0x172d492a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step13209 : Forces 15 137 12 [1,3,0,8,11,0,9,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step23766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23767⟩, True.intro⟩, True.intro⟩, step23768⟩, True.intro⟩, step23769⟩, True.intro⟩, step23770⟩, step23771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23772 : Forces 15 137 13 [1,3,0,8,0,11,9,0,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23773 : Forces 15 137 13 [1,3,12,8,0,11,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23774 : Forces 15 137 13 [1,3,0,8,12,11,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step32033 : Forces 15 137 14 [1,3,0,8,0,11,9,12,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c5245a90294722394834518828c2),(2,p 0xeae5a9229481e314824418820c2),(2,p 0x1754a524314a1c318818c2)] ?_
  decide +kernel

theorem step32034 : Forces 15 137 14 [1,3,13,8,0,11,9,12,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32035 : Forces 15 137 14 [1,3,0,8,13,11,9,12,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step32036 : Forces 15 137 14 [1,3,0,8,0,11,9,12,6,13,0,10,5,2] [] Required := by
  refine priced 9997 [(270,p 0x74e5a872d22d6826414834618830c2),(271,p 0x3a5ad42d691e39482c418820c2),(810,p 0x3a5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step32037 : Forces 15 137 14 [1,3,0,8,0,11,9,12,6,0,13,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step23775 : Forces 15 137 13 [1,3,0,8,0,11,9,12,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step32033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32034⟩, True.intro⟩, step32035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32036⟩, step32037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32038 : Forces 15 137 14 [1,3,0,8,0,11,9,0,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32039 : Forces 15 137 14 [1,3,13,8,0,11,9,0,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32040 : Forces 15 137 14 [1,3,0,8,13,11,9,0,6,12,0,10,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step37044 : Forces 15 137 15 [1,3,0,8,0,11,9,13,6,12,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37045 : Forces 15 137 15 [1,3,14,8,0,11,9,13,6,12,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37046 : Forces 15 137 15 [1,3,0,8,14,11,9,13,6,12,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step37047 : Forces 15 137 15 [1,3,0,8,0,11,9,13,6,12,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step32041 : Forces 15 137 14 [1,3,0,8,0,11,9,13,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step37044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37045⟩, True.intro⟩, step37046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32042 : Forces 15 137 14 [1,3,0,8,0,11,9,0,6,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23776 : Forces 15 137 13 [1,3,0,8,0,11,9,0,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step32038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32039⟩, True.intro⟩, step32040⟩, True.intro⟩, True.intro⟩, step32041⟩, True.intro⟩, True.intro⟩, step32042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23777 : Forces 15 137 13 [1,3,0,8,0,11,9,0,6,0,12,10,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13210 : Forces 15 137 12 [1,3,0,8,0,11,9,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step23772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23773⟩, True.intro⟩, step23774⟩, True.intro⟩, True.intro⟩, step23775⟩, True.intro⟩, step23776⟩, step23777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13211 : Forces 15 137 12 [1,3,0,8,0,0,9,11,6,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step13212 : Forces 15 137 12 [1,3,0,8,0,0,9,0,6,11,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step13213 : Forces 15 137 12 [1,3,0,8,0,0,9,0,6,0,11,10,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72925ca41c99e39482c518828c2),(4,p 0x2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step5753 : Forces 15 137 11 [1,3,0,8,0,0,9,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step13207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13208⟩, True.intro⟩, step13209⟩, step13210⟩, True.intro⟩, step13211⟩, True.intro⟩, step13212⟩, step13213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2503 : Forces 15 137 10 [1,3,0,8,0,0,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5747⟩, True.intro⟩, step5748⟩, step5749⟩, True.intro⟩, step5750⟩, True.intro⟩, step5751⟩, step5752⟩, step5753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5754 : Forces 15 137 11 [1,3,0,8,0,0,0,9,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a9a2394834518828c2),(2,p 0x3aeae5a9229482689e314824418820c2),(2,p 0x75754a52489e314a1c318818c2)] ?_
  decide +kernel

theorem step5755 : Forces 15 137 11 [1,3,10,8,0,0,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(435,p 0x1d7592d4916a4154cf18a40a51852882942),(435,p 0x1d7592d4916a4154cd18a40a51852882942),(434,p 0x3aeae5a9229482689a3148),(435,p 0x75754a52489e314a)] ?_
  decide +kernel

theorem step13214 : Forces 15 137 12 [1,3,0,8,10,0,0,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c8314398834518828c2),(2,p 0x1d7572d4914a413447314318824418820c2),(2,p 0x75754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step13215 : Forces 15 137 12 [1,3,11,8,10,0,0,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step13216 : Forces 15 137 12 [1,3,0,8,10,11,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13217 : Forces 15 137 12 [1,3,0,8,10,0,11,9,6,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xebad96a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13218 : Forces 15 137 12 [1,3,0,8,10,0,0,9,6,11,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0xeba72d4396918b415549314418834618830c2),(334,p 0xeba6ad42d6916b4154c831439882c518828c2),(333,p 0x75d316a16b49544731431882c518828c2)] ?_
  decide +kernel

theorem step13219 : Forces 15 137 12 [1,3,0,8,10,0,0,9,6,0,11,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step13220 : Forces 15 137 12 [1,3,0,8,10,0,0,9,6,0,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step5756 : Forces 15 137 11 [1,3,0,8,10,0,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13215⟩, True.intro⟩, True.intro⟩, step13216⟩, step13217⟩, True.intro⟩, True.intro⟩, step13218⟩, step13219⟩, step13220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13221 : Forces 15 137 12 [1,3,0,8,0,10,0,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step13222 : Forces 15 137 12 [1,3,11,8,0,10,0,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step13223 : Forces 15 137 12 [1,3,0,8,11,10,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13224 : Forces 15 137 12 [1,3,0,8,0,10,11,9,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step13225 : Forces 15 137 12 [1,3,0,8,0,10,0,9,6,11,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xeba72d4396918b41728e626414834618830c2),(1,p 0xeba72d4396918b41528e626414834618830c2),(2,p 0x75b2d6a16b49320e61a314824418820c2),(1,p 0x3ac96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step13226 : Forces 15 137 12 [1,3,0,8,0,10,0,9,6,0,11,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step23778 : Forces 15 137 13 [1,3,0,8,0,10,0,9,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step23779 : Forces 15 137 13 [1,3,12,8,0,10,0,9,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step23780 : Forces 15 137 13 [1,3,0,8,12,10,0,9,6,0,0,11,5,2] [] Required := by
  refine priced 84 [(4,p 0x3ae9ca48c520a94730939441c834618830c2),(1,p 0x1d5ca52452904c939839ca24418820c2),(3,p 0xeae529229482641cc24418820c2),(2,p 0xdae529229482641cc24418820c2)] ?_
  decide +kernel

theorem step23781 : Forces 15 137 13 [1,3,0,8,0,10,12,9,6,0,0,11,5,2] [] Required := by
  refine priced 10004 [(309,p 0x3ae9ca48c5205a8e294626494834618830c2),(185,p 0x1d5cb524529029471e314824418820c2),(679,p 0xeae5a9229481e314824418820c2),(185,p 0xbaa529229481a314824418820c2)] ?_
  decide +kernel

theorem step23782 : Forces 15 137 13 [1,3,0,8,0,10,0,9,6,12,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step23783 : Forces 15 137 13 [1,3,0,8,0,10,0,9,6,0,12,11,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1d39491ca41728e626414834618830c2),(333,p 0x192d4914a41320e61e314824418820c2),(667,p 0x172d4914a41320e61e314824418820c2),(333,p 0x172d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step13227 : Forces 15 137 12 [1,3,0,8,0,10,0,9,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step23778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23779⟩, True.intro⟩, step23780⟩, True.intro⟩, step23781⟩, True.intro⟩, True.intro⟩, step23782⟩, step23783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5757 : Forces 15 137 11 [1,3,0,8,0,10,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13222⟩, True.intro⟩, step13223⟩, True.intro⟩, step13224⟩, True.intro⟩, True.intro⟩, step13225⟩, step13226⟩, step13227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13228 : Forces 15 137 12 [1,3,0,8,0,0,10,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c9a2394834518828c2),(2,p 0xebab96a48a52089e314824418820c2),(2,p 0x1d5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step13229 : Forces 15 137 12 [1,3,11,8,0,0,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step13230 : Forces 15 137 12 [1,3,0,8,11,0,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step13231 : Forces 15 137 12 [1,3,0,8,0,11,10,9,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step13232 : Forces 15 137 12 [1,3,0,8,0,0,10,9,6,11,0,0,5,2] [] Required := by
  refine priced 10000 [(756,p 0x75d396a18b48b5a0aa239482c518828c2),(84,p 0x3ae98b50b5a499e39482c518828c2),(84,p 0x3ae96b50b5a499e31482c418820c2),(84,p 0x1d64b5a879a294824418820c2),(253,p 0x74b5ac79a294824318818c2),(84,p 0x74b5ac796294824318818c2)] ?_
  decide +kernel

theorem step13233 : Forces 15 137 12 [1,3,0,8,0,0,10,9,6,0,11,0,5,2] [] Required := by
  refine priced 10005 [(17,p 0xe9cc59d394918a40b51c9a639482c518828c2),(445,p 0xe9cc59d314916a40a51c9a639482c518828c2),(17,p 0xe9cc59d314916a40a51c99e31482c518828c2),(16,p 0xe9cc5992d4916a40a51c99e31482c518828c2),(165,p 0xe9cc5972d4916a40a51c99e31482c518828c2),(660,p 0x74e62cb96a48a52089e314824418820c2),(17,p 0x74e62cb96a48a520796294824418820c2)] ?_
  decide +kernel

theorem step23784 : Forces 15 137 13 [1,3,0,8,0,0,10,9,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step23785 : Forces 15 137 13 [1,3,12,8,0,0,10,9,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step32043 : Forces 15 137 14 [1,3,0,8,12,0,10,9,6,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32044 : Forces 15 137 14 [1,3,13,8,12,0,10,9,6,0,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32045 : Forces 15 137 14 [1,3,0,8,12,13,10,9,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step32046 : Forces 15 137 14 [1,3,0,8,12,0,10,9,6,13,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step32047 : Forces 15 137 14 [1,3,0,8,12,0,10,9,6,0,13,11,5,2] [] Required := by
  refine priced 10002 [(476,p 0xe98a48b520528e4c831439882c518828c2),(953,p 0x5cb5245290447314318824418820c2)] ?_
  decide +kernel

theorem step23786 : Forces 15 137 13 [1,3,0,8,12,0,10,9,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step32043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32044⟩, True.intro⟩, True.intro⟩, step32045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32046⟩, step32047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23787 : Forces 15 137 13 [1,3,0,8,0,12,10,9,6,0,0,11,5,2] [] Required := by
  refine priced 10004 [(309,p 0x3ae9ca48c5205a8e294626494834618830c2),(185,p 0x1d5cb524529029471e314824418820c2),(679,p 0xeae5a9229481e314824418820c2),(185,p 0xbaa529229481a314824418820c2)] ?_
  decide +kernel

theorem step23788 : Forces 15 137 13 [1,3,0,8,0,0,10,9,6,12,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step23789 : Forces 15 137 13 [1,3,0,8,0,0,10,9,6,0,12,11,5,2] [] Required := by
  refine priced 5001 [(111,p 0x1d394918a40b51c9a639482c518828c2),(611,p 0xb96a48a52089e314824418820c2),(56,p 0xb96a48a52089a294824418820c2)] ?_
  decide +kernel

theorem step13234 : Forces 15 137 12 [1,3,0,8,0,0,10,9,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step23784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23785⟩, True.intro⟩, step23786⟩, step23787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23788⟩, step23789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5758 : Forces 15 137 11 [1,3,0,8,0,0,10,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13229⟩, True.intro⟩, step13230⟩, step13231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13232⟩, step13233⟩, step13234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5759 : Forces 15 137 11 [1,3,0,8,0,0,0,9,6,10,0,0,5,2] [] Required := by
  refine priced 10002 [(250,p 0x1d74e5a872d239682eaaa494834618830c2),(83,p 0x1d74e5a872d239682eaa6414834618830c2),(167,p 0x1d74e5a872d231682aaa6414834618830c2),(667,p 0x7592d6a2679a294824418820c2)] ?_
  decide +kernel

theorem step5760 : Forces 15 137 11 [1,3,0,8,0,0,0,9,6,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62922d482a9a2394834518828c2),(1,p 0x1d398b2e5a9229482689e314824418820c2)] ?_
  decide +kernel

theorem step5761 : Forces 15 137 11 [1,3,0,8,0,0,0,9,6,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 13 15 ?_
  decide +kernel

theorem step2504 : Forces 15 137 10 [1,3,0,8,0,0,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5755⟩, True.intro⟩, step5756⟩, step5757⟩, step5758⟩, True.intro⟩, True.intro⟩, step5759⟩, step5760⟩, step5761⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
