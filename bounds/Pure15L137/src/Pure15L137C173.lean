import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5770 : Forces 15 137 11 [1,3,0,8,0,0,0,0,6,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa9a2394834518828c2),(2,p 0x1d5cb524aa689e314824418820c2),(2,p 0x5d529492689e314a1c318818c2)] ?_
  decide +kernel

theorem step5771 : Forces 15 137 11 [1,3,10,8,0,0,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step13249 : Forces 15 137 12 [1,3,0,8,10,0,0,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d54c8314398834518828c2),(2,p 0xeae5a92553447314318824418820c2),(2,p 0x5d529492689e318a1c318818c2)] ?_
  decide +kernel

theorem step13250 : Forces 15 137 12 [1,3,11,8,10,0,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step13251 : Forces 15 137 12 [1,3,0,8,10,11,0,0,6,0,0,9,5,2] [] Required := by
  refine priced 10003 [(217,p 0x75d39492ea94730939449c83c618830c2),(435,p 0x75d39492ea92730939439c834618830c2),(218,p 0x7592d492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step23814 : Forces 15 137 13 [1,3,0,8,10,0,11,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step23815 : Forces 15 137 13 [1,3,12,8,10,0,11,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step23816 : Forces 15 137 13 [1,3,0,8,10,12,11,0,6,0,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9ca4972907128309414420834618830c2),(1,p 0x1d64b524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step23817 : Forces 15 137 13 [1,3,0,8,10,0,11,12,6,0,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step23818 : Forces 15 137 13 [1,3,0,8,10,0,11,0,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step23819 : Forces 15 137 13 [1,3,0,8,10,0,11,0,6,0,12,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1d31492a520e4c831439882c518828c2),(666,p 0x172d492a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step13252 : Forces 15 137 12 [1,3,0,8,10,0,11,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step23814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23815⟩, True.intro⟩, True.intro⟩, step23816⟩, True.intro⟩, step23817⟩, True.intro⟩, step23818⟩, step23819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23820 : Forces 15 137 13 [1,3,0,8,10,0,0,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step23821 : Forces 15 137 13 [1,3,12,8,10,0,0,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step23822 : Forces 15 137 13 [1,3,0,8,10,12,0,11,6,0,0,9,5,2] [] Required := by
  refine priced 12 [(1,p 0x3ae9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step32073 : Forces 15 137 14 [1,3,0,8,10,0,12,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32074 : Forces 15 137 14 [1,3,13,8,10,0,12,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32075 : Forces 15 137 14 [1,3,0,8,10,13,12,11,6,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step39529 : Forces 15 137 16 [1,3,0,8,10,0,12,11,6,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step39530 : Forces 15 137 16 [1,3,15,8,10,0,12,11,6,13,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step42560 : Forces 15 137 21 [1,3,0,8,10,15,12,11,6,13,0,9,5,2] [20] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42561 : Forces 15 137 21 [1,3,20,8,10,15,12,11,6,13,0,9,5,2] [] Required := by
  refine collision 0 5 6 10 42 ?_
  decide +kernel

theorem step42562 : Forces 15 137 21 [1,3,0,8,10,15,12,11,6,13,20,9,5,2] [] Required := by
  refine collision 6 9 10 12 29 ?_
  decide +kernel

theorem step42557 : Forces 15 137 20 [1,3,0,8,10,15,12,11,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step42560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42501 : Forces 15 137 19 [1,3,0,8,10,15,12,11,6,13,0,9,5,2] [] Required := by
  refine advance 8 10 ?_ step42557
  decide +kernel

theorem step42312 : Forces 15 137 18 [1,3,0,8,10,15,12,11,6,13,0,9,5,2] [] Required := by
  refine advance 3 5 ?_ step42501
  decide +kernel

theorem step41311 : Forces 15 137 17 [1,3,0,8,10,15,12,11,6,13,0,9,5,2] [] Required := by
  refine advance 7 9 ?_ step42312
  decide +kernel

theorem step39531 : Forces 15 137 16 [1,3,0,8,10,15,12,11,6,13,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41311
  decide +kernel

theorem step39532 : Forces 15 137 16 [1,3,0,8,10,0,12,11,6,13,15,9,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step37060 : Forces 15 137 15 [1,3,0,8,10,0,12,11,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step39529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39530⟩, True.intro⟩, True.intro⟩, step39531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32076 : Forces 15 137 14 [1,3,0,8,10,0,12,11,6,13,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37060
  decide +kernel

theorem step32077 : Forces 15 137 14 [1,3,0,8,10,0,12,11,6,0,13,9,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step23823 : Forces 15 137 13 [1,3,0,8,10,0,12,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32074⟩, True.intro⟩, True.intro⟩, step32075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32076⟩, step32077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23824 : Forces 15 137 13 [1,3,0,8,10,0,0,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step23825 : Forces 15 137 13 [1,3,0,8,10,0,0,11,6,0,12,9,5,2] [] Required := by
  refine priced 9999 [(217,p 0x1d394918a4154c9314418834618830c2),(435,p 0x1d354916a4154c831439882c518828c2),(580,p 0xb94a4933c6314318824418820c2),(725,p 0x1e318c)] ?_
  decide +kernel

theorem step13253 : Forces 15 137 12 [1,3,0,8,10,0,0,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step23820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23821⟩, True.intro⟩, True.intro⟩, step23822⟩, step23823⟩, True.intro⟩, True.intro⟩, step23824⟩, step23825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23826 : Forces 15 137 13 [1,3,0,8,10,0,0,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d54c8314398834518828c2),(2,p 0x74b5a85ad2553447314318824418820c2),(2,p 0x2d6b2689e318a1c318818c2)] ?_
  decide +kernel

theorem step23827 : Forces 15 137 13 [1,3,12,8,10,0,0,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step23828 : Forces 15 137 13 [1,3,0,8,10,12,0,0,6,11,0,9,5,2] [] Required := by
  refine priced 9997 [(127,p 0x3a72d439692ea94730939441c83c618830c2),(506,p 0x3a72d439692ea94730939441c834618830c2),(126,p 0x3a72d439692ea94730839439c834618830c2),(127,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step32078 : Forces 15 137 14 [1,3,0,8,10,0,12,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32079 : Forces 15 137 14 [1,3,13,8,10,0,12,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32080 : Forces 15 137 14 [1,3,0,8,10,13,12,0,6,11,0,9,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step32081 : Forces 15 137 14 [1,3,0,8,10,0,12,13,6,11,0,9,5,2] [] Required := by
  refine priced 10001 [(233,p 0xe9cb50e5a45ad0549314418834618830c2),(697,p 0x74e5a862d24c731439882c518828c2),(930,p 0x631818c6)] ?_
  decide +kernel

theorem step32082 : Forces 15 137 14 [1,3,0,8,10,0,12,0,6,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step23829 : Forces 15 137 13 [1,3,0,8,10,0,12,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32079⟩, True.intro⟩, True.intro⟩, step32080⟩, True.intro⟩, step32081⟩, True.intro⟩, True.intro⟩, step32082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23830 : Forces 15 137 13 [1,3,0,8,10,0,0,12,6,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step23831 : Forces 15 137 13 [1,3,0,8,10,0,0,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d54c8314398834518828c2),(2,p 0x553447314318824418820c2),(2,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step13254 : Forces 15 137 12 [1,3,0,8,10,0,0,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step23826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23827⟩, True.intro⟩, True.intro⟩, step23828⟩, step23829⟩, step23830⟩, True.intro⟩, True.intro⟩, step23831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13255 : Forces 15 137 12 [1,3,0,8,10,0,0,0,6,0,11,9,5,2] [] Required := by
  refine priced 10003 [(278,p 0x3a6a925d54c831439882c518828c2),(278,p 0x3a62925534c731439882c518828c2),(833,p 0x2e5a92553447314318824418820c2)] ?_
  decide +kernel

theorem step5772 : Forces 15 137 11 [1,3,0,8,10,0,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13250⟩, True.intro⟩, True.intro⟩, step13251⟩, step13252⟩, step13253⟩, True.intro⟩, step13254⟩, step13255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13256 : Forces 15 137 12 [1,3,0,8,0,10,0,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step13257 : Forces 15 137 12 [1,3,11,8,0,10,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step13258 : Forces 15 137 12 [1,3,0,8,11,10,0,0,6,0,0,9,5,2] [] Required := by
  refine priced 10003 [(217,p 0x75d39492ea94730939441c83c618830c2),(435,p 0x75d39492ea92730939441c834618830c2),(218,p 0x7592d492a992730739439c82c518828c2)] ?_
  decide +kernel

theorem step23832 : Forces 15 137 13 [1,3,0,8,0,10,11,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23833 : Forces 15 137 13 [1,3,12,8,0,10,11,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step23834 : Forces 15 137 13 [1,3,0,8,12,10,11,0,6,0,0,9,5,2] [] Required := by
  refine priced 10003 [(513,p 0x3ae9ca4972907148309414420834618830c2),(256,p 0xeb25a9254941c4a0c2c518828c2),(257,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step32083 : Forces 15 137 14 [1,3,0,8,0,10,11,12,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c5245a90294722394834518828c2),(2,p 0xeae5a9229481e314824418820c2),(2,p 0x1754a524314a1c318818c2)] ?_
  decide +kernel

theorem step32084 : Forces 15 137 14 [1,3,13,8,0,10,11,12,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32085 : Forces 15 137 14 [1,3,0,8,13,10,11,12,6,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step39533 : Forces 15 137 16 [1,3,0,8,0,10,11,12,6,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39534 : Forces 15 137 16 [1,3,15,8,0,10,11,12,6,13,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step39535 : Forces 15 137 16 [1,3,0,8,15,10,11,12,6,13,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step39536 : Forces 15 137 16 [1,3,0,8,0,10,11,12,6,13,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step37061 : Forces 15 137 15 [1,3,0,8,0,10,11,12,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step39533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39534⟩, True.intro⟩, step39535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32086 : Forces 15 137 14 [1,3,0,8,0,10,11,12,6,13,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37061
  decide +kernel

theorem step32087 : Forces 15 137 14 [1,3,0,8,0,10,11,12,6,0,13,9,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step23835 : Forces 15 137 13 [1,3,0,8,0,10,11,12,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32084⟩, True.intro⟩, step32085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32086⟩, step32087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32088 : Forces 15 137 14 [1,3,0,8,0,10,11,0,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32089 : Forces 15 137 14 [1,3,13,8,0,10,11,0,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32090 : Forces 15 137 14 [1,3,0,8,13,10,11,0,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step39537 : Forces 15 137 16 [1,3,0,8,0,10,11,13,6,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39538 : Forces 15 137 16 [1,3,15,8,0,10,11,13,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step42313 : Forces 15 137 18 [1,3,0,8,15,10,11,13,6,12,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42314 : Forces 15 137 18 [1,3,17,8,15,10,11,13,6,12,0,9,5,2] [] Required := by
  refine collision 2 5 5 9 40 ?_
  decide +kernel

theorem step42315 : Forces 15 137 18 [1,3,0,8,15,10,11,13,6,12,17,9,5,2] [] Required := by
  refine collision 3 6 10 14 33 ?_
  decide +kernel

theorem step41312 : Forces 15 137 17 [1,3,0,8,15,10,11,13,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step42313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39539 : Forces 15 137 16 [1,3,0,8,15,10,11,13,6,12,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41312
  decide +kernel

theorem step39540 : Forces 15 137 16 [1,3,0,8,0,10,11,13,6,12,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step37062 : Forces 15 137 15 [1,3,0,8,0,10,11,13,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step39537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39538⟩, True.intro⟩, step39539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32091 : Forces 15 137 14 [1,3,0,8,0,10,11,13,6,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37062
  decide +kernel

theorem step32092 : Forces 15 137 14 [1,3,0,8,0,10,11,0,6,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23836 : Forces 15 137 13 [1,3,0,8,0,10,11,0,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step32088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32089⟩, True.intro⟩, step32090⟩, True.intro⟩, True.intro⟩, step32091⟩, True.intro⟩, True.intro⟩, step32092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23837 : Forces 15 137 13 [1,3,0,8,0,10,11,0,6,0,12,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step13259 : Forces 15 137 12 [1,3,0,8,0,10,11,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step23832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23833⟩, True.intro⟩, step23834⟩, True.intro⟩, True.intro⟩, step23835⟩, True.intro⟩, step23836⟩, step23837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23838 : Forces 15 137 13 [1,3,0,8,0,10,0,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step23839 : Forces 15 137 13 [1,3,12,8,0,10,0,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step23840 : Forces 15 137 13 [1,3,0,8,12,10,0,11,6,0,0,9,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca48b520a94730939441c834618830c2),(322,p 0x3ae9ca48b520a92730939441c834618830c2),(323,p 0x1d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step32093 : Forces 15 137 14 [1,3,0,8,0,10,12,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c5245a90294722394834518828c2),(2,p 0xeae5a9229481e314824418820c2),(2,p 0x1754a524314a1c318818c2)] ?_
  decide +kernel

theorem step32094 : Forces 15 137 14 [1,3,13,8,0,10,12,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32095 : Forces 15 137 14 [1,3,0,8,13,10,12,11,6,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step39541 : Forces 15 137 16 [1,3,0,8,0,10,12,11,6,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39542 : Forces 15 137 16 [1,3,15,8,0,10,12,11,6,13,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step39543 : Forces 15 137 16 [1,3,0,8,15,10,12,11,6,13,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step39544 : Forces 15 137 16 [1,3,0,8,0,10,12,11,6,13,15,9,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step37063 : Forces 15 137 15 [1,3,0,8,0,10,12,11,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step39541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39542⟩, True.intro⟩, step39543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32096 : Forces 15 137 14 [1,3,0,8,0,10,12,11,6,13,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37063
  decide +kernel

theorem step32097 : Forces 15 137 14 [1,3,0,8,0,10,12,11,6,0,13,9,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step23841 : Forces 15 137 13 [1,3,0,8,0,10,12,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32094⟩, True.intro⟩, step32095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32096⟩, step32097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32098 : Forces 15 137 14 [1,3,0,8,0,10,0,11,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step32099 : Forces 15 137 14 [1,3,13,8,0,10,0,11,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32100 : Forces 15 137 14 [1,3,0,8,13,10,0,11,6,12,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step39545 : Forces 15 137 16 [1,3,0,8,0,10,13,11,6,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39546 : Forces 15 137 16 [1,3,15,8,0,10,13,11,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step39547 : Forces 15 137 16 [1,3,0,8,15,10,13,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step39548 : Forces 15 137 16 [1,3,0,8,0,10,13,11,6,12,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step37064 : Forces 15 137 15 [1,3,0,8,0,10,13,11,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step39545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39546⟩, True.intro⟩, step39547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32101 : Forces 15 137 14 [1,3,0,8,0,10,13,11,6,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37064
  decide +kernel

theorem step32102 : Forces 15 137 14 [1,3,0,8,0,10,0,11,6,12,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step23842 : Forces 15 137 13 [1,3,0,8,0,10,0,11,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step32098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32099⟩, True.intro⟩, step32100⟩, True.intro⟩, step32101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23843 : Forces 15 137 13 [1,3,0,8,0,10,0,11,6,0,12,9,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1d39491ca41728e626414834618830c2),(333,p 0x192d4914a41320e61e314824418820c2),(667,p 0x172d4914a41320e61e314824418820c2),(333,p 0x172d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step13260 : Forces 15 137 12 [1,3,0,8,0,10,0,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step23838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23839⟩, True.intro⟩, step23840⟩, True.intro⟩, step23841⟩, True.intro⟩, True.intro⟩, step23842⟩, step23843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23844 : Forces 15 137 13 [1,3,0,8,0,10,0,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step23845 : Forces 15 137 13 [1,3,12,8,0,10,0,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step23846 : Forces 15 137 13 [1,3,0,8,12,10,0,0,6,11,0,9,5,2] [] Required := by
  refine priced 9997 [(127,p 0x3a72d439692ea94730939441c83c618830c2),(506,p 0x3a72d439692ea94730939441c834618830c2),(126,p 0x3a72d439692ea94730839439c834618830c2),(127,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step32103 : Forces 15 137 14 [1,3,0,8,0,10,12,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32104 : Forces 15 137 14 [1,3,13,8,0,10,12,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32105 : Forces 15 137 14 [1,3,0,8,13,10,12,0,6,11,0,9,5,2] [] Required := by
  refine priced 5001 [(345,p 0x1d396a1cb4972907148309414420834618830c2),(43,p 0x74e5a862d254a41c4a0c34618830c2),(86,p 0xb5ac4a1024318818c2)] ?_
  decide +kernel

theorem step39549 : Forces 15 137 16 [1,3,0,8,0,10,12,13,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39550 : Forces 15 137 16 [1,3,15,8,0,10,12,13,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step39551 : Forces 15 137 16 [1,3,0,8,15,10,12,13,6,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step39552 : Forces 15 137 16 [1,3,0,8,0,10,12,13,6,11,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step37065 : Forces 15 137 15 [1,3,0,8,0,10,12,13,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39550⟩, True.intro⟩, step39551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32106 : Forces 15 137 14 [1,3,0,8,0,10,12,13,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37065
  decide +kernel

theorem step32107 : Forces 15 137 14 [1,3,0,8,0,10,12,0,6,11,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step23847 : Forces 15 137 13 [1,3,0,8,0,10,12,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32104⟩, True.intro⟩, step32105⟩, True.intro⟩, True.intro⟩, step32106⟩, True.intro⟩, True.intro⟩, step32107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32108 : Forces 15 137 14 [1,3,0,8,0,10,0,12,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step32109 : Forces 15 137 14 [1,3,13,8,0,10,0,12,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32110 : Forces 15 137 14 [1,3,0,8,13,10,0,12,6,11,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step39553 : Forces 15 137 16 [1,3,0,8,0,10,13,12,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39554 : Forces 15 137 16 [1,3,15,8,0,10,13,12,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step39555 : Forces 15 137 16 [1,3,0,8,15,10,13,12,6,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step39556 : Forces 15 137 16 [1,3,0,8,0,10,13,12,6,11,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step37066 : Forces 15 137 15 [1,3,0,8,0,10,13,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39554⟩, True.intro⟩, step39555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32111 : Forces 15 137 14 [1,3,0,8,0,10,13,12,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37066
  decide +kernel

theorem step32112 : Forces 15 137 14 [1,3,0,8,0,10,0,12,6,11,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step23848 : Forces 15 137 13 [1,3,0,8,0,10,0,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32109⟩, True.intro⟩, step32110⟩, True.intro⟩, step32111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23849 : Forces 15 137 13 [1,3,0,8,0,10,0,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step13261 : Forces 15 137 12 [1,3,0,8,0,10,0,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step23844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23845⟩, True.intro⟩, step23846⟩, True.intro⟩, step23847⟩, step23848⟩, True.intro⟩, True.intro⟩, step23849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13262 : Forces 15 137 12 [1,3,0,8,0,10,0,0,6,0,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x325a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step5773 : Forces 15 137 11 [1,3,0,8,0,10,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13257⟩, True.intro⟩, step13258⟩, True.intro⟩, step13259⟩, step13260⟩, True.intro⟩, step13261⟩, step13262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13263 : Forces 15 137 12 [1,3,0,8,0,0,10,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13264 : Forces 15 137 12 [1,3,11,8,0,0,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step23850 : Forces 15 137 13 [1,3,0,8,11,0,10,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step23851 : Forces 15 137 13 [1,3,12,8,11,0,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32113 : Forces 15 137 14 [1,3,0,8,11,12,10,0,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step32114 : Forces 15 137 14 [1,3,13,8,11,12,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32115 : Forces 15 137 14 [1,3,0,8,11,12,10,13,6,0,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step32116 : Forces 15 137 14 [1,3,0,8,11,12,10,0,6,13,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step32117 : Forces 15 137 14 [1,3,0,8,11,12,10,0,6,0,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step23852 : Forces 15 137 13 [1,3,0,8,11,12,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32115⟩, True.intro⟩, step32116⟩, step32117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32118 : Forces 15 137 14 [1,3,0,8,11,0,10,12,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32119 : Forces 15 137 14 [1,3,13,8,11,0,10,12,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39557 : Forces 15 137 16 [1,3,0,8,11,13,10,12,6,0,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step39558 : Forces 15 137 16 [1,3,15,8,11,13,10,12,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step39559 : Forces 15 137 16 [1,3,0,8,11,13,10,12,6,15,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0xe9cb50e5a45ad034618830c2),(1,p 0x74c5a85ad22c518828c2)] ?_
  decide +kernel

theorem step39560 : Forces 15 137 16 [1,3,0,8,11,13,10,12,6,0,15,9,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step37067 : Forces 15 137 15 [1,3,0,8,11,13,10,12,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step39557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39559⟩, step39560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32120 : Forces 15 137 14 [1,3,0,8,11,13,10,12,6,0,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37067
  decide +kernel

theorem step32121 : Forces 15 137 14 [1,3,0,8,11,0,10,12,6,13,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step32122 : Forces 15 137 14 [1,3,0,8,11,0,10,12,6,0,13,9,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step23853 : Forces 15 137 13 [1,3,0,8,11,0,10,12,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32119⟩, True.intro⟩, True.intro⟩, step32120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32121⟩, step32122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32123 : Forces 15 137 14 [1,3,0,8,11,0,10,0,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32124 : Forces 15 137 14 [1,3,13,8,11,0,10,0,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32125 : Forces 15 137 14 [1,3,0,8,11,13,10,0,6,12,0,9,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step32126 : Forces 15 137 14 [1,3,0,8,11,0,10,13,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step32127 : Forces 15 137 14 [1,3,0,8,11,0,10,0,6,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step23854 : Forces 15 137 13 [1,3,0,8,11,0,10,0,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step32123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32124⟩, True.intro⟩, True.intro⟩, step32125⟩, True.intro⟩, step32126⟩, True.intro⟩, True.intro⟩, step32127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23855 : Forces 15 137 13 [1,3,0,8,11,0,10,0,6,0,12,9,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1d31492a520e4c831439882c518828c2),(666,p 0x172d492a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step13265 : Forces 15 137 12 [1,3,0,8,11,0,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step23850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23851⟩, True.intro⟩, True.intro⟩, step23852⟩, True.intro⟩, step23853⟩, True.intro⟩, step23854⟩, step23855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23856 : Forces 15 137 13 [1,3,0,8,0,11,10,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23857 : Forces 15 137 13 [1,3,12,8,0,11,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32128 : Forces 15 137 14 [1,3,0,8,12,11,10,0,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step32129 : Forces 15 137 14 [1,3,13,8,12,11,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32130 : Forces 15 137 14 [1,3,0,8,12,11,10,13,6,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step32131 : Forces 15 137 14 [1,3,0,8,12,11,10,0,6,13,0,9,5,2] [] Required := by
  refine priced 5001 [(345,p 0x1d396a1cb4972907148309414420834618830c2),(43,p 0x74e5a862d254a41c4a0c34618830c2),(86,p 0xb5ac4a1024318818c2)] ?_
  decide +kernel

theorem step32132 : Forces 15 137 14 [1,3,0,8,12,11,10,0,6,0,13,9,5,2] [] Required := by
  refine priced 9999 [(270,p 0xe9ca4972907128309414420834518828c2),(271,p 0x3a629254941c4a0c2c518828c2),(810,p 0x2e5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step23858 : Forces 15 137 13 [1,3,0,8,12,11,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32130⟩, True.intro⟩, step32131⟩, step32132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32133 : Forces 15 137 14 [1,3,0,8,0,11,10,12,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c5245a90294722394834518828c2),(2,p 0xeae5a9229481e314824418820c2),(2,p 0x1754a524314a1c318818c2)] ?_
  decide +kernel

theorem step32134 : Forces 15 137 14 [1,3,13,8,0,11,10,12,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32135 : Forces 15 137 14 [1,3,0,8,13,11,10,12,6,0,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step39561 : Forces 15 137 16 [1,3,0,8,0,11,10,12,6,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39562 : Forces 15 137 16 [1,3,15,8,0,11,10,12,6,13,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step42316 : Forces 15 137 18 [1,3,0,8,15,11,10,12,6,13,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42317 : Forces 15 137 18 [1,3,17,8,15,11,10,12,6,13,0,9,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step42318 : Forces 15 137 18 [1,3,0,8,15,11,10,12,6,13,17,9,5,2] [] Required := by
  refine collision 5 8 10 14 33 ?_
  decide +kernel

theorem step41313 : Forces 15 137 17 [1,3,0,8,15,11,10,12,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step42316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39563 : Forces 15 137 16 [1,3,0,8,15,11,10,12,6,13,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41313
  decide +kernel

theorem step39564 : Forces 15 137 16 [1,3,0,8,0,11,10,12,6,13,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step37068 : Forces 15 137 15 [1,3,0,8,0,11,10,12,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step39561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39562⟩, True.intro⟩, step39563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32136 : Forces 15 137 14 [1,3,0,8,0,11,10,12,6,13,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37068
  decide +kernel

theorem step32137 : Forces 15 137 14 [1,3,0,8,0,11,10,12,6,0,13,9,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step23859 : Forces 15 137 13 [1,3,0,8,0,11,10,12,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32134⟩, True.intro⟩, step32135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32136⟩, step32137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32138 : Forces 15 137 14 [1,3,0,8,0,11,10,0,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32139 : Forces 15 137 14 [1,3,13,8,0,11,10,0,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32140 : Forces 15 137 14 [1,3,0,8,13,11,10,0,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step39565 : Forces 15 137 16 [1,3,0,8,0,11,10,13,6,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39566 : Forces 15 137 16 [1,3,15,8,0,11,10,13,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step39567 : Forces 15 137 16 [1,3,0,8,15,11,10,13,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step39568 : Forces 15 137 16 [1,3,0,8,0,11,10,13,6,12,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step37069 : Forces 15 137 15 [1,3,0,8,0,11,10,13,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step39565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39566⟩, True.intro⟩, step39567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32141 : Forces 15 137 14 [1,3,0,8,0,11,10,13,6,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37069
  decide +kernel

theorem step32142 : Forces 15 137 14 [1,3,0,8,0,11,10,0,6,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23860 : Forces 15 137 13 [1,3,0,8,0,11,10,0,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step32138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32139⟩, True.intro⟩, step32140⟩, True.intro⟩, True.intro⟩, step32141⟩, True.intro⟩, True.intro⟩, step32142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23861 : Forces 15 137 13 [1,3,0,8,0,11,10,0,6,0,12,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step13266 : Forces 15 137 12 [1,3,0,8,0,11,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step23856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23857⟩, True.intro⟩, step23858⟩, True.intro⟩, True.intro⟩, step23859⟩, True.intro⟩, step23860⟩, step23861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23862 : Forces 15 137 13 [1,3,0,8,0,0,10,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step23863 : Forces 15 137 13 [1,3,12,8,0,0,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32143 : Forces 15 137 14 [1,3,0,8,12,0,10,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32144 : Forces 15 137 14 [1,3,13,8,12,0,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39569 : Forces 15 137 16 [1,3,0,8,12,13,10,11,6,0,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step39570 : Forces 15 137 16 [1,3,15,8,12,13,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step39571 : Forces 15 137 16 [1,3,0,8,12,13,10,11,6,15,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step39572 : Forces 15 137 16 [1,3,0,8,12,13,10,11,6,0,15,9,5,2] [] Required := by
  refine priced 10003 [(278,p 0x1d394918a40b51c528c34618830c2),(1111,p 0x5cb524529024418820c2)] ?_
  decide +kernel

theorem step37070 : Forces 15 137 15 [1,3,0,8,12,13,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step39569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39571⟩, step39572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32145 : Forces 15 137 14 [1,3,0,8,12,13,10,11,6,0,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37070
  decide +kernel

theorem step39573 : Forces 15 137 16 [1,3,0,8,12,0,10,11,6,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step39574 : Forces 15 137 16 [1,3,15,8,12,0,10,11,6,13,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step39575 : Forces 15 137 16 [1,3,0,8,12,15,10,11,6,13,0,9,5,2] [] Required := by
  refine collision 4 6 6 9 27 ?_
  decide +kernel

theorem step39576 : Forces 15 137 16 [1,3,0,8,12,0,10,11,6,13,15,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step37071 : Forces 15 137 15 [1,3,0,8,12,0,10,11,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step39573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39574⟩, True.intro⟩, True.intro⟩, step39575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32146 : Forces 15 137 14 [1,3,0,8,12,0,10,11,6,13,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37071
  decide +kernel

theorem step32147 : Forces 15 137 14 [1,3,0,8,12,0,10,11,6,0,13,9,5,2] [] Required := by
  refine collision 6 9 10 13 27 ?_
  decide +kernel

theorem step23864 : Forces 15 137 13 [1,3,0,8,12,0,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32144⟩, True.intro⟩, True.intro⟩, step32145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32146⟩, step32147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32148 : Forces 15 137 14 [1,3,0,8,0,12,10,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c5245a90294722394834518828c2),(2,p 0xeae5a9229481e314824418820c2),(2,p 0x1754a524314a1c318818c2)] ?_
  decide +kernel

theorem step32149 : Forces 15 137 14 [1,3,13,8,0,12,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32150 : Forces 15 137 14 [1,3,0,8,13,12,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step39577 : Forces 15 137 16 [1,3,0,8,0,12,10,11,6,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39578 : Forces 15 137 16 [1,3,15,8,0,12,10,11,6,13,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step39579 : Forces 15 137 16 [1,3,0,8,15,12,10,11,6,13,0,9,5,2] [] Required := by
  refine collision 4 6 6 9 27 ?_
  decide +kernel

theorem step39580 : Forces 15 137 16 [1,3,0,8,0,12,10,11,6,13,15,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step37072 : Forces 15 137 15 [1,3,0,8,0,12,10,11,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step39577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39578⟩, True.intro⟩, step39579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32151 : Forces 15 137 14 [1,3,0,8,0,12,10,11,6,13,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37072
  decide +kernel

theorem step32152 : Forces 15 137 14 [1,3,0,8,0,12,10,11,6,0,13,9,5,2] [] Required := by
  refine collision 6 9 10 13 27 ?_
  decide +kernel

theorem step23865 : Forces 15 137 13 [1,3,0,8,0,12,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32149⟩, True.intro⟩, step32150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32151⟩, step32152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32153 : Forces 15 137 14 [1,3,0,8,0,0,10,11,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step32154 : Forces 15 137 14 [1,3,13,8,0,0,10,11,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32155 : Forces 15 137 14 [1,3,0,8,13,0,10,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step39581 : Forces 15 137 16 [1,3,0,8,0,13,10,11,6,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39582 : Forces 15 137 16 [1,3,15,8,0,13,10,11,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step39583 : Forces 15 137 16 [1,3,0,8,15,13,10,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step39584 : Forces 15 137 16 [1,3,0,8,0,13,10,11,6,12,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step37073 : Forces 15 137 15 [1,3,0,8,0,13,10,11,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step39581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39582⟩, True.intro⟩, step39583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32156 : Forces 15 137 14 [1,3,0,8,0,13,10,11,6,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37073
  decide +kernel

theorem step32157 : Forces 15 137 14 [1,3,0,8,0,0,10,11,6,12,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step23866 : Forces 15 137 13 [1,3,0,8,0,0,10,11,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step32153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32154⟩, True.intro⟩, step32155⟩, step32156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23867 : Forces 15 137 13 [1,3,0,8,0,0,10,11,6,0,12,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step13267 : Forces 15 137 12 [1,3,0,8,0,0,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step23862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23863⟩, True.intro⟩, step23864⟩, step23865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23866⟩, step23867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23868 : Forces 15 137 13 [1,3,0,8,0,0,10,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step23869 : Forces 15 137 13 [1,3,12,8,0,0,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32158 : Forces 15 137 14 [1,3,0,8,12,0,10,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32159 : Forces 15 137 14 [1,3,13,8,12,0,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39585 : Forces 15 137 16 [1,3,0,8,12,13,10,0,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step39586 : Forces 15 137 16 [1,3,15,8,12,13,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step39587 : Forces 15 137 16 [1,3,0,8,12,13,10,15,6,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step39588 : Forces 15 137 16 [1,3,0,8,12,13,10,0,6,11,15,9,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step37074 : Forces 15 137 15 [1,3,0,8,12,13,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39587⟩, True.intro⟩, True.intro⟩, step39588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32160 : Forces 15 137 14 [1,3,0,8,12,13,10,0,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37074
  decide +kernel

theorem step39589 : Forces 15 137 16 [1,3,0,8,12,0,10,13,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step39590 : Forces 15 137 16 [1,3,15,8,12,0,10,13,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step42502 : Forces 15 137 19 [1,3,0,8,12,15,10,13,6,11,0,9,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42503 : Forces 15 137 19 [1,3,18,8,12,15,10,13,6,11,0,9,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step42504 : Forces 15 137 19 [1,3,0,8,12,15,10,13,6,11,18,9,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step42319 : Forces 15 137 18 [1,3,0,8,12,15,10,13,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step42502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41314 : Forces 15 137 17 [1,3,0,8,12,15,10,13,6,11,0,9,5,2] [] Required := by
  refine advance 8 10 ?_ step42319
  decide +kernel

theorem step39591 : Forces 15 137 16 [1,3,0,8,12,15,10,13,6,11,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41314
  decide +kernel

theorem step39592 : Forces 15 137 16 [1,3,0,8,12,0,10,13,6,11,15,9,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step37075 : Forces 15 137 15 [1,3,0,8,12,0,10,13,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39590⟩, True.intro⟩, True.intro⟩, step39591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32161 : Forces 15 137 14 [1,3,0,8,12,0,10,13,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37075
  decide +kernel

theorem step32162 : Forces 15 137 14 [1,3,0,8,12,0,10,0,6,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step23870 : Forces 15 137 13 [1,3,0,8,12,0,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32159⟩, True.intro⟩, True.intro⟩, step32160⟩, True.intro⟩, step32161⟩, True.intro⟩, True.intro⟩, step32162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32163 : Forces 15 137 14 [1,3,0,8,0,12,10,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32164 : Forces 15 137 14 [1,3,13,8,0,12,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39593 : Forces 15 137 16 [1,3,0,8,13,12,10,0,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step39594 : Forces 15 137 16 [1,3,15,8,13,12,10,0,6,11,0,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a),(2,p 0x74b5a85ad254941c420c),(2,p 0x2d6b26420e)] ?_
  decide +kernel

theorem step39595 : Forces 15 137 16 [1,3,0,8,13,12,10,15,6,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step39596 : Forces 15 137 16 [1,3,0,8,13,12,10,0,6,11,15,9,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step37076 : Forces 15 137 15 [1,3,0,8,13,12,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39595⟩, True.intro⟩, True.intro⟩, step39596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32165 : Forces 15 137 14 [1,3,0,8,13,12,10,0,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37076
  decide +kernel

theorem step39597 : Forces 15 137 16 [1,3,0,8,0,12,10,13,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39598 : Forces 15 137 16 [1,3,15,8,0,12,10,13,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step39599 : Forces 15 137 16 [1,3,0,8,15,12,10,13,6,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step39600 : Forces 15 137 16 [1,3,0,8,0,12,10,13,6,11,15,9,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step37077 : Forces 15 137 15 [1,3,0,8,0,12,10,13,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39598⟩, True.intro⟩, step39599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32166 : Forces 15 137 14 [1,3,0,8,0,12,10,13,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37077
  decide +kernel

theorem step32167 : Forces 15 137 14 [1,3,0,8,0,12,10,0,6,11,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step23871 : Forces 15 137 13 [1,3,0,8,0,12,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32164⟩, True.intro⟩, step32165⟩, True.intro⟩, True.intro⟩, step32166⟩, True.intro⟩, True.intro⟩, step32167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32168 : Forces 15 137 14 [1,3,0,8,0,0,10,12,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step32169 : Forces 15 137 14 [1,3,13,8,0,0,10,12,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39601 : Forces 15 137 16 [1,3,0,8,13,0,10,12,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step39602 : Forces 15 137 16 [1,3,15,8,13,0,10,12,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step39603 : Forces 15 137 16 [1,3,0,8,13,15,10,12,6,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 9 28 ?_
  decide +kernel

theorem step39604 : Forces 15 137 16 [1,3,0,8,13,0,10,12,6,11,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step37078 : Forces 15 137 15 [1,3,0,8,13,0,10,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39602⟩, True.intro⟩, True.intro⟩, step39603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32170 : Forces 15 137 14 [1,3,0,8,13,0,10,12,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37078
  decide +kernel

theorem step39605 : Forces 15 137 16 [1,3,0,8,0,13,10,12,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39606 : Forces 15 137 16 [1,3,15,8,0,13,10,12,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step39607 : Forces 15 137 16 [1,3,0,8,15,13,10,12,6,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 9 28 ?_
  decide +kernel

theorem step39608 : Forces 15 137 16 [1,3,0,8,0,13,10,12,6,11,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step37079 : Forces 15 137 15 [1,3,0,8,0,13,10,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39606⟩, True.intro⟩, step39607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32171 : Forces 15 137 14 [1,3,0,8,0,13,10,12,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37079
  decide +kernel

theorem step32172 : Forces 15 137 14 [1,3,0,8,0,0,10,12,6,11,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step23872 : Forces 15 137 13 [1,3,0,8,0,0,10,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32169⟩, True.intro⟩, step32170⟩, step32171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23873 : Forces 15 137 13 [1,3,0,8,0,0,10,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13268 : Forces 15 137 12 [1,3,0,8,0,0,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step23868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23869⟩, True.intro⟩, step23870⟩, step23871⟩, True.intro⟩, step23872⟩, True.intro⟩, True.intro⟩, step23873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13269 : Forces 15 137 12 [1,3,0,8,0,0,10,0,6,0,11,9,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72925ca41c99e39482c518828c2),(4,p 0x2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step5774 : Forces 15 137 11 [1,3,0,8,0,0,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13264⟩, True.intro⟩, step13265⟩, step13266⟩, True.intro⟩, step13267⟩, True.intro⟩, step13268⟩, step13269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5775 : Forces 15 137 11 [1,3,0,8,0,0,0,10,6,0,0,9,5,2] [] Required := by
  refine collision 7 9 11 14 16 ?_
  decide +kernel

theorem step5776 : Forces 15 137 11 [1,3,0,8,0,0,0,0,6,10,0,9,5,2] [] Required := by
  refine collision 8 10 11 14 16 ?_
  decide +kernel

theorem step5777 : Forces 15 137 11 [1,3,0,8,0,0,0,0,6,0,10,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x74c524baa9a2394834518828c2),(1,p 0x5cb524aa689e314824418820c2)] ?_
  decide +kernel

theorem step2507 : Forces 15 137 10 [1,3,0,8,0,0,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step5770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5771⟩, True.intro⟩, step5772⟩, step5773⟩, step5774⟩, step5775⟩, True.intro⟩, step5776⟩, step5777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2508 : Forces 15 137 10 [1,3,0,0,8,0,0,0,6,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524baa990628f34518828c2),(2,p 0x75d5cb524aa688e628d24418820c2),(2,p 0x75754a5249a278c62891c318818c2)] ?_
  decide +kernel

end Pure15L137
