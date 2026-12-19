import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5834 : Forces 15 137 11 [1,3,0,0,8,0,0,0,6,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa990628f34518828c2),(2,p 0x1d5cb524aa688e628d24418820c2),(2,p 0x1754a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step5835 : Forces 15 137 11 [1,3,10,0,8,0,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step13410 : Forces 15 137 12 [1,3,0,10,8,0,0,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d54c8314398834518828c2),(2,p 0xeae5a92553447314318824418820c2),(2,p 0x5d529492689e318a1c318818c2)] ?_
  decide +kernel

theorem step13411 : Forces 15 137 12 [1,3,11,10,8,0,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step13412 : Forces 15 137 12 [1,3,0,10,8,11,0,0,6,0,0,9,5,2] [] Required := by
  refine priced 10003 [(217,p 0x75d39492ea94730939441c83c618830c2),(435,p 0x75d39492ea92730939441c834618830c2),(218,p 0x7592d492a992730739439c82c518828c2)] ?_
  decide +kernel

theorem step24078 : Forces 15 137 13 [1,3,0,10,8,0,11,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24079 : Forces 15 137 13 [1,3,12,10,8,0,11,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step24080 : Forces 15 137 13 [1,3,0,10,8,12,11,0,6,0,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9ca4972907128309414420834618830c2),(1,p 0x1d64b524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step24081 : Forces 15 137 13 [1,3,0,10,8,0,11,12,6,0,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step24082 : Forces 15 137 13 [1,3,0,10,8,0,11,0,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step24083 : Forces 15 137 13 [1,3,0,10,8,0,11,0,6,0,12,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d31492a520e4c831439882c518828c2),(278,p 0x192d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13413 : Forces 15 137 12 [1,3,0,10,8,0,11,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24079⟩, True.intro⟩, True.intro⟩, step24080⟩, True.intro⟩, step24081⟩, True.intro⟩, step24082⟩, step24083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24084 : Forces 15 137 13 [1,3,0,10,8,0,0,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step24085 : Forces 15 137 13 [1,3,12,10,8,0,0,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step24086 : Forces 15 137 13 [1,3,0,10,8,12,0,11,6,0,0,9,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca48b520a94730939441c834618830c2),(322,p 0x3ae9ca48b520a92730939441c834618830c2),(323,p 0x1d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step32350 : Forces 15 137 14 [1,3,0,10,8,0,12,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32351 : Forces 15 137 14 [1,3,13,10,8,0,12,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32352 : Forces 15 137 14 [1,3,0,10,8,13,12,11,6,0,0,9,5,2] [] Required := by
  refine priced 21 [(1,p 0x75d394918a40a51c528c34618830c2),(1,p 0x1d64b52452902c518828c2)] ?_
  decide +kernel

theorem step39652 : Forces 15 137 16 [1,3,0,10,8,0,12,11,6,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step39653 : Forces 15 137 16 [1,3,15,10,8,0,12,11,6,13,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step39654 : Forces 15 137 16 [1,3,0,10,8,15,12,11,6,13,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step39655 : Forces 15 137 16 [1,3,0,10,8,0,12,11,6,13,15,9,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step37127 : Forces 15 137 15 [1,3,0,10,8,0,12,11,6,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step39652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39653⟩, True.intro⟩, True.intro⟩, step39654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32353 : Forces 15 137 14 [1,3,0,10,8,0,12,11,6,13,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37127
  decide +kernel

theorem step32354 : Forces 15 137 14 [1,3,0,10,8,0,12,11,6,0,13,9,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step24087 : Forces 15 137 13 [1,3,0,10,8,0,12,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32351⟩, True.intro⟩, True.intro⟩, step32352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32353⟩, step32354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24088 : Forces 15 137 13 [1,3,0,10,8,0,0,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step24089 : Forces 15 137 13 [1,3,0,10,8,0,0,11,6,0,12,9,5,2] [] Required := by
  refine priced 5002 [(278,p 0x1d394918a4154c9314418834618830c2),(185,p 0x192d4914a41344731431882c518828c2)] ?_
  decide +kernel

theorem step13414 : Forces 15 137 12 [1,3,0,10,8,0,0,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24085⟩, True.intro⟩, True.intro⟩, step24086⟩, step24087⟩, True.intro⟩, True.intro⟩, step24088⟩, step24089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24090 : Forces 15 137 13 [1,3,0,10,8,0,0,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d54c8314398834518828c2),(2,p 0x74b5a85ad2553447314318824418820c2),(2,p 0x2d6b2689e318a1c318818c2)] ?_
  decide +kernel

theorem step24091 : Forces 15 137 13 [1,3,12,10,8,0,0,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step24092 : Forces 15 137 13 [1,3,0,10,8,12,0,0,6,11,0,9,5,2] [] Required := by
  refine priced 9997 [(127,p 0x3a72d439692ea94730939441c83c618830c2),(506,p 0x3a72d439692ea94730939441c834618830c2),(126,p 0x3a72d439692ea94730839439c834618830c2),(127,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step32355 : Forces 15 137 14 [1,3,0,10,8,0,12,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32356 : Forces 15 137 14 [1,3,13,10,8,0,12,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32357 : Forces 15 137 14 [1,3,0,10,8,13,12,0,6,11,0,9,5,2] [] Required := by
  refine priced 5001 [(345,p 0x1d396a1cb4972907148309414420834618830c2),(43,p 0x74e5a862d254a41c4a0c34618830c2),(86,p 0xb5ac4a1024318818c2)] ?_
  decide +kernel

theorem step39656 : Forces 15 137 16 [1,3,0,10,8,0,12,13,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step39657 : Forces 15 137 16 [1,3,15,10,8,0,12,13,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step39658 : Forces 15 137 16 [1,3,0,10,8,15,12,13,6,11,0,9,5,2] [] Required := by
  refine priced 9999 [(769,p 0xe9cb50e5a45ad034618830c2),(257,p 0x1c318818c2)] ?_
  decide +kernel

theorem step39659 : Forces 15 137 16 [1,3,0,10,8,0,12,13,6,11,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step37128 : Forces 15 137 15 [1,3,0,10,8,0,12,13,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39657⟩, True.intro⟩, True.intro⟩, step39658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32358 : Forces 15 137 14 [1,3,0,10,8,0,12,13,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37128
  decide +kernel

theorem step32359 : Forces 15 137 14 [1,3,0,10,8,0,12,0,6,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24093 : Forces 15 137 13 [1,3,0,10,8,0,12,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32356⟩, True.intro⟩, True.intro⟩, step32357⟩, True.intro⟩, step32358⟩, True.intro⟩, True.intro⟩, step32359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24094 : Forces 15 137 13 [1,3,0,10,8,0,0,12,6,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step24095 : Forces 15 137 13 [1,3,0,10,8,0,0,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d54c8314398834518828c2),(2,p 0x553447314318824418820c2),(2,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step13415 : Forces 15 137 12 [1,3,0,10,8,0,0,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step24090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24091⟩, True.intro⟩, True.intro⟩, step24092⟩, step24093⟩, step24094⟩, True.intro⟩, True.intro⟩, step24095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13416 : Forces 15 137 12 [1,3,0,10,8,0,0,0,6,0,11,9,5,2] [] Required := by
  refine priced 10002 [(167,p 0x3a72926554c9314418834618830c2),(666,p 0x3a62925d34c831439882c518828c2),(334,p 0x2e52924d33c7314318824418820c2)] ?_
  decide +kernel

theorem step5836 : Forces 15 137 11 [1,3,0,10,8,0,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13411⟩, True.intro⟩, True.intro⟩, step13412⟩, step13413⟩, step13414⟩, True.intro⟩, step13415⟩, step13416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5837 : Forces 15 137 11 [1,3,0,0,8,10,0,0,6,0,0,9,5,2] [] Required := by
  refine priced 9999 [(208,p 0xeba72925d528e612729134618830c2),(417,p 0xeba72925d524e612728f34618830c2),(104,p 0xeaa52924d31ce60e728b1c318818c2),(729,p 0x65529492688e730b1c318818c2)] ?_
  decide +kernel

theorem step13417 : Forces 15 137 12 [1,3,0,0,8,0,10,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13418 : Forces 15 137 12 [1,3,11,0,8,0,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step24096 : Forces 15 137 13 [1,3,0,11,8,0,10,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24097 : Forces 15 137 13 [1,3,12,11,8,0,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step24098 : Forces 15 137 13 [1,3,0,11,8,12,10,0,6,0,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9ca4972907128309414420834618830c2),(1,p 0x1d64b524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step32360 : Forces 15 137 14 [1,3,0,11,8,0,10,12,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32361 : Forces 15 137 14 [1,3,13,11,8,0,10,12,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32362 : Forces 15 137 14 [1,3,0,11,8,13,10,12,6,0,0,9,5,2] [] Required := by
  refine priced 10000 [(741,p 0x3ae98a48a520528e2c518828c2),(370,p 0x3ac96a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step32363 : Forces 15 137 14 [1,3,0,11,8,0,10,12,6,13,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step32364 : Forces 15 137 14 [1,3,0,11,8,0,10,12,6,0,13,9,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step24099 : Forces 15 137 13 [1,3,0,11,8,0,10,12,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32361⟩, True.intro⟩, True.intro⟩, step32362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32363⟩, step32364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32365 : Forces 15 137 14 [1,3,0,11,8,0,10,0,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32366 : Forces 15 137 14 [1,3,13,11,8,0,10,0,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32367 : Forces 15 137 14 [1,3,0,11,8,13,10,0,6,12,0,9,5,2] [] Required := by
  refine priced 5001 [(345,p 0x1d396a1cb4972907148309414420834618830c2),(43,p 0x74e5a862d254a41c4a0c34618830c2),(86,p 0xb5ac4a1024318818c2)] ?_
  decide +kernel

theorem step32368 : Forces 15 137 14 [1,3,0,11,8,0,10,13,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step32369 : Forces 15 137 14 [1,3,0,11,8,0,10,0,6,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24100 : Forces 15 137 13 [1,3,0,11,8,0,10,0,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step32365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32366⟩, True.intro⟩, True.intro⟩, step32367⟩, True.intro⟩, step32368⟩, True.intro⟩, True.intro⟩, step32369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24101 : Forces 15 137 13 [1,3,0,11,8,0,10,0,6,0,12,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d39492e520e4c9314398834518828c2),(1,p 0x172949264a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step13419 : Forces 15 137 12 [1,3,0,11,8,0,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24097⟩, True.intro⟩, True.intro⟩, step24098⟩, True.intro⟩, step24099⟩, True.intro⟩, step24100⟩, step24101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24102 : Forces 15 137 13 [1,3,0,0,8,11,10,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step24103 : Forces 15 137 13 [1,3,12,0,8,11,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step24104 : Forces 15 137 13 [1,3,0,12,8,11,10,0,6,0,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9ca4972907128309414420834618830c2),(1,p 0x1d64b524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step24105 : Forces 15 137 13 [1,3,0,0,8,11,10,12,6,0,0,9,5,2] [] Required := by
  refine priced 10002 [(513,p 0x1d74e5245a90294714a31134618830c2),(256,p 0x3ab94a48b1c318818c2),(1026,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step24106 : Forces 15 137 13 [1,3,0,0,8,11,10,0,6,12,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step24107 : Forces 15 137 13 [1,3,0,0,8,11,10,0,6,0,12,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step13420 : Forces 15 137 12 [1,3,0,0,8,11,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24103⟩, step24104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24105⟩, True.intro⟩, step24106⟩, step24107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24108 : Forces 15 137 13 [1,3,0,0,8,0,10,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c990628f34518828c2),(2,p 0x3ab96a48a52088e628d24418820c2),(2,p 0x1754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step24109 : Forces 15 137 13 [1,3,12,0,8,0,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32370 : Forces 15 137 14 [1,3,0,12,8,0,10,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32371 : Forces 15 137 14 [1,3,13,12,8,0,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32372 : Forces 15 137 14 [1,3,0,12,8,13,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step32373 : Forces 15 137 14 [1,3,0,12,8,0,10,11,6,13,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50d5a45ad04c931439882c518828c2),(740,p 0x2d6b1e318a1c318818c2),(371,p 0xb5ac318c1c318818c2)] ?_
  decide +kernel

theorem step32374 : Forces 15 137 14 [1,3,0,12,8,0,10,11,6,0,13,9,5,2] [] Required := by
  refine collision 6 9 10 13 27 ?_
  decide +kernel

theorem step24110 : Forces 15 137 13 [1,3,0,12,8,0,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32371⟩, True.intro⟩, True.intro⟩, step32372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32373⟩, step32374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24111 : Forces 15 137 13 [1,3,0,0,8,12,10,11,6,0,0,9,5,2] [] Required := by
  refine priced 10002 [(513,p 0x1d74e5245a90294714a31134618830c2),(256,p 0x3ab94a48b1c318818c2),(1026,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step24112 : Forces 15 137 13 [1,3,0,0,8,0,10,11,6,12,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48b5a0a92628f2c518828c2),(666,p 0xb5ac78c628b1c318818c2),(667,p 0x2d6b0c630b1c318818c2)] ?_
  decide +kernel

theorem step24113 : Forces 15 137 13 [1,3,0,0,8,0,10,11,6,0,12,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step13421 : Forces 15 137 12 [1,3,0,0,8,0,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step24108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24109⟩, step24110⟩, True.intro⟩, step24111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24112⟩, step24113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24114 : Forces 15 137 13 [1,3,0,0,8,0,10,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24115 : Forces 15 137 13 [1,3,12,0,8,0,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step32375 : Forces 15 137 14 [1,3,0,12,8,0,10,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32376 : Forces 15 137 14 [1,3,13,12,8,0,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step32377 : Forces 15 137 14 [1,3,0,12,8,13,10,0,6,11,0,9,5,2] [] Required := by
  refine priced 5001 [(345,p 0x1d396a1cb4972907148309414420834618830c2),(43,p 0x74e5a862d254a41c4a0c34618830c2),(86,p 0xb5ac4a1024318818c2)] ?_
  decide +kernel

theorem step39660 : Forces 15 137 16 [1,3,0,12,8,0,10,13,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step39661 : Forces 15 137 16 [1,3,15,12,8,0,10,13,6,11,0,9,5,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step39662 : Forces 15 137 16 [1,3,0,12,8,15,10,13,6,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step39663 : Forces 15 137 16 [1,3,0,12,8,0,10,13,6,11,15,9,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step37129 : Forces 15 137 15 [1,3,0,12,8,0,10,13,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39661⟩, True.intro⟩, True.intro⟩, step39662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32378 : Forces 15 137 14 [1,3,0,12,8,0,10,13,6,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step37129
  decide +kernel

theorem step32379 : Forces 15 137 14 [1,3,0,12,8,0,10,0,6,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24116 : Forces 15 137 13 [1,3,0,12,8,0,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step32375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32376⟩, True.intro⟩, True.intro⟩, step32377⟩, True.intro⟩, step32378⟩, True.intro⟩, True.intro⟩, step32379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24117 : Forces 15 137 13 [1,3,0,0,8,12,10,0,6,11,0,9,5,2] [] Required := by
  refine priced 9998 [(288,p 0x3a72d439692e520e290612828f34618830c2),(144,p 0x3a72d439692e520e250612828f34618830c2),(287,p 0x3a72d439692e520e250612828f34518828c2),(576,p 0xb5ac990838b1c318818c2),(72,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step24118 : Forces 15 137 13 [1,3,0,0,8,0,10,12,6,11,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48b5a0a92628f2c518828c2),(666,p 0xb5ac78c628b1c318818c2),(667,p 0x2d6b0c630b1c318818c2)] ?_
  decide +kernel

theorem step24119 : Forces 15 137 13 [1,3,0,0,8,0,10,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13422 : Forces 15 137 12 [1,3,0,0,8,0,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step24114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24115⟩, step24116⟩, True.intro⟩, step24117⟩, True.intro⟩, step24118⟩, True.intro⟩, True.intro⟩, step24119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13423 : Forces 15 137 12 [1,3,0,0,8,0,10,0,6,0,11,9,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3a6a925ca41c992628f2c518828c2),(527,p 0x2e5a924c941c78e628d24418820c2),(526,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step5838 : Forces 15 137 11 [1,3,0,0,8,0,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13418⟩, step13419⟩, True.intro⟩, step13420⟩, True.intro⟩, step13421⟩, True.intro⟩, step13422⟩, step13423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5839 : Forces 15 137 11 [1,3,0,0,8,0,0,10,6,0,0,9,5,2] [] Required := by
  refine collision 7 9 11 14 16 ?_
  decide +kernel

theorem step5840 : Forces 15 137 11 [1,3,0,0,8,0,0,0,6,10,0,9,5,2] [] Required := by
  refine collision 8 10 11 14 16 ?_
  decide +kernel

theorem step5841 : Forces 15 137 11 [1,3,0,0,8,0,0,0,6,0,10,9,5,2] [] Required := by
  refine priced 10002 [(192,p 0x74e524baa992628f34618830c2),(193,p 0x74e524baa990628f2c518828c2),(769,p 0x5cb524aa688e628d24418820c2),(192,p 0x5ca5249a678c628b24318818c2),(192,p 0x5ca5249a278c628b1c318818c2)] ?_
  decide +kernel

theorem step2516 : Forces 15 137 10 [1,3,0,0,8,0,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step5834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5835⟩, step5836⟩, True.intro⟩, step5837⟩, step5838⟩, step5839⟩, True.intro⟩, step5840⟩, step5841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2517 : Forces 15 137 10 [1,3,0,0,0,8,0,0,6,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524baa49cc44f34518828c2),(2,p 0x75d5cb524aa641cc3cd24418820c2),(2,p 0x75754a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5842 : Forces 15 137 11 [1,3,9,0,0,8,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d524e62278c41852082902),(2,p 0x3aeae5a9255320e61e68841842082102),(2,p 0x3abaa52924d11ce61a2108)] ?_
  decide +kernel

theorem step5843 : Forces 15 137 11 [1,3,9,10,0,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3aeae5a9255320e61e3148),(1667,p 0x3abae52924cf1ce61a2948),(833,p 0xb94a5113c7398294a)] ?_
  decide +kernel

theorem step5844 : Forces 15 137 11 [1,3,9,0,10,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(139,p 0x1d75d39492ea92730939478c41862083102),(417,p 0x1d75d31492ea92730939478c41862083102),(277,p 0x1d7572d492a990730739468a41852082902),(278,p 0xeaea94a4933c73982108),(1667,p 0x657294a2239ce)] ?_
  decide +kernel

theorem step13424 : Forces 15 137 12 [1,3,9,0,0,8,10,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e25062278c41852082902),(2,p 0x1d7572d492a4a0e21061e68841842082102),(2,p 0xeaea94a49321071a2108)] ?_
  decide +kernel

theorem step13425 : Forces 15 137 12 [1,3,9,11,0,8,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0xebab96a495250710830f18a40a51852882942),(1667,p 0x3abaa52924c841c314a),(2500,p 0x2e5294)] ?_
  decide +kernel

theorem step13426 : Forces 15 137 12 [1,3,9,0,11,8,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0xebae98a497290712830941478c41862083102),(715,p 0xeaea94a4894202108),(714,p 0x195ca5284210),(714,p 0x5ad6)] ?_
  decide +kernel

theorem step13427 : Forces 15 137 12 [1,3,9,0,0,8,10,11,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x3aeae5a9229481e68841842082102),(476,p 0x1d5d529491a2108),(952,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step13428 : Forces 15 137 12 [1,3,9,0,0,8,10,0,6,11,0,0,5,2] [] Required := by
  refine priced 9998 [(588,p 0xeba72d439692e5a0e29062678c41862083102),(294,p 0x3ab96b51321071a48841842082102),(294,p 0x365ad62508162108),(589,p 0x365ad62108162108),(294,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step37130 : Forces 15 137 15 [1,3,9,0,0,8,10,0,6,0,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step37131 : Forces 15 137 15 [1,3,9,14,0,8,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x74e62ce9ca49729071483131ca40e51872883942),(1191,p 0xe9cc5972d492a4a0e21061e3148)] ?_
  decide +kernel

theorem step39664 : Forces 15 137 16 [1,3,9,0,14,8,10,0,6,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39665 : Forces 15 137 16 [1,3,9,15,14,8,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3a731674e524b94838a4184a0a),(1191,p 0x1d398b2e5a9254941c420c)] ?_
  decide +kernel

theorem step39666 : Forces 15 137 16 [1,3,9,0,14,8,10,15,6,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x74e62cb96a48a52068841842082102)] ?_
  decide +kernel

theorem step39667 : Forces 15 137 16 [1,3,9,0,14,8,10,0,6,15,11,0,5,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step39668 : Forces 15 137 16 [1,3,9,0,14,8,10,0,6,0,11,15,5,2] [] Required := by
  refine collision 4 6 11 14 22 ?_
  decide +kernel

theorem step37132 : Forces 15 137 15 [1,3,9,0,14,8,10,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step39664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39666⟩, True.intro⟩, step39667⟩, True.intro⟩, step39668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37133 : Forces 15 137 15 [1,3,9,0,0,8,10,14,6,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b2e5a9229481e68841842082102)] ?_
  decide +kernel

theorem step39669 : Forces 15 137 16 [1,3,9,0,0,8,10,0,6,14,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e25062278c41852082902),(2,p 0x1d398b2a4a0e21061e68841842082102),(2,p 0x1cc61321071a2108)] ?_
  decide +kernel

theorem step39670 : Forces 15 137 16 [1,3,9,15,0,8,10,0,6,14,11,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x3a7316398a1cc4972d071483131ca40e51862883142),(416,p 0x1d398b2a4a0e21061e3148),(417,p 0x1d398b264a0e21061e2948)] ?_
  decide +kernel

theorem step41357 : Forces 15 137 17 [1,3,9,0,15,8,10,0,6,14,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41358 : Forces 15 137 17 [1,3,9,16,15,8,10,0,6,14,11,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step41359 : Forces 15 137 17 [1,3,9,0,15,8,10,16,6,14,11,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d398b1cc50e62478e41862083102),(334,p 0x74e62c68841842082102),(666,p 0x74e62c58841842082102)] ?_
  decide +kernel

theorem step41360 : Forces 15 137 17 [1,3,9,0,15,8,10,0,6,14,11,16,5,2] [] Required := by
  refine collision 4 6 11 14 23 ?_
  decide +kernel

theorem step39671 : Forces 15 137 16 [1,3,9,0,15,8,10,0,6,14,11,0,5,2] [] Required := by
  refine splitGap ?_ step41357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39672 : Forces 15 137 16 [1,3,9,0,0,8,10,15,6,14,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step39673 : Forces 15 137 16 [1,3,9,0,0,8,10,0,6,14,11,15,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step37134 : Forces 15 137 15 [1,3,9,0,0,8,10,0,6,14,11,0,5,2] [] Required := by
  refine splitGap ?_ step39669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39670⟩, step39671⟩, True.intro⟩, True.intro⟩, step39672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37135 : Forces 15 137 15 [1,3,9,0,0,8,10,0,6,0,11,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x172d49264a0e21061e58841842082102),(1,p 0xa528294a)] ?_
  decide +kernel

theorem step32380 : Forces 15 137 14 [1,3,9,0,0,8,10,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step37130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37131⟩, step37132⟩, True.intro⟩, True.intro⟩, step37133⟩, True.intro⟩, step37134⟩, True.intro⟩, step37135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24120 : Forces 15 137 13 [1,3,9,0,0,8,10,0,6,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step32380
  decide +kernel

theorem step13429 : Forces 15 137 12 [1,3,9,0,0,8,10,0,6,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step24120
  decide +kernel

theorem step13430 : Forces 15 137 12 [1,3,9,0,0,8,10,0,6,0,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step5845 : Forces 15 137 11 [1,3,9,0,0,8,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13425⟩, step13426⟩, True.intro⟩, True.intro⟩, step13427⟩, True.intro⟩, step13428⟩, step13429⟩, step13430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5846 : Forces 15 137 11 [1,3,9,0,0,8,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xcae52941ce7162108)] ?_
  decide +kernel

theorem step5847 : Forces 15 137 11 [1,3,9,0,0,8,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 10000 [(303,p 0x1d74e5a872d25d728e62678c41862083102),(303,p 0x1d74e5a872d25d528e62278c41862083102),(152,p 0xeae5ad44d11ce61a48841842082102),(757,p 0x3ab96b5134473986922106)] ?_
  decide +kernel

theorem step13431 : Forces 15 137 12 [1,3,9,0,0,8,0,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e62278c41852082902),(2,p 0x1d398b2e5a9255320e61e68841842082102),(2,p 0x398c2a52924d11ce61a2108)] ?_
  decide +kernel

theorem step13432 : Forces 15 137 12 [1,3,9,11,0,8,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xe9cc59d31492ea92730f18a40c51862883142),(1,p 0xe9cc5992d492e992730f18a40c51852882942),(2,p 0x1d398b2e5a9255320e61e3148),(1,p 0x1d318b2e5a925511ce61a2948)] ?_
  decide +kernel

theorem step13433 : Forces 15 137 12 [1,3,9,0,11,8,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0xe9cc59d39492ea92730939478c41862083102),(769,p 0x318c2239ce),(770,p 0x2239ce)] ?_
  decide +kernel

theorem step37136 : Forces 15 137 15 [1,3,9,0,0,8,11,0,6,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step37137 : Forces 15 137 15 [1,3,9,14,0,8,11,0,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x74e62ce9ca49729071483131ca40e51872883942),(1191,p 0xe9cc5972d492a4a0e21061e3148)] ?_
  decide +kernel

theorem step39674 : Forces 15 137 16 [1,3,9,0,14,8,11,0,6,0,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39675 : Forces 15 137 16 [1,3,9,15,14,8,11,0,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3a731674e524b94838a4184a0a),(1191,p 0x1d398b2e5a9254941c420c)] ?_
  decide +kernel

theorem step39676 : Forces 15 137 16 [1,3,9,0,14,8,11,15,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x74e62cb96a48a52068a41842082102),(834,p 0x74e62cb96a48a52058841842082102)] ?_
  decide +kernel

theorem step41361 : Forces 15 137 17 [1,3,9,0,14,8,11,0,6,15,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41362 : Forces 15 137 17 [1,3,9,16,14,8,11,0,6,15,10,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step41363 : Forces 15 137 17 [1,3,9,0,14,8,11,16,6,15,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step41364 : Forces 15 137 17 [1,3,9,0,14,8,11,0,6,15,10,16,5,2] [] Required := by
  refine collision 8 10 11 13 21 ?_
  decide +kernel

theorem step39677 : Forces 15 137 16 [1,3,9,0,14,8,11,0,6,15,10,0,5,2] [] Required := by
  refine splitGap ?_ step41361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39678 : Forces 15 137 16 [1,3,9,0,14,8,11,0,6,0,10,15,5,2] [] Required := by
  refine collision 4 6 11 14 22 ?_
  decide +kernel

theorem step37138 : Forces 15 137 15 [1,3,9,0,14,8,11,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step39674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39676⟩, True.intro⟩, step39677⟩, True.intro⟩, step39678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37139 : Forces 15 137 15 [1,3,9,0,0,8,11,14,6,0,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b2e5a9229481e68841842082102)] ?_
  decide +kernel

theorem step39679 : Forces 15 137 16 [1,3,9,0,0,8,11,0,6,14,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e25062278c41852082902),(2,p 0x1d398b2a4a0e21061e68841842082102),(2,p 0x1cc61321071a2108)] ?_
  decide +kernel

theorem step39680 : Forces 15 137 16 [1,3,9,15,0,8,11,0,6,14,10,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step41365 : Forces 15 137 17 [1,3,9,0,15,8,11,0,6,14,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41366 : Forces 15 137 17 [1,3,9,16,15,8,11,0,6,14,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e624b96838a4184a0a)] ?_
  decide +kernel

theorem step41367 : Forces 15 137 17 [1,3,9,0,15,8,11,16,6,14,10,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d398b1cc50e62478e41862083102),(334,p 0x74e62c68841842082102),(666,p 0x74e62c58841842082102)] ?_
  decide +kernel

theorem step41368 : Forces 15 137 17 [1,3,9,0,15,8,11,0,6,14,10,16,5,2] [] Required := by
  refine collision 4 6 11 14 23 ?_
  decide +kernel

theorem step39681 : Forces 15 137 16 [1,3,9,0,15,8,11,0,6,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step41365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39682 : Forces 15 137 16 [1,3,9,0,0,8,11,15,6,14,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b1e58841842082102)] ?_
  decide +kernel

theorem step39683 : Forces 15 137 16 [1,3,9,0,0,8,11,0,6,14,10,15,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step37140 : Forces 15 137 15 [1,3,9,0,0,8,11,0,6,14,10,0,5,2] [] Required := by
  refine splitGap ?_ step39679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39680⟩, step39681⟩, True.intro⟩, True.intro⟩, step39682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37141 : Forces 15 137 15 [1,3,9,0,0,8,11,0,6,0,10,14,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step32381 : Forces 15 137 14 [1,3,9,0,0,8,11,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step37136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37137⟩, step37138⟩, True.intro⟩, True.intro⟩, step37139⟩, True.intro⟩, step37140⟩, True.intro⟩, step37141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24121 : Forces 15 137 13 [1,3,9,0,0,8,11,0,6,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step32381
  decide +kernel

theorem step13434 : Forces 15 137 12 [1,3,9,0,0,8,11,0,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step24121
  decide +kernel

theorem step13435 : Forces 15 137 12 [1,3,9,0,0,8,0,11,6,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052941ce7162108)] ?_
  decide +kernel

theorem step13436 : Forces 15 137 12 [1,3,9,0,0,8,0,0,6,11,10,0,5,2] [] Required := by
  refine priced 10002 [(526,p 0xe9cc58e62873125d728e62678c41862083102),(176,p 0xe9cc58e62873125d524e61e68c41852082902),(263,p 0x3a731655320e61e58841842082102)] ?_
  decide +kernel

theorem step13437 : Forces 15 137 12 [1,3,9,0,0,8,0,0,6,0,10,11,5,2] [] Required := by
  refine priced 10000 [(1739,p 0x2e5a924d11ce61e58841842082102),(435,p 0x2e52924d11ce61a2108),(435,p 0x2a52924d11ce61a2108),(434,p 0xa94a4931ce71a2108)] ?_
  decide +kernel

theorem step5848 : Forces 15 137 11 [1,3,9,0,0,8,0,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step13431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13432⟩, step13433⟩, True.intro⟩, step13434⟩, step13435⟩, True.intro⟩, step13436⟩, True.intro⟩, step13437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5849 : Forces 15 137 11 [1,3,9,0,0,8,0,0,6,0,0,10,5,2] [] Required := by
  refine priced 5002 [(213,p 0xeba72925d524e62278c41862083102),(319,p 0xeae5a9255320e61e68841842082102),(319,p 0xbaa52924d11ce61a2108)] ?_
  decide +kernel

theorem step2518 : Forces 15 137 10 [1,3,9,0,0,8,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5843⟩, step5844⟩, True.intro⟩, step5845⟩, step5846⟩, True.intro⟩, step5847⟩, step5848⟩, step5849⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
