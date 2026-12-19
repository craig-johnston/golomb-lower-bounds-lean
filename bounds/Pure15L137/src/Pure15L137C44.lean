import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4085 : Forces 15 137 11 [1,3,0,9,0,0,0,0,5,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa9a2394834518828c2),(2,p 0x1d5cb524aa689e314824418820c2),(2,p 0x5d529492689e314a1c318818c2)] ?_
  decide +kernel

theorem step4086 : Forces 15 137 11 [1,3,10,9,0,0,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step9097 : Forces 15 137 12 [1,3,0,9,10,0,0,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d54c8314398834518828c2),(2,p 0xeae5a92553447314318824418820c2),(2,p 0x5d529492689e318a1c318818c2)] ?_
  decide +kernel

theorem step9098 : Forces 15 137 12 [1,3,11,9,10,0,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step9099 : Forces 15 137 12 [1,3,0,9,10,11,0,0,5,0,0,7,6,2] [] Required := by
  refine priced 10000 [(192,p 0x75d394932a94730939449c83c618830c2),(193,p 0x75d394932a92730939441c834618830c2),(192,p 0x75d39492ea92730939441c834618830c2),(288,p 0x7592d492a992730739439c82c518828c2),(97,p 0x1754a52499e39cc1c318818c2)] ?_
  decide +kernel

theorem step17983 : Forces 15 137 13 [1,3,0,9,10,0,11,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step17984 : Forces 15 137 13 [1,3,12,9,10,0,11,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17985 : Forces 15 137 13 [1,3,0,9,10,12,11,0,5,0,0,7,6,2] [] Required := by
  refine priced 10001 [(667,p 0x3ae9ca4972907128309414420834618830c2),(166,p 0xeb25a9254941c4a0c2c518828c2),(167,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step35425 : Forces 15 137 15 [1,3,0,9,10,0,11,12,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step35426 : Forces 15 137 15 [1,3,14,9,10,0,11,12,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step40458 : Forces 15 137 17 [1,3,0,9,10,14,11,12,5,0,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step40459 : Forces 15 137 17 [1,3,16,9,10,14,11,12,5,0,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step40460 : Forces 15 137 17 [1,3,0,9,10,14,11,12,5,16,0,7,6,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step40461 : Forces 15 137 17 [1,3,0,9,10,14,11,12,5,0,16,7,6,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step38543 : Forces 15 137 16 [1,3,0,9,10,14,11,12,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step40458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40460⟩, step40461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35427 : Forces 15 137 15 [1,3,0,9,10,14,11,12,5,0,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38543
  decide +kernel

theorem step35428 : Forces 15 137 15 [1,3,0,9,10,0,11,12,5,14,0,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35429 : Forces 15 137 15 [1,3,0,9,10,0,11,12,5,0,14,7,6,2] [] Required := by
  refine priced 10002 [(476,p 0xe98a48b520528e4c831439882c518828c2),(953,p 0x5cb5245290447314318824418820c2)] ?_
  decide +kernel

theorem step28803 : Forces 15 137 14 [1,3,0,9,10,0,11,12,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35426⟩, True.intro⟩, True.intro⟩, step35427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35428⟩, step35429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17986 : Forces 15 137 13 [1,3,0,9,10,0,11,12,5,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28803
  decide +kernel

theorem step17987 : Forces 15 137 13 [1,3,0,9,10,0,11,0,5,12,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step17988 : Forces 15 137 13 [1,3,0,9,10,0,11,0,5,0,12,7,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step9100 : Forces 15 137 12 [1,3,0,9,10,0,11,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step17983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17984⟩, True.intro⟩, True.intro⟩, step17985⟩, True.intro⟩, step17986⟩, True.intro⟩, step17987⟩, step17988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17989 : Forces 15 137 13 [1,3,0,9,10,0,0,11,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step17990 : Forces 15 137 13 [1,3,12,9,10,0,0,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17991 : Forces 15 137 13 [1,3,0,9,10,12,0,11,5,0,0,7,6,2] [] Required := by
  refine priced 99 [(3,p 0x3ae9ca48c520a94730939449c834618830c2),(2,p 0x3ae9ca48c520a92730939441c834618830c2),(4,p 0x3ac96a48a520992730739439c82c518828c2),(1,p 0x1754a52439ce1c318818c2)] ?_
  decide +kernel

theorem step35430 : Forces 15 137 15 [1,3,0,9,10,0,12,11,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step35431 : Forces 15 137 15 [1,3,14,9,10,0,12,11,5,0,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step42061 : Forces 15 137 18 [1,3,0,9,10,14,12,11,5,0,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step42062 : Forces 15 137 18 [1,3,17,9,10,14,12,11,5,0,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step42063 : Forces 15 137 18 [1,3,0,9,10,14,12,11,5,17,0,7,6,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step42064 : Forces 15 137 18 [1,3,0,9,10,14,12,11,5,0,17,7,6,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step40462 : Forces 15 137 17 [1,3,0,9,10,14,12,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step42061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42063⟩, step42064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38544 : Forces 15 137 16 [1,3,0,9,10,14,12,11,5,0,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step40462
  decide +kernel

theorem step35432 : Forces 15 137 15 [1,3,0,9,10,14,12,11,5,0,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38544
  decide +kernel

theorem step35433 : Forces 15 137 15 [1,3,0,9,10,0,12,11,5,14,0,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35434 : Forces 15 137 15 [1,3,0,9,10,0,12,11,5,0,14,7,6,2] [] Required := by
  refine priced 10002 [(476,p 0xe98a48b520528e4c831439882c518828c2),(953,p 0x5cb5245290447314318824418820c2)] ?_
  decide +kernel

theorem step28804 : Forces 15 137 14 [1,3,0,9,10,0,12,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35431⟩, True.intro⟩, True.intro⟩, step35432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35433⟩, step35434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17992 : Forces 15 137 13 [1,3,0,9,10,0,12,11,5,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28804
  decide +kernel

theorem step17993 : Forces 15 137 13 [1,3,0,9,10,0,0,11,5,12,0,7,6,2] [] Required := by
  refine priced 9996 [(256,p 0x3a72d4396918b415549314418834618830c2),(513,p 0x3a72d4316916b4154c831439882c518828c2),(769,p 0xb5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step17994 : Forces 15 137 13 [1,3,0,9,10,0,0,11,5,0,12,7,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step9101 : Forces 15 137 12 [1,3,0,9,10,0,0,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step17989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17990⟩, True.intro⟩, True.intro⟩, step17991⟩, step17992⟩, True.intro⟩, True.intro⟩, step17993⟩, step17994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9102 : Forces 15 137 12 [1,3,0,9,10,0,0,0,5,11,0,7,6,2] [] Required := by
  refine priced 9997 [(254,p 0x74e5a872d25d5549314398834618830c2),(85,p 0x74e5a872d25d54c8314398834518828c2),(508,p 0x74e5a862d25554c731439882c518828c2),(509,p 0xb5ac99e318c1c318818c2),(1017,p 0x89e318c)] ?_
  decide +kernel

theorem step9103 : Forces 15 137 12 [1,3,0,9,10,0,0,0,5,0,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x3a62925d54c8314398834518828c2),(2,p 0x2e5a92553447314318824418820c2),(2,p 0x1529492689e318a1c318818c2)] ?_
  decide +kernel

theorem step4087 : Forces 15 137 11 [1,3,0,9,10,0,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step9097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9098⟩, True.intro⟩, True.intro⟩, step9099⟩, step9100⟩, step9101⟩, True.intro⟩, step9102⟩, step9103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9104 : Forces 15 137 12 [1,3,0,9,0,10,0,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step9105 : Forces 15 137 12 [1,3,11,9,0,10,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step9106 : Forces 15 137 12 [1,3,0,9,11,10,0,0,5,0,0,7,6,2] [] Required := by
  refine priced 10000 [(192,p 0x75d394932a94730939449c83c618830c2),(193,p 0x75d394932a92730939441c834618830c2),(192,p 0x75d39492ea92730939441c834618830c2),(288,p 0x7592d492a992730739439c82c518828c2),(97,p 0x1754a52499e39cc1c318818c2)] ?_
  decide +kernel

theorem step17995 : Forces 15 137 13 [1,3,0,9,0,10,11,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17996 : Forces 15 137 13 [1,3,12,9,0,10,11,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17997 : Forces 15 137 13 [1,3,0,9,12,10,11,0,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step17998 : Forces 15 137 13 [1,3,0,9,0,10,11,12,5,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step35435 : Forces 15 137 15 [1,3,0,9,0,10,11,0,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35436 : Forces 15 137 15 [1,3,14,9,0,10,11,0,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step35437 : Forces 15 137 15 [1,3,0,9,14,10,11,0,5,12,0,7,6,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step40463 : Forces 15 137 17 [1,3,0,9,0,10,11,14,5,12,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40464 : Forces 15 137 17 [1,3,16,9,0,10,11,14,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step40465 : Forces 15 137 17 [1,3,0,9,16,10,11,14,5,12,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step40466 : Forces 15 137 17 [1,3,0,9,0,10,11,14,5,12,16,7,6,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step38545 : Forces 15 137 16 [1,3,0,9,0,10,11,14,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step40463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40464⟩, True.intro⟩, step40465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35438 : Forces 15 137 15 [1,3,0,9,0,10,11,14,5,12,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38545
  decide +kernel

theorem step35439 : Forces 15 137 15 [1,3,0,9,0,10,11,0,5,12,14,7,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step28805 : Forces 15 137 14 [1,3,0,9,0,10,11,0,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step35435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35436⟩, True.intro⟩, step35437⟩, True.intro⟩, True.intro⟩, step35438⟩, True.intro⟩, True.intro⟩, step35439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17999 : Forces 15 137 13 [1,3,0,9,0,10,11,0,5,12,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28805
  decide +kernel

theorem step18000 : Forces 15 137 13 [1,3,0,9,0,10,11,0,5,0,12,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x1d31492a520e25061e39482c418820c2),(1,p 0x192d492a4a0e21061e314824418820c2),(1,p 0x172d492a4a0e21061e314824418820c2),(1,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9107 : Forces 15 137 12 [1,3,0,9,0,10,11,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step17995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17996⟩, True.intro⟩, step17997⟩, True.intro⟩, True.intro⟩, step17998⟩, True.intro⟩, step17999⟩, step18000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9108 : Forces 15 137 12 [1,3,0,9,0,10,0,11,5,0,0,7,6,2] [] Required := by
  refine priced 10004 [(417,p 0x75d394918a41528e626414834618830c2),(833,p 0x757294914a41320e61a314824418820c2),(417,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step9109 : Forces 15 137 12 [1,3,0,9,0,10,0,0,5,11,0,7,6,2] [] Required := by
  refine priced 10004 [(244,p 0x74e5a872d25d528e626394834618830c2),(488,p 0x74e5a872d25d528e622394834518828c2),(488,p 0x16b5933c7398294a1c318818c2),(731,p 0x88e738529418c6)] ?_
  decide +kernel

theorem step9110 : Forces 15 137 12 [1,3,0,9,0,10,0,0,5,0,11,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x3a62925d524e622394834518828c2),(1,p 0x2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step4088 : Forces 15 137 11 [1,3,0,9,0,10,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step9104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9105⟩, True.intro⟩, step9106⟩, True.intro⟩, step9107⟩, step9108⟩, True.intro⟩, step9109⟩, step9110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9111 : Forces 15 137 12 [1,3,0,9,0,0,10,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9112 : Forces 15 137 12 [1,3,11,9,0,0,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step18001 : Forces 15 137 13 [1,3,0,9,11,0,10,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step18002 : Forces 15 137 13 [1,3,12,9,11,0,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35440 : Forces 15 137 15 [1,3,0,9,11,12,10,0,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step35441 : Forces 15 137 15 [1,3,14,9,11,12,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step40467 : Forces 15 137 17 [1,3,0,9,11,12,10,14,5,0,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step40468 : Forces 15 137 17 [1,3,16,9,11,12,10,14,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step40469 : Forces 15 137 17 [1,3,0,9,11,12,10,14,5,16,0,7,6,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a45ad034618830c2),(370,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step40470 : Forces 15 137 17 [1,3,0,9,11,12,10,14,5,0,16,7,6,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step38546 : Forces 15 137 16 [1,3,0,9,11,12,10,14,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step40467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40469⟩, step40470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35442 : Forces 15 137 15 [1,3,0,9,11,12,10,14,5,0,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38546
  decide +kernel

theorem step35443 : Forces 15 137 15 [1,3,0,9,11,12,10,0,5,14,0,7,6,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step35444 : Forces 15 137 15 [1,3,0,9,11,12,10,0,5,0,14,7,6,2] [] Required := by
  refine priced 33 [(3,p 0x74c524a948389418420a2c518828c2),(1,p 0x2e52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step28806 : Forces 15 137 14 [1,3,0,9,11,12,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35442⟩, True.intro⟩, step35443⟩, step35444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18003 : Forces 15 137 13 [1,3,0,9,11,12,10,0,5,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28806
  decide +kernel

theorem step35445 : Forces 15 137 15 [1,3,0,9,11,0,10,12,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step35446 : Forces 15 137 15 [1,3,14,9,11,0,10,12,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step40471 : Forces 15 137 17 [1,3,0,9,11,14,10,12,5,0,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step40472 : Forces 15 137 17 [1,3,16,9,11,14,10,12,5,0,0,7,6,2] [] Required := by
  refine collision 2 5 5 8 36 ?_
  decide +kernel

theorem step42459 : Forces 15 137 19 [1,3,0,9,11,14,10,12,5,16,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42460 : Forces 15 137 19 [1,3,18,9,11,14,10,12,5,16,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step42461 : Forces 15 137 19 [1,3,0,9,11,14,10,12,5,16,18,7,6,2] [] Required := by
  refine collision 7 10 10 14 33 ?_
  decide +kernel

theorem step42065 : Forces 15 137 18 [1,3,0,9,11,14,10,12,5,16,0,7,6,2] [] Required := by
  refine splitGap ?_ step42459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40473 : Forces 15 137 17 [1,3,0,9,11,14,10,12,5,16,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step42065
  decide +kernel

theorem step40474 : Forces 15 137 17 [1,3,0,9,11,14,10,12,5,0,16,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0xe98a48a520528e2c518828c2),(417,p 0x5ca524529024418820c2)] ?_
  decide +kernel

theorem step38547 : Forces 15 137 16 [1,3,0,9,11,14,10,12,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step40471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40473⟩, step40474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35447 : Forces 15 137 15 [1,3,0,9,11,14,10,12,5,0,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38547
  decide +kernel

theorem step35448 : Forces 15 137 15 [1,3,0,9,11,0,10,12,5,14,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a862d24c831439882c518828c2),(477,p 0xb5ac318c1c318818c2),(952,p 0x318c)] ?_
  decide +kernel

theorem step35449 : Forces 15 137 15 [1,3,0,9,11,0,10,12,5,0,14,7,6,2] [] Required := by
  refine collision 6 9 10 13 27 ?_
  decide +kernel

theorem step28807 : Forces 15 137 14 [1,3,0,9,11,0,10,12,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35446⟩, True.intro⟩, True.intro⟩, step35447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35448⟩, step35449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18004 : Forces 15 137 13 [1,3,0,9,11,0,10,12,5,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28807
  decide +kernel

theorem step18005 : Forces 15 137 13 [1,3,0,9,11,0,10,0,5,12,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step18006 : Forces 15 137 13 [1,3,0,9,11,0,10,0,5,0,12,7,6,2] [] Required := by
  refine priced 10002 [(294,p 0x1d39492e520e4c831439882c518828c2),(294,p 0x192d492a4a0e44731431882c418820c2),(883,p 0x172d492a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step9113 : Forces 15 137 12 [1,3,0,9,11,0,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18002⟩, True.intro⟩, True.intro⟩, step18003⟩, True.intro⟩, step18004⟩, True.intro⟩, step18005⟩, step18006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18007 : Forces 15 137 13 [1,3,0,9,0,11,10,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18008 : Forces 15 137 13 [1,3,12,9,0,11,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18009 : Forces 15 137 13 [1,3,0,9,12,11,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step18010 : Forces 15 137 13 [1,3,0,9,0,11,10,12,5,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step35450 : Forces 15 137 15 [1,3,0,9,0,11,10,0,5,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35451 : Forces 15 137 15 [1,3,14,9,0,11,10,0,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step40475 : Forces 15 137 17 [1,3,0,9,14,11,10,0,5,12,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40476 : Forces 15 137 17 [1,3,16,9,14,11,10,0,5,12,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step40477 : Forces 15 137 17 [1,3,0,9,14,11,10,16,5,12,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step40478 : Forces 15 137 17 [1,3,0,9,14,11,10,0,5,12,16,7,6,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step38548 : Forces 15 137 16 [1,3,0,9,14,11,10,0,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step40475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40477⟩, True.intro⟩, True.intro⟩, step40478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35452 : Forces 15 137 15 [1,3,0,9,14,11,10,0,5,12,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38548
  decide +kernel

theorem step40479 : Forces 15 137 17 [1,3,0,9,0,11,10,14,5,12,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40480 : Forces 15 137 17 [1,3,16,9,0,11,10,14,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step42462 : Forces 15 137 19 [1,3,0,9,16,11,10,14,5,12,0,7,6,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42463 : Forces 15 137 19 [1,3,18,9,16,11,10,14,5,12,0,7,6,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step42464 : Forces 15 137 19 [1,3,0,9,16,11,10,14,5,12,18,7,6,2] [] Required := by
  refine collision 7 10 10 13 31 ?_
  decide +kernel

theorem step42066 : Forces 15 137 18 [1,3,0,9,16,11,10,14,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step42462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40481 : Forces 15 137 17 [1,3,0,9,16,11,10,14,5,12,0,7,6,2] [] Required := by
  refine advance 8 10 ?_ step42066
  decide +kernel

theorem step40482 : Forces 15 137 17 [1,3,0,9,0,11,10,14,5,12,16,7,6,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step38549 : Forces 15 137 16 [1,3,0,9,0,11,10,14,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step40479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40480⟩, True.intro⟩, step40481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35453 : Forces 15 137 15 [1,3,0,9,0,11,10,14,5,12,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38549
  decide +kernel

theorem step35454 : Forces 15 137 15 [1,3,0,9,0,11,10,0,5,12,14,7,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step28808 : Forces 15 137 14 [1,3,0,9,0,11,10,0,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step35450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35451⟩, True.intro⟩, step35452⟩, True.intro⟩, True.intro⟩, step35453⟩, True.intro⟩, True.intro⟩, step35454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18011 : Forces 15 137 13 [1,3,0,9,0,11,10,0,5,12,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28808
  decide +kernel

theorem step18012 : Forces 15 137 13 [1,3,0,9,0,11,10,0,5,0,12,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x1d31492a520e25061e39482c418820c2),(1,p 0x192d492a4a0e21061e314824418820c2),(1,p 0x172d492a4a0e21061e314824418820c2),(1,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9114 : Forces 15 137 12 [1,3,0,9,0,11,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18008⟩, True.intro⟩, step18009⟩, True.intro⟩, True.intro⟩, step18010⟩, True.intro⟩, step18011⟩, step18012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18013 : Forces 15 137 13 [1,3,0,9,0,0,10,11,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step18014 : Forces 15 137 13 [1,3,12,9,0,0,10,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18015 : Forces 15 137 13 [1,3,0,9,12,0,10,11,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step18016 : Forces 15 137 13 [1,3,0,9,0,12,10,11,5,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step18017 : Forces 15 137 13 [1,3,0,9,0,0,10,11,5,12,0,7,6,2] [] Required := by
  refine priced 10002 [(357,p 0x1d396a1cb48b5a09a239482c518828c2),(357,p 0xe98b50b5a499e31482c418820c2),(715,p 0x6cb5a879a294824418820c2),(2142,p 0x1a294a)] ?_
  decide +kernel

theorem step18018 : Forces 15 137 13 [1,3,0,9,0,0,10,11,5,0,12,7,6,2] [] Required := by
  refine priced 3 [(1,p 0x5ca52479a29481c318818c2)] ?_
  decide +kernel

theorem step9115 : Forces 15 137 12 [1,3,0,9,0,0,10,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18014⟩, True.intro⟩, step18015⟩, step18016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18017⟩, step18018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9116 : Forces 15 137 12 [1,3,0,9,0,0,10,0,5,11,0,7,6,2] [] Required := by
  refine priced 9997 [(156,p 0x74e5a872d25ca41caa239482c518828c2),(625,p 0x74e5a86ad254a41c99e39482c518828c2),(156,p 0x74c5a85ad254a41c99e314824418820c2),(2032,p 0x421034529418c6)] ?_
  decide +kernel

theorem step9117 : Forces 15 137 12 [1,3,0,9,0,0,10,0,5,0,11,7,6,2] [] Required := by
  refine priced 10002 [(408,p 0x3a6a925ca41c9a239482c518828c2),(204,p 0x325a9254941c89e39482c418820c2),(612,p 0x2e5a9254941c89e314824418820c2),(205,p 0x2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step4089 : Forces 15 137 11 [1,3,0,9,0,0,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step9111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9112⟩, True.intro⟩, step9113⟩, step9114⟩, True.intro⟩, step9115⟩, True.intro⟩, step9116⟩, step9117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4090 : Forces 15 137 11 [1,3,0,9,0,0,0,10,5,0,0,7,6,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step4091 : Forces 15 137 11 [1,3,0,9,0,0,0,0,5,10,0,7,6,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step4092 : Forces 15 137 11 [1,3,0,9,0,0,0,0,5,0,10,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x74c524baa9a2394834518828c2),(1,p 0x5cb524aa689e314824418820c2)] ?_
  decide +kernel

theorem step2027 : Forces 15 137 10 [1,3,0,9,0,0,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step4085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4086⟩, True.intro⟩, step4087⟩, step4088⟩, step4089⟩, step4090⟩, True.intro⟩, step4091⟩, step4092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4093 : Forces 15 137 11 [1,3,0,0,9,0,0,0,5,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa990628f34518828c2),(2,p 0x1d5cb524aa688e628d24418820c2),(2,p 0x1754a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step4094 : Forces 15 137 11 [1,3,10,0,9,0,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step9118 : Forces 15 137 12 [1,3,0,10,9,0,0,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d54c8314398834518828c2),(2,p 0xeae5a92553447314318824418820c2),(2,p 0x5d529492689e318a1c318818c2)] ?_
  decide +kernel

theorem step9119 : Forces 15 137 12 [1,3,11,10,9,0,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step9120 : Forces 15 137 12 [1,3,0,10,9,11,0,0,5,0,0,7,6,2] [] Required := by
  refine priced 10000 [(192,p 0x75d394932a94730939449c83c618830c2),(193,p 0x75d394932a92730939441c834618830c2),(192,p 0x75d39492ea92730939441c834618830c2),(288,p 0x7592d492a992730739439c82c518828c2),(97,p 0x1754a52499e39cc1c318818c2)] ?_
  decide +kernel

theorem step18019 : Forces 15 137 13 [1,3,0,10,9,0,11,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step18020 : Forces 15 137 13 [1,3,12,10,9,0,11,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18021 : Forces 15 137 13 [1,3,0,10,9,12,11,0,5,0,0,7,6,2] [] Required := by
  refine priced 10001 [(667,p 0x3ae9ca4972907128309414420834618830c2),(166,p 0xeb25a9254941c4a0c2c518828c2),(167,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step35455 : Forces 15 137 15 [1,3,0,10,9,0,11,12,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step35456 : Forces 15 137 15 [1,3,14,10,9,0,11,12,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step35457 : Forces 15 137 15 [1,3,0,10,9,14,11,12,5,0,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step35458 : Forces 15 137 15 [1,3,0,10,9,0,11,12,5,14,0,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35459 : Forces 15 137 15 [1,3,0,10,9,0,11,12,5,0,14,7,6,2] [] Required := by
  refine priced 9999 [(476,p 0xe9ca48b520528e4c831439882c518828c2),(1905,p 0x1529491e318a1c318818c2)] ?_
  decide +kernel

theorem step28809 : Forces 15 137 14 [1,3,0,10,9,0,11,12,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35456⟩, True.intro⟩, True.intro⟩, step35457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35458⟩, step35459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18022 : Forces 15 137 13 [1,3,0,10,9,0,11,12,5,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28809
  decide +kernel

theorem step18023 : Forces 15 137 13 [1,3,0,10,9,0,11,0,5,12,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step18024 : Forces 15 137 13 [1,3,0,10,9,0,11,0,5,0,12,7,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step9121 : Forces 15 137 12 [1,3,0,10,9,0,11,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18020⟩, True.intro⟩, True.intro⟩, step18021⟩, True.intro⟩, step18022⟩, True.intro⟩, step18023⟩, step18024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18025 : Forces 15 137 13 [1,3,0,10,9,0,0,11,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step18026 : Forces 15 137 13 [1,3,12,10,9,0,0,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18027 : Forces 15 137 13 [1,3,0,10,9,12,0,11,5,0,0,7,6,2] [] Required := by
  refine priced 99 [(3,p 0x3ae9ca48c520a94730939449c834618830c2),(2,p 0x3ae9ca48c520a92730939441c834618830c2),(4,p 0x3ac96a48a520992730739439c82c518828c2),(1,p 0x1754a52439ce1c318818c2)] ?_
  decide +kernel

theorem step35460 : Forces 15 137 15 [1,3,0,10,9,0,12,11,5,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step35461 : Forces 15 137 15 [1,3,14,10,9,0,12,11,5,0,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step35462 : Forces 15 137 15 [1,3,0,10,9,14,12,11,5,0,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step35463 : Forces 15 137 15 [1,3,0,10,9,0,12,11,5,14,0,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35464 : Forces 15 137 15 [1,3,0,10,9,0,12,11,5,0,14,7,6,2] [] Required := by
  refine priced 9999 [(476,p 0xe9ca48b520528e4c831439882c518828c2),(1905,p 0x1529491e318a1c318818c2)] ?_
  decide +kernel

theorem step28810 : Forces 15 137 14 [1,3,0,10,9,0,12,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35461⟩, True.intro⟩, True.intro⟩, step35462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35463⟩, step35464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18028 : Forces 15 137 13 [1,3,0,10,9,0,12,11,5,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28810
  decide +kernel

theorem step18029 : Forces 15 137 13 [1,3,0,10,9,0,0,11,5,12,0,7,6,2] [] Required := by
  refine priced 9996 [(256,p 0x3a72d4396918b415549314418834618830c2),(513,p 0x3a72d4316916b4154c831439882c518828c2),(769,p 0xb5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step18030 : Forces 15 137 13 [1,3,0,10,9,0,0,11,5,0,12,7,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step9122 : Forces 15 137 12 [1,3,0,10,9,0,0,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18026⟩, True.intro⟩, True.intro⟩, step18027⟩, step18028⟩, True.intro⟩, True.intro⟩, step18029⟩, step18030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9123 : Forces 15 137 12 [1,3,0,10,9,0,0,0,5,11,0,7,6,2] [] Required := by
  refine priced 9997 [(254,p 0x74e5a872d25d5549314398834618830c2),(85,p 0x74e5a872d25d54c8314398834518828c2),(508,p 0x74e5a862d25554c731439882c518828c2),(509,p 0xb5ac99e318c1c318818c2),(1017,p 0x89e318c)] ?_
  decide +kernel

theorem step9124 : Forces 15 137 12 [1,3,0,10,9,0,0,0,5,0,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x3a62925d54c8314398834518828c2),(2,p 0x2e5a92553447314318824418820c2),(2,p 0x1529492689e318a1c318818c2)] ?_
  decide +kernel

theorem step4095 : Forces 15 137 11 [1,3,0,10,9,0,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step9118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9119⟩, True.intro⟩, True.intro⟩, step9120⟩, step9121⟩, step9122⟩, True.intro⟩, step9123⟩, step9124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4096 : Forces 15 137 11 [1,3,0,0,9,10,0,0,5,0,0,7,6,2] [] Required := by
  refine priced 10003 [(667,p 0xeba72925d524e612728f34618830c2),(666,p 0x65529492698e730b1c318818c2)] ?_
  decide +kernel

theorem step9125 : Forces 15 137 12 [1,3,0,0,9,0,10,0,5,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step9126 : Forces 15 137 12 [1,3,11,0,9,0,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step18031 : Forces 15 137 13 [1,3,0,11,9,0,10,0,5,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step18032 : Forces 15 137 13 [1,3,12,11,9,0,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18033 : Forces 15 137 13 [1,3,0,11,9,12,10,0,5,0,0,7,6,2] [] Required := by
  refine priced 10003 [(667,p 0x3ae9ca4972907128309414420834618830c2),(666,p 0x655294926420e1c318818c2)] ?_
  decide +kernel

theorem step18034 : Forces 15 137 13 [1,3,0,11,9,0,10,12,5,0,0,7,6,2] [] Required := by
  refine priced 5002 [(278,p 0x3ae9aa48b520528e4c831439882c518828c2),(833,p 0x65529491e318a1c318818c2)] ?_
  decide +kernel

theorem step18035 : Forces 15 137 13 [1,3,0,11,9,0,10,0,5,12,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step18036 : Forces 15 137 13 [1,3,0,11,9,0,10,0,5,0,12,7,6,2] [] Required := by
  refine priced 10002 [(294,p 0x1d39492e520e4c831439882c518828c2),(294,p 0x192d492a4a0e44731431882c418820c2),(883,p 0x172d492a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step9127 : Forces 15 137 12 [1,3,0,11,9,0,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18032⟩, True.intro⟩, True.intro⟩, step18033⟩, True.intro⟩, step18034⟩, True.intro⟩, step18035⟩, step18036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9128 : Forces 15 137 12 [1,3,0,0,9,11,10,0,5,0,0,7,6,2] [] Required := by
  refine priced 9999 [(208,p 0x75d39492e520e290612829134618830c2),(417,p 0x75d39492e520e250612828f34618830c2),(208,p 0x1b54a524992838b1c318818c2),(625,p 0x1954a524990838b1c318818c2)] ?_
  decide +kernel

theorem step9129 : Forces 15 137 12 [1,3,0,0,9,0,10,11,5,0,0,7,6,2] [] Required := by
  refine priced 10003 [(667,p 0x75d314916a40a51c990628f2c518828c2),(1333,p 0x1954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step9130 : Forces 15 137 12 [1,3,0,0,9,0,10,0,5,11,0,7,6,2] [] Required := by
  refine priced 9998 [(769,p 0x74e5a872d254a41c990628f2c518828c2),(769,p 0x5ad64c841c78c628b1c318818c2),(770,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step9131 : Forces 15 137 12 [1,3,0,0,9,0,10,0,5,0,11,7,6,2] [] Required := by
  refine priced 10001 [(210,p 0x3a72925ca41c992628f34618830c2),(419,p 0x3a62925ca41c992628f2c518828c2),(70,p 0x325a9254941c990628d2c518828c2),(280,p 0x2e5a924c941c78e628b24418820c2),(70,p 0x2e5a924c941c78e628b24318818c2),(280,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4097 : Forces 15 137 11 [1,3,0,0,9,0,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step9125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9126⟩, step9127⟩, True.intro⟩, step9128⟩, True.intro⟩, step9129⟩, True.intro⟩, step9130⟩, step9131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4098 : Forces 15 137 11 [1,3,0,0,9,0,0,10,5,0,0,7,6,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step4099 : Forces 15 137 11 [1,3,0,0,9,0,0,0,5,10,0,7,6,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step4100 : Forces 15 137 11 [1,3,0,0,9,0,0,0,5,0,10,7,6,2] [] Required := by
  refine priced 33 [(1,p 0x74e524baa992628f34518828c2),(2,p 0x64b524aa688e628d2c418820c2),(1,p 0x5cb524aa688e628d24418820c2),(1,p 0x5ca5249a678c628b1c318818c2)] ?_
  decide +kernel

theorem step2028 : Forces 15 137 10 [1,3,0,0,9,0,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step4093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4094⟩, step4095⟩, True.intro⟩, step4096⟩, step4097⟩, step4098⟩, True.intro⟩, step4099⟩, step4100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
