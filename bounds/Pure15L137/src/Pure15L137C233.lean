import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6458 : Forces 15 137 11 [1,3,0,0,9,8,0,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595d524e610728f34518828c2),(2,p 0x3a73165d755320e60e728d24418820c2),(2,p 0x398c2aaa688e73091c318818c2)] ?_
  decide +kernel

theorem step6459 : Forces 15 137 11 [1,3,10,0,9,8,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x1d398b3adaea92730939478c41862083102),(1,p 0x1d398b3acaea92730939478c41862083102),(1,p 0x1d398b3abae992730839468a41852082902),(1,p 0x1d398b2eba6990730739458841842082102),(4,p 0x318c2a9a239ce)] ?_
  decide +kernel

theorem step6460 : Forces 15 137 11 [1,3,0,10,9,8,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x1d398b3aeaeb94730939439c834618830c2),(91,p 0x1d398b3acaeb92730939439c834618830c2),(91,p 0x1d398b3acaea92730839439c834518828c2),(363,p 0xe9cc59d5d74c939841ca2c518828c2),(91,p 0xe9cc5975d54c839839ca24418820c2),(273,p 0xe9cc5975d34c839839ca24418820c2),(91,p 0xe9cc5975d34c839839ca24318818c2)] ?_
  decide +kernel

theorem step15090 : Forces 15 137 12 [1,3,0,0,9,8,10,0,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e250610828f34518828c2),(2,p 0xe9cc5975d5250710830d24418820c2),(2,p 0xe630aaa99083891c318818c2)] ?_
  decide +kernel

theorem step26803 : Forces 15 137 13 [1,3,11,0,9,8,10,0,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d657290712830841478c41852082902),(2,p 0x74e62cbaea92838841868841842082102),(2,p 0x73185554c841c2108)] ?_
  decide +kernel

theorem step26804 : Forces 15 137 13 [1,3,11,12,9,8,10,0,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step26805 : Forces 15 137 13 [1,3,11,0,9,8,10,12,0,0,6,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x74e62ceb25a50292712930949478c41862083102),(238,p 0x3a73165d52528162106),(1429,p 0x318c2a4a52)] ?_
  decide +kernel

theorem step34168 : Forces 15 137 14 [1,3,11,0,9,8,10,0,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34169 : Forces 15 137 14 [1,3,11,13,9,8,10,0,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step34170 : Forces 15 137 14 [1,3,11,0,9,8,10,13,12,0,6,0,5,2] [] Required := by
  refine priced 10003 [(625,p 0xe9cc59d314916a40a51c78c41862083102),(313,p 0x3a73165cb52468841842082102),(1875,p 0xc6305294)] ?_
  decide +kernel

theorem step34171 : Forces 15 137 14 [1,3,11,0,9,8,10,0,12,13,6,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step34172 : Forces 15 137 14 [1,3,11,0,9,8,10,0,12,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step26806 : Forces 15 137 13 [1,3,11,0,9,8,10,0,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34170⟩, True.intro⟩, step34171⟩, True.intro⟩, step34172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26807 : Forces 15 137 13 [1,3,11,0,9,8,10,0,0,12,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step26808 : Forces 15 137 13 [1,3,11,0,9,8,10,0,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step15091 : Forces 15 137 12 [1,3,11,0,9,8,10,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26805⟩, step26806⟩, step26807⟩, True.intro⟩, step26808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15092 : Forces 15 137 12 [1,3,0,11,9,8,10,0,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62cebab96838a4184a0a34618830c2),(91,p 0x74e62ceb2b9683894184a0a34618830c2),(91,p 0x74e62ceb2b948389418420a34518828c2),(363,p 0x74e62ceaeb928389418420a2c518828c2),(91,p 0x3a73165d754941c420c24418820c2),(273,p 0x3a73165d74c941c420c24418820c2),(91,p 0x3a73165d74c941c420c24318818c2)] ?_
  decide +kernel

theorem step26809 : Forces 15 137 13 [1,3,0,0,9,8,10,11,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e62ceb25a50292712930f34518828c2),(2,p 0x3a73165d7292812938d24418820c2),(2,p 0x398c2aa9294091c318818c2)] ?_
  decide +kernel

theorem step34173 : Forces 15 137 14 [1,3,12,0,9,8,10,11,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34174 : Forces 15 137 14 [1,3,12,13,9,8,10,11,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step38090 : Forces 15 137 15 [1,3,12,0,9,8,10,11,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38091 : Forces 15 137 15 [1,3,12,14,9,8,10,11,13,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step38092 : Forces 15 137 15 [1,3,12,0,9,8,10,11,13,14,6,0,5,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step38093 : Forces 15 137 15 [1,3,12,0,9,8,10,11,13,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step34175 : Forces 15 137 14 [1,3,12,0,9,8,10,11,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38092⟩, True.intro⟩, step38093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38094 : Forces 15 137 15 [1,3,12,0,9,8,10,11,0,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5192d2814938949878c41852082902),(2,p 0x74e62cb94940949c68841842082102),(2,p 0x73185494a02108)] ?_
  decide +kernel

theorem step38095 : Forces 15 137 15 [1,3,12,14,9,8,10,11,0,13,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step38096 : Forces 15 137 15 [1,3,12,0,9,8,10,11,14,13,6,0,5,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step38097 : Forces 15 137 15 [1,3,12,0,9,8,10,11,0,13,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step34176 : Forces 15 137 14 [1,3,12,0,9,8,10,11,0,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step38094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38096⟩, True.intro⟩, True.intro⟩, step38097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34177 : Forces 15 137 14 [1,3,12,0,9,8,10,11,0,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step26810 : Forces 15 137 13 [1,3,12,0,9,8,10,11,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34175⟩, step34176⟩, True.intro⟩, step34177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26811 : Forces 15 137 13 [1,3,0,12,9,8,10,11,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step34178 : Forces 15 137 14 [1,3,0,0,9,8,10,11,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step34179 : Forces 15 137 14 [1,3,13,0,9,8,10,11,12,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step34180 : Forces 15 137 14 [1,3,0,13,9,8,10,11,12,0,6,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step34181 : Forces 15 137 14 [1,3,0,0,9,8,10,11,12,13,6,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3a7316398a18c48f34518828c2),(434,p 0x1cc6091c318818c2)] ?_
  decide +kernel

theorem step34182 : Forces 15 137 14 [1,3,0,0,9,8,10,11,12,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step26812 : Forces 15 137 13 [1,3,0,0,9,8,10,11,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34179⟩, step34180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34181⟩, True.intro⟩, step34182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26813 : Forces 15 137 13 [1,3,0,0,9,8,10,11,0,12,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step26814 : Forces 15 137 13 [1,3,0,0,9,8,10,11,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step15093 : Forces 15 137 12 [1,3,0,0,9,8,10,11,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26810⟩, step26811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26812⟩, step26813⟩, True.intro⟩, step26814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26815 : Forces 15 137 13 [1,3,0,0,9,8,10,0,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34183 : Forces 15 137 14 [1,3,12,0,9,8,10,0,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34184 : Forces 15 137 14 [1,3,12,13,9,8,10,0,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step38098 : Forces 15 137 15 [1,3,12,0,9,8,10,13,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38099 : Forces 15 137 15 [1,3,12,14,9,8,10,13,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step38100 : Forces 15 137 15 [1,3,12,0,9,8,10,13,11,14,6,0,5,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step38101 : Forces 15 137 15 [1,3,12,0,9,8,10,13,11,0,6,14,5,2] [] Required := by
  refine collision 4 7 10 14 27 ?_
  decide +kernel

theorem step34185 : Forces 15 137 14 [1,3,12,0,9,8,10,13,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38100⟩, True.intro⟩, step38101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34186 : Forces 15 137 14 [1,3,12,0,9,8,10,0,11,13,6,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step34187 : Forces 15 137 14 [1,3,12,0,9,8,10,0,11,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step26816 : Forces 15 137 13 [1,3,12,0,9,8,10,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34185⟩, True.intro⟩, step34186⟩, True.intro⟩, step34187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26817 : Forces 15 137 13 [1,3,0,12,9,8,10,0,11,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step34188 : Forces 15 137 14 [1,3,0,0,9,8,10,12,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step34189 : Forces 15 137 14 [1,3,13,0,9,8,10,12,11,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step34190 : Forces 15 137 14 [1,3,0,13,9,8,10,12,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step34191 : Forces 15 137 14 [1,3,0,0,9,8,10,12,11,13,6,0,5,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step34192 : Forces 15 137 14 [1,3,0,0,9,8,10,12,11,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step26818 : Forces 15 137 13 [1,3,0,0,9,8,10,12,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34189⟩, step34190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34191⟩, True.intro⟩, step34192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26819 : Forces 15 137 13 [1,3,0,0,9,8,10,0,11,12,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step26820 : Forces 15 137 13 [1,3,0,0,9,8,10,0,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step15094 : Forces 15 137 12 [1,3,0,0,9,8,10,0,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26816⟩, step26817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26818⟩, True.intro⟩, step26819⟩, True.intro⟩, step26820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15095 : Forces 15 137 12 [1,3,0,0,9,8,10,0,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step15096 : Forces 15 137 12 [1,3,0,0,9,8,10,0,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step6461 : Forces 15 137 11 [1,3,0,0,9,8,10,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15091⟩, step15092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15093⟩, step15094⟩, step15095⟩, True.intro⟩, step15096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15097 : Forces 15 137 12 [1,3,0,0,9,8,0,10,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26821 : Forces 15 137 13 [1,3,11,0,9,8,0,10,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step26822 : Forces 15 137 13 [1,3,11,12,9,8,0,10,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step34193 : Forces 15 137 14 [1,3,11,0,9,8,12,10,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34194 : Forces 15 137 14 [1,3,11,13,9,8,12,10,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step41842 : Forces 15 137 17 [1,3,11,0,9,8,12,10,13,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41843 : Forces 15 137 17 [1,3,11,16,9,8,12,10,13,0,6,0,5,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step41844 : Forces 15 137 17 [1,3,11,0,9,8,12,10,13,16,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step41845 : Forces 15 137 17 [1,3,11,0,9,8,12,10,13,0,6,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step40156 : Forces 15 137 16 [1,3,11,0,9,8,12,10,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41844⟩, True.intro⟩, step41845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38102 : Forces 15 137 15 [1,3,11,0,9,8,12,10,13,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40156
  decide +kernel

theorem step34195 : Forces 15 137 14 [1,3,11,0,9,8,12,10,13,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38102
  decide +kernel

theorem step34196 : Forces 15 137 14 [1,3,11,0,9,8,12,10,0,13,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d2812938949868a41852082902),(1,p 0x4a52)] ?_
  decide +kernel

theorem step34197 : Forces 15 137 14 [1,3,11,0,9,8,12,10,0,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step26823 : Forces 15 137 13 [1,3,11,0,9,8,12,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34195⟩, step34196⟩, True.intro⟩, step34197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34198 : Forces 15 137 14 [1,3,11,0,9,8,0,10,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34199 : Forces 15 137 14 [1,3,11,13,9,8,0,10,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step41846 : Forces 15 137 17 [1,3,11,0,9,8,13,10,12,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41847 : Forces 15 137 17 [1,3,11,16,9,8,13,10,12,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step41848 : Forces 15 137 17 [1,3,11,0,9,8,13,10,12,16,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step41849 : Forces 15 137 17 [1,3,11,0,9,8,13,10,12,0,6,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step40157 : Forces 15 137 16 [1,3,11,0,9,8,13,10,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41848⟩, True.intro⟩, step41849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38103 : Forces 15 137 15 [1,3,11,0,9,8,13,10,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40157
  decide +kernel

theorem step34200 : Forces 15 137 14 [1,3,11,0,9,8,13,10,12,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38103
  decide +kernel

theorem step34201 : Forces 15 137 14 [1,3,11,0,9,8,0,10,12,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34202 : Forces 15 137 14 [1,3,11,0,9,8,0,10,12,0,6,13,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a4911ce6162106)] ?_
  decide +kernel

theorem step26824 : Forces 15 137 13 [1,3,11,0,9,8,0,10,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34199⟩, True.intro⟩, True.intro⟩, step34200⟩, True.intro⟩, True.intro⟩, step34201⟩, True.intro⟩, step34202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26825 : Forces 15 137 13 [1,3,11,0,9,8,0,10,0,12,6,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731464b4a0a92730839478c41852082902),(1,p 0x18c6094a439ce)] ?_
  decide +kernel

theorem step26826 : Forces 15 137 13 [1,3,11,0,9,8,0,10,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step15098 : Forces 15 137 12 [1,3,11,0,9,8,0,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26822⟩, True.intro⟩, True.intro⟩, step26823⟩, True.intro⟩, step26824⟩, step26825⟩, True.intro⟩, step26826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15099 : Forces 15 137 12 [1,3,0,11,9,8,0,10,0,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d64b4a0a92730839439c834518828c2),(1,p 0x74e62cbae52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step26827 : Forces 15 137 13 [1,3,0,0,9,8,11,10,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e62ceb25a50292712930f34518828c2),(2,p 0x3a73165d7292812938d24418820c2),(2,p 0x398c2aa9294091c318818c2)] ?_
  decide +kernel

theorem step34203 : Forces 15 137 14 [1,3,12,0,9,8,11,10,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a73167592d2814938949878c41852082902),(2,p 0x1d398b2eb94940949c68841842082102),(2,p 0x1cc6155494a02108)] ?_
  decide +kernel

theorem step34204 : Forces 15 137 14 [1,3,12,13,9,8,11,10,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step38104 : Forces 15 137 15 [1,3,12,0,9,8,11,10,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38105 : Forces 15 137 15 [1,3,12,14,9,8,11,10,13,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step38106 : Forces 15 137 15 [1,3,12,0,9,8,11,10,13,14,6,0,5,2] [] Required := by
  refine priced 10005 [(758,p 0x1d398b1cc50e62478c41862083102),(151,p 0x74e62c2108)] ?_
  decide +kernel

theorem step38107 : Forces 15 137 15 [1,3,12,0,9,8,11,10,13,0,6,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step34205 : Forces 15 137 14 [1,3,12,0,9,8,11,10,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38106⟩, True.intro⟩, step38107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34206 : Forces 15 137 14 [1,3,12,0,9,8,11,10,0,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34207 : Forces 15 137 14 [1,3,12,0,9,8,11,10,0,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step26828 : Forces 15 137 13 [1,3,12,0,9,8,11,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34205⟩, step34206⟩, True.intro⟩, step34207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26829 : Forces 15 137 13 [1,3,0,12,9,8,11,10,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step34208 : Forces 15 137 14 [1,3,0,0,9,8,11,10,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step34209 : Forces 15 137 14 [1,3,13,0,9,8,11,10,12,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step34210 : Forces 15 137 14 [1,3,0,13,9,8,11,10,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step34211 : Forces 15 137 14 [1,3,0,0,9,8,11,10,12,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34212 : Forces 15 137 14 [1,3,0,0,9,8,11,10,12,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step26830 : Forces 15 137 13 [1,3,0,0,9,8,11,10,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34209⟩, step34210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34211⟩, True.intro⟩, step34212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26831 : Forces 15 137 13 [1,3,0,0,9,8,11,10,0,12,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a7316398a2e5a50292712930d2c518828c2)] ?_
  decide +kernel

theorem step26832 : Forces 15 137 13 [1,3,0,0,9,8,11,10,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15100 : Forces 15 137 12 [1,3,0,0,9,8,11,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26828⟩, step26829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26830⟩, step26831⟩, True.intro⟩, step26832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26833 : Forces 15 137 13 [1,3,0,0,9,8,0,10,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34213 : Forces 15 137 14 [1,3,12,0,9,8,0,10,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34214 : Forces 15 137 14 [1,3,12,13,9,8,0,10,11,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step34215 : Forces 15 137 14 [1,3,12,0,9,8,13,10,11,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step34216 : Forces 15 137 14 [1,3,12,0,9,8,0,10,11,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34217 : Forces 15 137 14 [1,3,12,0,9,8,0,10,11,0,6,13,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a4911ce6162106)] ?_
  decide +kernel

theorem step26834 : Forces 15 137 13 [1,3,12,0,9,8,0,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34214⟩, True.intro⟩, True.intro⟩, step34215⟩, True.intro⟩, True.intro⟩, step34216⟩, True.intro⟩, step34217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26835 : Forces 15 137 13 [1,3,0,12,9,8,0,10,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step34218 : Forces 15 137 14 [1,3,0,0,9,8,12,10,11,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step34219 : Forces 15 137 14 [1,3,13,0,9,8,12,10,11,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step34220 : Forces 15 137 14 [1,3,0,13,9,8,12,10,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step34221 : Forces 15 137 14 [1,3,0,0,9,8,12,10,11,13,6,0,5,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step34222 : Forces 15 137 14 [1,3,0,0,9,8,12,10,11,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step26836 : Forces 15 137 13 [1,3,0,0,9,8,12,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34219⟩, step34220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34221⟩, True.intro⟩, step34222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26837 : Forces 15 137 13 [1,3,0,0,9,8,0,10,11,12,6,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step26838 : Forces 15 137 13 [1,3,0,0,9,8,0,10,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step15101 : Forces 15 137 12 [1,3,0,0,9,8,0,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26834⟩, step26835⟩, True.intro⟩, True.intro⟩, step26836⟩, True.intro⟩, True.intro⟩, step26837⟩, True.intro⟩, step26838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15102 : Forces 15 137 12 [1,3,0,0,9,8,0,10,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step15103 : Forces 15 137 12 [1,3,0,0,9,8,0,10,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step6462 : Forces 15 137 11 [1,3,0,0,9,8,0,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15098⟩, step15099⟩, True.intro⟩, True.intro⟩, step15100⟩, True.intro⟩, step15101⟩, step15102⟩, True.intro⟩, step15103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15104 : Forces 15 137 12 [1,3,0,0,9,8,0,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step26839 : Forces 15 137 13 [1,3,11,0,9,8,0,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step26840 : Forces 15 137 13 [1,3,11,12,9,8,0,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step34223 : Forces 15 137 14 [1,3,11,0,9,8,12,0,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34224 : Forces 15 137 14 [1,3,11,13,9,8,12,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step41850 : Forces 15 137 17 [1,3,11,0,9,8,12,13,10,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41851 : Forces 15 137 17 [1,3,11,16,9,8,12,13,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step41852 : Forces 15 137 17 [1,3,11,0,9,8,12,13,10,16,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e62478c41862083102),(1,p 0x6318)] ?_
  decide +kernel

theorem step41853 : Forces 15 137 17 [1,3,11,0,9,8,12,13,10,0,6,16,5,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step40158 : Forces 15 137 16 [1,3,11,0,9,8,12,13,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41852⟩, True.intro⟩, step41853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38108 : Forces 15 137 15 [1,3,11,0,9,8,12,13,10,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40158
  decide +kernel

theorem step34225 : Forces 15 137 14 [1,3,11,0,9,8,12,13,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38108
  decide +kernel

theorem step34226 : Forces 15 137 14 [1,3,11,0,9,8,12,0,10,13,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step34227 : Forces 15 137 14 [1,3,11,0,9,8,12,0,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step26841 : Forces 15 137 13 [1,3,11,0,9,8,12,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34225⟩, True.intro⟩, step34226⟩, True.intro⟩, step34227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34228 : Forces 15 137 14 [1,3,11,0,9,8,0,12,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34229 : Forces 15 137 14 [1,3,11,13,9,8,0,12,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step41854 : Forces 15 137 17 [1,3,11,0,9,8,13,12,10,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41855 : Forces 15 137 17 [1,3,11,16,9,8,13,12,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step41856 : Forces 15 137 17 [1,3,11,0,9,8,13,12,10,16,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step41857 : Forces 15 137 17 [1,3,11,0,9,8,13,12,10,0,6,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step40159 : Forces 15 137 16 [1,3,11,0,9,8,13,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41856⟩, True.intro⟩, step41857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38109 : Forces 15 137 15 [1,3,11,0,9,8,13,12,10,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40159
  decide +kernel

theorem step34230 : Forces 15 137 14 [1,3,11,0,9,8,13,12,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38109
  decide +kernel

theorem step34231 : Forces 15 137 14 [1,3,11,0,9,8,0,12,10,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34232 : Forces 15 137 14 [1,3,11,0,9,8,0,12,10,0,6,13,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a4911ce6162106)] ?_
  decide +kernel

theorem step26842 : Forces 15 137 13 [1,3,11,0,9,8,0,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34229⟩, True.intro⟩, True.intro⟩, step34230⟩, True.intro⟩, True.intro⟩, step34231⟩, True.intro⟩, step34232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26843 : Forces 15 137 13 [1,3,11,0,9,8,0,0,10,12,6,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e62c731439892ea92730939478c41862083102),(370,p 0x1cc6134473982108)] ?_
  decide +kernel

theorem step26844 : Forces 15 137 13 [1,3,11,0,9,8,0,0,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step15105 : Forces 15 137 12 [1,3,11,0,9,8,0,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26840⟩, True.intro⟩, True.intro⟩, step26841⟩, step26842⟩, True.intro⟩, step26843⟩, True.intro⟩, step26844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15106 : Forces 15 137 12 [1,3,0,11,9,8,0,0,10,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492ea92730839439c834518828c2),(1,p 0x74e62cb96a4954c839839ca24418820c2)] ?_
  decide +kernel

theorem step26845 : Forces 15 137 13 [1,3,0,0,9,8,11,0,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34233 : Forces 15 137 14 [1,3,12,0,9,8,11,0,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34234 : Forces 15 137 14 [1,3,12,13,9,8,11,0,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step38110 : Forces 15 137 15 [1,3,12,0,9,8,11,13,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38111 : Forces 15 137 15 [1,3,12,14,9,8,11,13,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step38112 : Forces 15 137 15 [1,3,12,0,9,8,11,13,10,14,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step38113 : Forces 15 137 15 [1,3,12,0,9,8,11,13,10,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step34235 : Forces 15 137 14 [1,3,12,0,9,8,11,13,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38112⟩, True.intro⟩, step38113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34236 : Forces 15 137 14 [1,3,12,0,9,8,11,0,10,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34237 : Forces 15 137 14 [1,3,12,0,9,8,11,0,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step26846 : Forces 15 137 13 [1,3,12,0,9,8,11,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34235⟩, True.intro⟩, step34236⟩, True.intro⟩, step34237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26847 : Forces 15 137 13 [1,3,0,12,9,8,11,0,10,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step34238 : Forces 15 137 14 [1,3,0,0,9,8,11,12,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step34239 : Forces 15 137 14 [1,3,13,0,9,8,11,12,10,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step34240 : Forces 15 137 14 [1,3,0,13,9,8,11,12,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step34241 : Forces 15 137 14 [1,3,0,0,9,8,11,12,10,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34242 : Forces 15 137 14 [1,3,0,0,9,8,11,12,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step26848 : Forces 15 137 13 [1,3,0,0,9,8,11,12,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34239⟩, step34240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34241⟩, True.intro⟩, step34242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26849 : Forces 15 137 13 [1,3,0,0,9,8,11,0,10,12,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step26850 : Forces 15 137 13 [1,3,0,0,9,8,11,0,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15107 : Forces 15 137 12 [1,3,0,0,9,8,11,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26846⟩, step26847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26848⟩, True.intro⟩, step26849⟩, True.intro⟩, step26850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26851 : Forces 15 137 13 [1,3,0,0,9,8,0,11,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34243 : Forces 15 137 14 [1,3,12,0,9,8,0,11,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34244 : Forces 15 137 14 [1,3,12,13,9,8,0,11,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step34245 : Forces 15 137 14 [1,3,12,0,9,8,13,11,10,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step34246 : Forces 15 137 14 [1,3,12,0,9,8,0,11,10,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34247 : Forces 15 137 14 [1,3,12,0,9,8,0,11,10,0,6,13,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a4911ce6162106)] ?_
  decide +kernel

theorem step26852 : Forces 15 137 13 [1,3,12,0,9,8,0,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34244⟩, True.intro⟩, True.intro⟩, step34245⟩, True.intro⟩, True.intro⟩, step34246⟩, True.intro⟩, step34247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26853 : Forces 15 137 13 [1,3,0,12,9,8,0,11,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step34248 : Forces 15 137 14 [1,3,0,0,9,8,12,11,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step34249 : Forces 15 137 14 [1,3,13,0,9,8,12,11,10,0,6,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step34250 : Forces 15 137 14 [1,3,0,13,9,8,12,11,10,0,6,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step34251 : Forces 15 137 14 [1,3,0,0,9,8,12,11,10,13,6,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step34252 : Forces 15 137 14 [1,3,0,0,9,8,12,11,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step26854 : Forces 15 137 13 [1,3,0,0,9,8,12,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34249⟩, step34250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34251⟩, True.intro⟩, step34252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26855 : Forces 15 137 13 [1,3,0,0,9,8,0,11,10,12,6,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step26856 : Forces 15 137 13 [1,3,0,0,9,8,0,11,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step15108 : Forces 15 137 12 [1,3,0,0,9,8,0,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step26851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26852⟩, step26853⟩, True.intro⟩, True.intro⟩, step26854⟩, True.intro⟩, True.intro⟩, step26855⟩, True.intro⟩, step26856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15109 : Forces 15 137 12 [1,3,0,0,9,8,0,0,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step15110 : Forces 15 137 12 [1,3,0,0,9,8,0,0,10,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step6463 : Forces 15 137 11 [1,3,0,0,9,8,0,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15105⟩, step15106⟩, True.intro⟩, True.intro⟩, step15107⟩, step15108⟩, True.intro⟩, step15109⟩, True.intro⟩, step15110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6464 : Forces 15 137 11 [1,3,0,0,9,8,0,0,0,10,6,0,5,2] [] Required := by
  refine priced 10001 [(55,p 0x1d398b1cc51d6572ce612728f34618830c2),(778,p 0x1d398b1cc5195d524e610728f34518828c2),(109,p 0x1d398b1cc5175d324e610728d24418820c2),(37,p 0x1d398b18c5174d120e60e728b1c318818c2),(128,p 0x318c2689e39cc1c318818c2),(137,p 0xc6309a239ce1c318818c2)] ?_
  decide +kernel

theorem step6465 : Forces 15 137 11 [1,3,0,0,9,8,0,0,0,0,6,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step2646 : Forces 15 137 10 [1,3,0,0,9,8,0,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6459⟩, step6460⟩, True.intro⟩, True.intro⟩, step6461⟩, step6462⟩, step6463⟩, step6464⟩, True.intro⟩, step6465⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
