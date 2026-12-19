import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10920 : Forces 14 118 9 [1,0,0,0,4,0,6,7,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939320c51e6962882),(2,p 0x1b6d529281293911cc51a4922082),(2,p 0xdaa992940f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38185 : Forces 14 118 11 [1,8,0,0,4,0,6,7,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step72302 : Forces 14 118 12 [1,8,10,0,4,0,6,7,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step72303 : Forces 14 118 12 [1,8,10,11,4,0,6,7,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step72304 : Forces 14 118 12 [1,8,10,0,4,11,6,7,0,0,0,3,2] [] Required := by
  refine priced 9997 [(282,p 0x36db66a50292714930a49488e41862083102),(113,p 0x36db66250292714930949488e41862083102),(735,p 0x1b65525281a2106),(565,p 0x6d55494a02908),(226,p 0x5294)] ?_
  decide +kernel

theorem step72305 : Forces 14 118 12 [1,8,10,0,4,0,6,7,11,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step119370 : Forces 14 118 13 [1,8,10,0,4,0,6,7,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119371 : Forces 14 118 13 [1,8,10,12,4,0,6,7,0,11,0,3,2] [] Required := by
  refine priced 10001 [(36,p 0x1b356a366a5035272a518a20c40e61863083182),(572,p 0x6cd5a8d96940a49c99062873103186),(15,p 0x366ad46ca4a0524e4483143188),(483,p 0x366ad454a4a04a4e4473143188),(16,p 0x1b356a2a5250252722398a),(102,p 0xd9ab51525281e398a),(89,p 0x25291a318a)] ?_
  decide +kernel

theorem step119372 : Forces 14 118 13 [1,8,10,0,4,12,6,7,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step119373 : Forces 14 118 13 [1,8,10,0,4,0,6,7,12,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step119374 : Forces 14 118 13 [1,8,10,0,4,0,6,7,0,11,12,3,2] [] Required := by
  refine priced 10000 [(345,p 0x6ca4a0524e44831468a41852082902),(689,p 0x54a4a04a4e44831458a41842082102),(690,p 0x1529281293911cc5162906)] ?_
  decide +kernel

theorem step72306 : Forces 14 118 12 [1,8,10,0,4,0,6,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119371⟩, True.intro⟩, step119372⟩, True.intro⟩, True.intro⟩, step119373⟩, True.intro⟩, step119374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119375 : Forces 14 118 13 [1,8,10,0,4,0,6,7,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c831478c41852082902),(2,p 0x1b54a4a04a4e44731468841842082102),(2,p 0xaa64a503c63142108)] ?_
  decide +kernel

theorem step119376 : Forces 14 118 13 [1,8,10,12,4,0,6,7,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step119377 : Forces 14 118 13 [1,8,10,0,4,12,6,7,0,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step119378 : Forces 14 118 13 [1,8,10,0,4,0,6,7,12,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step119379 : Forces 14 118 13 [1,8,10,0,4,0,6,7,0,12,11,3,2] [] Required := by
  refine priced 10000 [(345,p 0x6ca4a0524e44831468a41852082902),(689,p 0x54a4a04a4e44831458a41842082102),(690,p 0x1529281293911cc5162906)] ?_
  decide +kernel

theorem step72307 : Forces 14 118 12 [1,8,10,0,4,0,6,7,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step119375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119376⟩, True.intro⟩, step119377⟩, True.intro⟩, True.intro⟩, step119378⟩, step119379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38186 : Forces 14 118 11 [1,8,10,0,4,0,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72303⟩, True.intro⟩, step72304⟩, True.intro⟩, True.intro⟩, step72305⟩, step72306⟩, step72307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38187 : Forces 14 118 11 [1,8,0,10,4,0,6,7,0,0,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0x6db6cb4a0524e4c9314418834518828c2),(545,p 0x6db6ca4a0524e4c831439882c518828c2),(364,p 0x6db5ca4a04a4e44831439882c518828c2),(182,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step38188 : Forces 14 118 11 [1,8,0,0,4,10,6,7,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db64a4a0524e252612928f34518828c2),(869,p 0x1b6d5292812938d2c318818c2),(435,p 0xdaaa92940b1c318818c2)] ?_
  decide +kernel

theorem step72308 : Forces 14 118 12 [1,8,0,0,4,0,6,7,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step119380 : Forces 14 118 13 [1,8,11,0,4,0,6,7,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119381 : Forces 14 118 13 [1,8,11,12,4,0,6,7,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step119382 : Forces 14 118 13 [1,8,11,0,4,12,6,7,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step119383 : Forces 14 118 13 [1,8,11,0,4,0,6,7,10,12,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ab50d5a45ad04c931478c41852082902),(370,p 0x6cd5a86ad24c831468a41852082902),(185,p 0xd9ab5111cc5162106)] ?_
  decide +kernel

theorem step119384 : Forces 14 118 13 [1,8,11,0,4,0,6,7,10,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step72309 : Forces 14 118 12 [1,8,11,0,4,0,6,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step119380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119381⟩, True.intro⟩, step119382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119383⟩, step119384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72310 : Forces 14 118 12 [1,8,0,11,4,0,6,7,10,0,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x36d9aa48a520528e4c9314418834518828c2),(625,p 0x36d9aa48a520528e4c831439882c518828c2),(313,p 0x1b6cb524529044831439882c518828c2)] ?_
  decide +kernel

theorem step72311 : Forces 14 118 12 [1,8,0,0,4,11,6,7,10,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step72312 : Forces 14 118 12 [1,8,0,0,4,0,6,7,10,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72313 : Forces 14 118 12 [1,8,0,0,4,0,6,7,10,0,11,3,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa40b51c992629134518828c2),(1,p 0xa52878c628b1c318818c2),(1,p 0x294a0c630b1c318818c2)] ?_
  decide +kernel

theorem step38189 : Forces 14 118 11 [1,8,0,0,4,0,6,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72309⟩, step72310⟩, True.intro⟩, step72311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72312⟩, step72313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72314 : Forces 14 118 12 [1,8,0,0,4,0,6,7,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step119385 : Forces 14 118 13 [1,8,11,0,4,0,6,7,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119386 : Forces 14 118 13 [1,8,11,12,4,0,6,7,0,10,0,3,2] [] Required := by
  refine priced 10001 [(36,p 0x1b356a366a5035272a518a20c40e61863083182),(572,p 0x6cd5a8d96940a49c99062873103186),(15,p 0x366ad46ca4a0524e4483143188),(483,p 0x366ad454a4a04a4e4473143188),(16,p 0x1b356a2a5250252722398a),(102,p 0xd9ab51525281e398a),(89,p 0x25291a318a)] ?_
  decide +kernel

theorem step119387 : Forces 14 118 13 [1,8,11,0,4,12,6,7,0,10,0,3,2] [] Required := by
  refine priced 9996 [(222,p 0x1b356a366a50352714930a49499041872083902),(611,p 0x6cd5a8a94940949c68a41842082102),(500,p 0x1b356a2a52502527162106)] ?_
  decide +kernel

theorem step119388 : Forces 14 118 13 [1,8,11,0,4,0,6,7,12,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step119389 : Forces 14 118 13 [1,8,11,0,4,0,6,7,0,10,12,3,2] [] Required := by
  refine priced 10000 [(345,p 0x6ca4a0524e44831468a41852082902),(689,p 0x54a4a04a4e44831458a41842082102),(690,p 0x1529281293911cc5162906)] ?_
  decide +kernel

theorem step72315 : Forces 14 118 12 [1,8,11,0,4,0,6,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119386⟩, True.intro⟩, step119387⟩, True.intro⟩, True.intro⟩, step119388⟩, True.intro⟩, step119389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72316 : Forces 14 118 12 [1,8,0,11,4,0,6,7,0,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step72317 : Forces 14 118 12 [1,8,0,0,4,11,6,7,0,10,0,3,2] [] Required := by
  refine priced 9997 [(282,p 0x366ad46cd4a0524e29261492913c618830c2),(113,p 0x366ad46cc4a0524e29261292913c618830c2),(735,p 0x6cc5a8a92940d24318818c2),(565,p 0xd5aca92940b1c318818c2),(226,p 0x18c6)] ?_
  decide +kernel

theorem step72318 : Forces 14 118 12 [1,8,0,0,4,0,6,7,11,10,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72319 : Forces 14 118 12 [1,8,0,0,4,0,6,7,0,10,11,3,2] [] Required := by
  refine priced 10002 [(132,p 0xd9a940c49c992629134518828c2),(526,p 0xd94940a49c890628f2c518828c2),(263,p 0xa92940949c890628b2c318818c2),(526,p 0xa92940949c88e628b2c318818c2)] ?_
  decide +kernel

theorem step38190 : Forces 14 118 11 [1,8,0,0,4,0,6,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72315⟩, step72316⟩, True.intro⟩, step72317⟩, True.intro⟩, True.intro⟩, step72318⟩, True.intro⟩, step72319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38191 : Forces 14 118 11 [1,8,0,0,4,0,6,7,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step20570 : Forces 14 118 10 [1,8,0,0,4,0,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38186⟩, step38187⟩, True.intro⟩, step38188⟩, True.intro⟩, True.intro⟩, step38189⟩, step38190⟩, step38191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10921 : Forces 14 118 9 [1,8,0,0,4,0,6,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20570
  decide +kernel

theorem step20571 : Forces 14 118 10 [1,0,8,0,4,0,6,7,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72320 : Forces 14 118 12 [1,9,8,0,4,0,6,7,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step72321 : Forces 14 118 12 [1,9,8,11,4,0,6,7,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step72322 : Forces 14 118 12 [1,9,8,0,4,11,6,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step72323 : Forces 14 118 12 [1,9,8,0,4,0,6,7,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step119390 : Forces 14 118 13 [1,9,8,0,4,0,6,7,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119391 : Forces 14 118 13 [1,9,8,12,4,0,6,7,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step119392 : Forces 14 118 13 [1,9,8,0,4,12,6,7,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step119393 : Forces 14 118 13 [1,9,8,0,4,0,6,7,12,11,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ab50d5a462d04c931478c41852082902),(322,p 0xd9ab50d5a45ad04c931478c41852082902),(323,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step119394 : Forces 14 118 13 [1,9,8,0,4,0,6,7,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72324 : Forces 14 118 12 [1,9,8,0,4,0,6,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119391⟩, True.intro⟩, step119392⟩, True.intro⟩, True.intro⟩, step119393⟩, True.intro⟩, step119394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72325 : Forces 14 118 12 [1,9,8,0,4,0,6,7,0,0,11,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x6d525281293911cc5162906),(1666,p 0x2a99294063182908)] ?_
  decide +kernel

theorem step38192 : Forces 14 118 11 [1,9,8,0,4,0,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72321⟩, True.intro⟩, step72322⟩, True.intro⟩, True.intro⟩, step72323⟩, step72324⟩, step72325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20572 : Forces 14 118 10 [1,9,8,0,4,0,6,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38192
  decide +kernel

theorem step20573 : Forces 14 118 10 [1,0,8,9,4,0,6,7,0,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step20574 : Forces 14 118 10 [1,0,8,0,4,9,6,7,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step20575 : Forces 14 118 10 [1,0,8,0,4,0,6,7,9,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20576 : Forces 14 118 10 [1,0,8,0,4,0,6,7,0,9,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20577 : Forces 14 118 10 [1,0,8,0,4,0,6,7,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a92940949c88e628b14830e1882),(1,p 0x2ea92940949c78c628b14830e1882)] ?_
  decide +kernel

theorem step10922 : Forces 14 118 9 [1,0,8,0,4,0,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20572⟩, True.intro⟩, step20573⟩, True.intro⟩, step20574⟩, True.intro⟩, True.intro⟩, step20575⟩, step20576⟩, step20577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10923 : Forces 14 118 9 [1,0,0,8,4,0,6,7,0,0,0,3,2] [] Required := by
  refine priced 9999 [(64,p 0xdb6d98940a49c992628931089a3082),(700,p 0xdb6d96940a49c99062873106962882),(191,p 0xdb6a94940949c89062873105962882),(383,p 0x36a92948631838a1082)] ?_
  decide +kernel

theorem step10924 : Forces 14 118 9 [1,0,0,0,4,8,6,7,0,0,0,3,2] [] Required := by
  refine priced 10000 [(189,p 0x6db6ca4a0524e25261e5962882),(377,p 0x6db64a4a0524e25261e5962882),(189,p 0x6db64a4a0524e25261e5922082),(94,p 0x36daa4a502527164922082),(189,p 0x36caa4a502527164922082),(377,p 0x36caa4a5025271648e1882),(94,p 0x36baa4a5025271648e1882),(378,p 0xa1082)] ?_
  decide +kernel

theorem step10925 : Forces 14 118 9 [1,0,0,0,4,0,6,7,8,0,0,3,2] [] Required := by
  refine priced 10001 [(71,p 0xdb66a92354816a39324c51e6962882),(709,p 0xdb66a922d4814a39324c51e6962882),(71,p 0xdb66a922d4814a39324c51e5962882),(142,p 0xd94a50f18c51638e1882),(142,p 0x36529418c61638e1882),(142,p 0x36529418c61238e1882),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step10926 : Forces 14 118 9 [1,0,0,0,4,0,6,7,0,8,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step10927 : Forces 14 118 9 [1,0,0,0,4,0,6,7,0,0,8,3,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step4660 : Forces 14 118 8 [1,0,0,0,4,0,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10921⟩, step10922⟩, step10923⟩, True.intro⟩, step10924⟩, True.intro⟩, True.intro⟩, step10925⟩, step10926⟩, step10927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10928 : Forces 14 118 9 [1,0,0,0,4,0,6,0,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839320c51e6962882),(2,p 0x1b6ca524a9283911cc51a4922082),(2,p 0x6ca528990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38193 : Forces 14 118 11 [1,8,0,0,4,0,6,0,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step72326 : Forces 14 118 12 [1,8,10,0,4,0,6,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72327 : Forces 14 118 12 [1,8,10,11,4,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step72328 : Forces 14 118 12 [1,8,10,0,4,11,6,0,7,0,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa495290712830941478c41852082902),(385,p 0xdb252924c841c2908),(384,p 0xdaa52924c841c2908)] ?_
  decide +kernel

theorem step72329 : Forces 14 118 12 [1,8,10,0,4,0,6,11,7,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step72330 : Forces 14 118 12 [1,8,10,0,4,0,6,0,7,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step119395 : Forces 14 118 13 [1,8,10,0,4,0,6,0,7,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step119396 : Forces 14 118 13 [1,8,10,12,4,0,6,0,7,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step119397 : Forces 14 118 13 [1,8,10,0,4,12,6,0,7,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step119398 : Forces 14 118 13 [1,8,10,0,4,0,6,12,7,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step119399 : Forces 14 118 13 [1,8,10,0,4,0,6,0,7,12,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step72331 : Forces 14 118 12 [1,8,10,0,4,0,6,0,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step119395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119396⟩, True.intro⟩, step119397⟩, True.intro⟩, step119398⟩, True.intro⟩, step119399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38194 : Forces 14 118 11 [1,8,10,0,4,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step72326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72327⟩, True.intro⟩, step72328⟩, True.intro⟩, step72329⟩, True.intro⟩, step72330⟩, step72331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38195 : Forces 14 118 11 [1,8,0,10,4,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6db35492a520e4c8314398834518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step38196 : Forces 14 118 11 [1,8,0,0,4,10,6,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(769,p 0x6db35492a520e250612828f34518828c2),(193,p 0x1b6cb524990838b1c318818c2),(576,p 0x1b54a524990838b1c318818c2)] ?_
  decide +kernel

theorem step38197 : Forces 14 118 11 [1,8,0,0,4,0,6,10,7,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628f2c518828c2),(1,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step38198 : Forces 14 118 11 [1,8,0,0,4,0,6,0,7,10,0,3,2] [] Required := by
  refine priced 10001 [(412,p 0x6cd5a86ad25ca41c992628f34518828c2),(103,p 0x6cd5a86ad25ca41c990628f34518828c2),(413,p 0x6cd5a86ad25ca41c990628f2c518828c2),(103,p 0x6cd5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step72332 : Forces 14 118 12 [1,8,0,0,4,0,6,0,7,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step119400 : Forces 14 118 13 [1,8,11,0,4,0,6,0,7,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step119401 : Forces 14 118 13 [1,8,11,12,4,0,6,0,7,0,10,3,2] [] Required := by
  refine priced 10003 [(1053,p 0x1b35492a4a0e4483143988),(526,p 0x14a51321071e318a),(1053,p 0x4210)] ?_
  decide +kernel

theorem step119402 : Forces 14 118 13 [1,8,11,0,4,12,6,0,7,0,10,3,2] [] Required := by
  refine priced 50 [(4,p 0xd9aa495290712830941478c41852082902),(1,p 0x365a924c941c2908),(2,p 0x2a52924c841c2908)] ?_
  decide +kernel

theorem step119403 : Forces 14 118 13 [1,8,11,0,4,0,6,12,7,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step119404 : Forces 14 118 13 [1,8,11,0,4,0,6,0,7,12,10,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step72333 : Forces 14 118 12 [1,8,11,0,4,0,6,0,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step119400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119401⟩, True.intro⟩, step119402⟩, True.intro⟩, step119403⟩, True.intro⟩, step119404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72334 : Forces 14 118 12 [1,8,0,11,4,0,6,0,7,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step72335 : Forces 14 118 12 [1,8,0,0,4,11,6,0,7,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step119405 : Forces 14 118 13 [1,8,0,0,4,0,6,11,7,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step170112 : Forces 14 118 15 [1,8,12,0,4,0,6,11,7,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step170113 : Forces 14 118 15 [1,8,12,14,4,0,6,11,7,0,10,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step170114 : Forces 14 118 15 [1,8,12,0,4,14,6,11,7,0,10,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step170115 : Forces 14 118 15 [1,8,12,0,4,0,6,11,7,14,10,3,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step153587 : Forces 14 118 14 [1,8,12,0,4,0,6,11,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step170112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170113⟩, True.intro⟩, step170114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119406 : Forces 14 118 13 [1,8,12,0,4,0,6,11,7,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step153587
  decide +kernel

theorem step119407 : Forces 14 118 13 [1,8,0,12,4,0,6,11,7,0,10,3,2] [] Required := by
  refine priced 11 [(1,p 0xd9aa48b520528e4c9314398834518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step119408 : Forces 14 118 13 [1,8,0,0,4,12,6,11,7,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step119409 : Forces 14 118 13 [1,8,0,0,4,0,6,11,7,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step72336 : Forces 14 118 12 [1,8,0,0,4,0,6,11,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step119405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119406⟩, step119407⟩, True.intro⟩, step119408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72337 : Forces 14 118 12 [1,8,0,0,4,0,6,0,7,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step38199 : Forces 14 118 11 [1,8,0,0,4,0,6,0,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step72332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72333⟩, step72334⟩, True.intro⟩, step72335⟩, True.intro⟩, step72336⟩, True.intro⟩, step72337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20578 : Forces 14 118 10 [1,8,0,0,4,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step38193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38194⟩, step38195⟩, True.intro⟩, step38196⟩, True.intro⟩, step38197⟩, True.intro⟩, step38198⟩, step38199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10929 : Forces 14 118 9 [1,8,0,0,4,0,6,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20578
  decide +kernel

theorem step20579 : Forces 14 118 10 [1,0,8,0,4,0,6,0,7,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72338 : Forces 14 118 12 [1,9,8,0,4,0,6,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72339 : Forces 14 118 12 [1,9,8,11,4,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step72340 : Forces 14 118 12 [1,9,8,0,4,11,6,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step72341 : Forces 14 118 12 [1,9,8,0,4,0,6,11,7,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step72342 : Forces 14 118 12 [1,9,8,0,4,0,6,0,7,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step119410 : Forces 14 118 13 [1,9,8,0,4,0,6,0,7,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step119411 : Forces 14 118 13 [1,9,8,12,4,0,6,0,7,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step119412 : Forces 14 118 13 [1,9,8,0,4,12,6,0,7,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step119413 : Forces 14 118 13 [1,9,8,0,4,0,6,12,7,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step119414 : Forces 14 118 13 [1,9,8,0,4,0,6,0,7,12,11,3,2] [] Required := by
  refine priced 10000 [(833,p 0x2a520e44831468a41852082902),(834,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step72343 : Forces 14 118 12 [1,9,8,0,4,0,6,0,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step119410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119411⟩, True.intro⟩, step119412⟩, True.intro⟩, step119413⟩, True.intro⟩, step119414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38200 : Forces 14 118 11 [1,9,8,0,4,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step72338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72339⟩, True.intro⟩, step72340⟩, True.intro⟩, step72341⟩, True.intro⟩, step72342⟩, step72343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20580 : Forces 14 118 10 [1,9,8,0,4,0,6,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38200
  decide +kernel

theorem step20581 : Forces 14 118 10 [1,0,8,9,4,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20582 : Forces 14 118 10 [1,0,8,0,4,9,6,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step20583 : Forces 14 118 10 [1,0,8,0,4,0,6,9,7,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20584 : Forces 14 118 10 [1,0,8,0,4,0,6,0,7,9,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step20585 : Forces 14 118 10 [1,0,8,0,4,0,6,0,7,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x3652924c941c78e628b14830e1882),(1,p 0x2e52924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step10930 : Forces 14 118 9 [1,0,8,0,4,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step20579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20580⟩, True.intro⟩, step20581⟩, True.intro⟩, step20582⟩, True.intro⟩, step20583⟩, True.intro⟩, step20584⟩, step20585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10931 : Forces 14 118 9 [1,0,0,8,4,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 10002 [(886,p 0xdb66a925ca41c99062873106962882),(127,p 0xdaa52924c941c88e62873105922082),(253,p 0x356b10840631838a1082)] ?_
  decide +kernel

theorem step10932 : Forces 14 118 9 [1,0,0,0,4,8,6,0,7,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a925ca41c4a0c21051e6962882),(1,p 0x36a94a49321071638e1882)] ?_
  decide +kernel

theorem step10933 : Forces 14 118 9 [1,0,0,0,4,0,6,8,7,0,0,3,2] [] Required := by
  refine priced 10001 [(71,p 0xdb66a92354816a39324c51e6962882),(709,p 0xdb66a922d4814a39324c51e6962882),(71,p 0xdb66a922d4814a39324c51e5962882),(142,p 0xd94a50f18c51638e1882),(142,p 0x36529418c61638e1882),(142,p 0x36529418c61238e1882),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step10934 : Forces 14 118 9 [1,0,0,0,4,0,6,0,7,8,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ab50d5a4b94839320c51e6962882),(217,p 0xd5ac990838f18c51238e1882)] ?_
  decide +kernel

theorem step10935 : Forces 14 118 9 [1,0,0,0,4,0,6,0,7,0,8,3,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524b94839324c51e6962882),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step4661 : Forces 14 118 8 [1,0,0,0,4,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step10928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10929⟩, step10930⟩, step10931⟩, True.intro⟩, step10932⟩, True.intro⟩, step10933⟩, True.intro⟩, step10934⟩, step10935⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
