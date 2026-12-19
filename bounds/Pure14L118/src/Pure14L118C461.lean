import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32316 : Forces 14 118 11 [1,3,0,0,8,0,6,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step60492 : Forces 14 118 12 [1,3,10,0,8,0,6,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step60493 : Forces 14 118 12 [1,3,10,11,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step104302 : Forces 14 118 13 [1,3,10,0,8,11,6,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step104303 : Forces 14 118 13 [1,3,10,12,8,11,6,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step104304 : Forces 14 118 13 [1,3,10,0,8,11,6,12,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step176518 : Forces 14 118 16 [1,3,10,0,8,11,6,0,9,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176519 : Forces 14 118 16 [1,3,10,15,8,11,6,0,9,12,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step176520 : Forces 14 118 16 [1,3,10,0,8,11,6,15,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step182473 : Forces 14 118 17 [1,3,10,0,8,11,6,0,9,12,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step182474 : Forces 14 118 17 [1,3,10,16,8,11,6,0,9,12,15,5,2] [] Required := by
  refine collision 2 5 9 13 34 ?_
  decide +kernel

theorem step182475 : Forces 14 118 17 [1,3,10,0,8,11,6,16,9,12,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step176521 : Forces 14 118 16 [1,3,10,0,8,11,6,0,9,12,15,5,2] [] Required := by
  refine splitGap ?_ step182473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166283 : Forces 14 118 15 [1,3,10,0,8,11,6,0,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step176518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176520⟩, True.intro⟩, True.intro⟩, step176521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144248 : Forces 14 118 14 [1,3,10,0,8,11,6,0,9,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166283
  decide +kernel

theorem step104305 : Forces 14 118 13 [1,3,10,0,8,11,6,0,9,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step144248
  decide +kernel

theorem step104306 : Forces 14 118 13 [1,3,10,0,8,11,6,0,9,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60494 : Forces 14 118 12 [1,3,10,0,8,11,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104304⟩, True.intro⟩, step104305⟩, step104306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104307 : Forces 14 118 13 [1,3,10,0,8,0,6,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step104308 : Forces 14 118 13 [1,3,10,12,8,0,6,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step104309 : Forces 14 118 13 [1,3,10,0,8,12,6,11,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step176522 : Forces 14 118 16 [1,3,10,0,8,0,6,11,9,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step182476 : Forces 14 118 17 [1,3,10,15,8,0,6,11,9,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a099062873103186),(2,p 0x366ad44473143188),(2,p 0x356b1e318a)] ?_
  decide +kernel

theorem step182477 : Forces 14 118 17 [1,3,10,15,8,16,6,11,9,12,0,5,2] [] Required := by
  refine collision 2 5 5 8 33 ?_
  decide +kernel

theorem step182478 : Forces 14 118 17 [1,3,10,15,8,0,6,11,9,12,16,5,2] [] Required := by
  refine collision 3 5 10 13 23 ?_
  decide +kernel

theorem step176523 : Forces 14 118 16 [1,3,10,15,8,0,6,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step182476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176524 : Forces 14 118 16 [1,3,10,0,8,15,6,11,9,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step176525 : Forces 14 118 16 [1,3,10,0,8,0,6,11,9,12,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step166284 : Forces 14 118 15 [1,3,10,0,8,0,6,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step176522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176523⟩, True.intro⟩, step176524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144249 : Forces 14 118 14 [1,3,10,0,8,0,6,11,9,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166284
  decide +kernel

theorem step104310 : Forces 14 118 13 [1,3,10,0,8,0,6,11,9,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step144249
  decide +kernel

theorem step104311 : Forces 14 118 13 [1,3,10,0,8,0,6,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60495 : Forces 14 118 12 [1,3,10,0,8,0,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104308⟩, True.intro⟩, step104309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104310⟩, step104311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104312 : Forces 14 118 13 [1,3,10,0,8,0,6,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step104313 : Forces 14 118 13 [1,3,10,12,8,0,6,0,9,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step104314 : Forces 14 118 13 [1,3,10,0,8,12,6,0,9,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step176526 : Forces 14 118 16 [1,3,10,0,8,0,6,12,9,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step182479 : Forces 14 118 17 [1,3,10,15,8,0,6,12,9,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a099062873103186),(2,p 0x366ad44473143188),(2,p 0x356b1e318a)] ?_
  decide +kernel

theorem step185532 : Forces 14 118 18 [1,3,10,15,8,16,6,12,9,11,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad0),(2,p 0x366ad4),(2,p 0x6ad6)] ?_
  decide +kernel

theorem step185533 : Forces 14 118 18 [1,3,10,15,8,16,6,12,9,11,17,5,2] [] Required := by
  refine collision 4 6 10 13 24 ?_
  decide +kernel

theorem step182480 : Forces 14 118 17 [1,3,10,15,8,16,6,12,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step185532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182481 : Forces 14 118 17 [1,3,10,15,8,0,6,12,9,11,16,5,2] [] Required := by
  refine collision 3 5 10 13 23 ?_
  decide +kernel

theorem step176527 : Forces 14 118 16 [1,3,10,15,8,0,6,12,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step182479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176528 : Forces 14 118 16 [1,3,10,0,8,15,6,12,9,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step176529 : Forces 14 118 16 [1,3,10,0,8,0,6,12,9,11,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step166285 : Forces 14 118 15 [1,3,10,0,8,0,6,12,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step176526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176527⟩, True.intro⟩, step176528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144250 : Forces 14 118 14 [1,3,10,0,8,0,6,12,9,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166285
  decide +kernel

theorem step104315 : Forces 14 118 13 [1,3,10,0,8,0,6,12,9,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step144250
  decide +kernel

theorem step176530 : Forces 14 118 16 [1,3,10,0,8,0,6,0,9,11,12,5,2] [15] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step176531 : Forces 14 118 16 [1,3,10,15,8,0,6,0,9,11,12,5,2] [] Required := by
  refine collision 1 4 9 12 28 ?_
  decide +kernel

theorem step176532 : Forces 14 118 16 [1,3,10,0,8,15,6,0,9,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step176533 : Forces 14 118 16 [1,3,10,0,8,0,6,15,9,11,12,5,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step166286 : Forces 14 118 15 [1,3,10,0,8,0,6,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step176530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176531⟩, True.intro⟩, step176532⟩, True.intro⟩, step176533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144251 : Forces 14 118 14 [1,3,10,0,8,0,6,0,9,11,12,5,2] [] Required := by
  refine advance 0 3 ?_ step166286
  decide +kernel

theorem step104316 : Forces 14 118 13 [1,3,10,0,8,0,6,0,9,11,12,5,2] [] Required := by
  refine advance 1 3 ?_ step144251
  decide +kernel

theorem step60496 : Forces 14 118 12 [1,3,10,0,8,0,6,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step104312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104313⟩, True.intro⟩, step104314⟩, True.intro⟩, step104315⟩, True.intro⟩, True.intro⟩, step104316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60497 : Forces 14 118 12 [1,3,10,0,8,0,6,0,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step32317 : Forces 14 118 11 [1,3,10,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step60492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60493⟩, True.intro⟩, step60494⟩, True.intro⟩, step60495⟩, True.intro⟩, step60496⟩, step60497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60498 : Forces 14 118 12 [1,3,0,10,8,0,6,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step60499 : Forces 14 118 12 [1,3,11,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step104317 : Forces 14 118 13 [1,3,0,10,8,11,6,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step104318 : Forces 14 118 13 [1,3,12,10,8,11,6,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step104319 : Forces 14 118 13 [1,3,0,10,8,11,6,12,9,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step104320 : Forces 14 118 13 [1,3,0,10,8,11,6,0,9,12,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab4952907128308414420834518828c2),(527,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104321 : Forces 14 118 13 [1,3,0,10,8,11,6,0,9,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60500 : Forces 14 118 12 [1,3,0,10,8,11,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104319⟩, True.intro⟩, step104320⟩, step104321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104322 : Forces 14 118 13 [1,3,0,10,8,0,6,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step104323 : Forces 14 118 13 [1,3,12,10,8,0,6,11,9,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step104324 : Forces 14 118 13 [1,3,0,10,8,12,6,11,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step104325 : Forces 14 118 13 [1,3,0,10,8,0,6,11,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step104326 : Forces 14 118 13 [1,3,0,10,8,0,6,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60501 : Forces 14 118 12 [1,3,0,10,8,0,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104323⟩, True.intro⟩, True.intro⟩, step104324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104325⟩, step104326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60502 : Forces 14 118 12 [1,3,0,10,8,0,6,0,9,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step60503 : Forces 14 118 12 [1,3,0,10,8,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32318 : Forces 14 118 11 [1,3,0,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step60498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60499⟩, True.intro⟩, True.intro⟩, step60500⟩, True.intro⟩, step60501⟩, True.intro⟩, step60502⟩, step60503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60504 : Forces 14 118 12 [1,3,0,0,8,10,6,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step104327 : Forces 14 118 13 [1,3,11,0,8,10,6,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step104328 : Forces 14 118 13 [1,3,11,12,8,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step104329 : Forces 14 118 13 [1,3,11,0,8,10,6,12,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step144252 : Forces 14 118 14 [1,3,11,0,8,10,6,0,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step144253 : Forces 14 118 14 [1,3,11,13,8,10,6,0,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step185534 : Forces 14 118 18 [1,3,11,0,8,10,6,13,9,12,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185535 : Forces 14 118 18 [1,3,11,17,8,10,6,13,9,12,0,5,2] [] Required := by
  refine collision 0 5 6 10 40 ?_
  decide +kernel

theorem step185536 : Forces 14 118 18 [1,3,11,0,8,10,6,13,9,12,17,5,2] [] Required := by
  refine collision 4 7 10 13 24 ?_
  decide +kernel

theorem step182482 : Forces 14 118 17 [1,3,11,0,8,10,6,13,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step185534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176534 : Forces 14 118 16 [1,3,11,0,8,10,6,13,9,12,0,5,2] [] Required := by
  refine advance 5 7 ?_ step182482
  decide +kernel

theorem step166287 : Forces 14 118 15 [1,3,11,0,8,10,6,13,9,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176534
  decide +kernel

theorem step144254 : Forces 14 118 14 [1,3,11,0,8,10,6,13,9,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166287
  decide +kernel

theorem step144255 : Forces 14 118 14 [1,3,11,0,8,10,6,0,9,12,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step104330 : Forces 14 118 13 [1,3,11,0,8,10,6,0,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step144252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144254⟩, True.intro⟩, True.intro⟩, step144255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104331 : Forces 14 118 13 [1,3,11,0,8,10,6,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step60505 : Forces 14 118 12 [1,3,11,0,8,10,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104329⟩, True.intro⟩, step104330⟩, step104331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104332 : Forces 14 118 13 [1,3,0,11,8,10,6,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step104333 : Forces 14 118 13 [1,3,12,11,8,10,6,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step104334 : Forces 14 118 13 [1,3,0,11,8,10,6,12,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step104335 : Forces 14 118 13 [1,3,0,11,8,10,6,0,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104336 : Forces 14 118 13 [1,3,0,11,8,10,6,0,9,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60506 : Forces 14 118 12 [1,3,0,11,8,10,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104334⟩, True.intro⟩, step104335⟩, step104336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104337 : Forces 14 118 13 [1,3,0,0,8,10,6,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step104338 : Forces 14 118 13 [1,3,12,0,8,10,6,11,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step104339 : Forces 14 118 13 [1,3,0,12,8,10,6,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step144256 : Forces 14 118 14 [1,3,0,0,8,10,6,11,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144257 : Forces 14 118 14 [1,3,13,0,8,10,6,11,9,12,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144258 : Forces 14 118 14 [1,3,0,13,8,10,6,11,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144259 : Forces 14 118 14 [1,3,0,0,8,10,6,11,9,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104340 : Forces 14 118 13 [1,3,0,0,8,10,6,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step144256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144257⟩, step144258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104341 : Forces 14 118 13 [1,3,0,0,8,10,6,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60507 : Forces 14 118 12 [1,3,0,0,8,10,6,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104338⟩, step104339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104340⟩, step104341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104342 : Forces 14 118 13 [1,3,0,0,8,10,6,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step104343 : Forces 14 118 13 [1,3,12,0,8,10,6,0,9,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step104344 : Forces 14 118 13 [1,3,0,12,8,10,6,0,9,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step104345 : Forces 14 118 13 [1,3,0,0,8,10,6,12,9,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step144260 : Forces 14 118 14 [1,3,0,0,8,10,6,0,9,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step144261 : Forces 14 118 14 [1,3,13,0,8,10,6,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144262 : Forces 14 118 14 [1,3,0,13,8,10,6,0,9,11,12,5,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step144263 : Forces 14 118 14 [1,3,0,0,8,10,6,13,9,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step104346 : Forces 14 118 13 [1,3,0,0,8,10,6,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step144260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144261⟩, step144262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60508 : Forces 14 118 12 [1,3,0,0,8,10,6,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step104342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104343⟩, step104344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104345⟩, True.intro⟩, True.intro⟩, step104346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60509 : Forces 14 118 12 [1,3,0,0,8,10,6,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32319 : Forces 14 118 11 [1,3,0,0,8,10,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step60504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60505⟩, step60506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60507⟩, True.intro⟩, step60508⟩, step60509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60510 : Forces 14 118 12 [1,3,0,0,8,0,6,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step104347 : Forces 14 118 13 [1,3,11,0,8,0,6,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step104348 : Forces 14 118 13 [1,3,11,12,8,0,6,10,9,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b6ca52452904473143188)] ?_
  decide +kernel

theorem step104349 : Forces 14 118 13 [1,3,11,0,8,12,6,10,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step144264 : Forces 14 118 14 [1,3,11,0,8,0,6,10,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step144265 : Forces 14 118 14 [1,3,11,13,8,0,6,10,9,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144266 : Forces 14 118 14 [1,3,11,0,8,13,6,10,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step144267 : Forces 14 118 14 [1,3,11,0,8,0,6,10,9,12,13,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step104350 : Forces 14 118 13 [1,3,11,0,8,0,6,10,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step144264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144265⟩, True.intro⟩, step144266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104351 : Forces 14 118 13 [1,3,11,0,8,0,6,10,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60511 : Forces 14 118 12 [1,3,11,0,8,0,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step104347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104348⟩, True.intro⟩, step104349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104350⟩, step104351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60512 : Forces 14 118 12 [1,3,0,11,8,0,6,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step60513 : Forces 14 118 12 [1,3,0,0,8,11,6,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step104352 : Forces 14 118 13 [1,3,0,0,8,0,6,10,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step104353 : Forces 14 118 13 [1,3,12,0,8,0,6,10,9,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step104354 : Forces 14 118 13 [1,3,0,12,8,0,6,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step104355 : Forces 14 118 13 [1,3,0,0,8,12,6,10,9,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step104356 : Forces 14 118 13 [1,3,0,0,8,0,6,10,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60514 : Forces 14 118 12 [1,3,0,0,8,0,6,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step104352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104353⟩, step104354⟩, True.intro⟩, step104355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60515 : Forces 14 118 12 [1,3,0,0,8,0,6,10,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32320 : Forces 14 118 11 [1,3,0,0,8,0,6,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step60510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60511⟩, step60512⟩, True.intro⟩, step60513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60514⟩, step60515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60516 : Forces 14 118 12 [1,3,0,0,8,0,6,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step104357 : Forces 14 118 13 [1,3,11,0,8,0,6,0,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step104358 : Forces 14 118 13 [1,3,11,12,8,0,6,0,9,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a4a0e4473143188)] ?_
  decide +kernel

theorem step144268 : Forces 14 118 14 [1,3,11,0,8,12,6,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step144269 : Forces 14 118 14 [1,3,11,13,8,12,6,0,9,10,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a948389418420a),(715,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step144270 : Forces 14 118 14 [1,3,11,0,8,12,6,13,9,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step144271 : Forces 14 118 14 [1,3,11,0,8,12,6,0,9,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104359 : Forces 14 118 13 [1,3,11,0,8,12,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step144268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144270⟩, True.intro⟩, True.intro⟩, step144271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144272 : Forces 14 118 14 [1,3,11,0,8,0,6,12,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step144273 : Forces 14 118 14 [1,3,11,13,8,0,6,12,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144274 : Forces 14 118 14 [1,3,11,0,8,13,6,12,9,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step144275 : Forces 14 118 14 [1,3,11,0,8,0,6,12,9,10,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step104360 : Forces 14 118 13 [1,3,11,0,8,0,6,12,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step144272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144273⟩, True.intro⟩, step144274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104361 : Forces 14 118 13 [1,3,11,0,8,0,6,0,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60517 : Forces 14 118 12 [1,3,11,0,8,0,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step104357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104358⟩, True.intro⟩, step104359⟩, True.intro⟩, step104360⟩, True.intro⟩, True.intro⟩, step104361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60518 : Forces 14 118 12 [1,3,0,11,8,0,6,0,9,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step60519 : Forces 14 118 12 [1,3,0,0,8,11,6,0,9,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step104362 : Forces 14 118 13 [1,3,0,0,8,0,6,11,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step144276 : Forces 14 118 14 [1,3,12,0,8,0,6,11,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step144277 : Forces 14 118 14 [1,3,12,13,8,0,6,11,9,10,0,5,2] [] Required := by
  refine collision 1 5 6 10 36 ?_
  decide +kernel

theorem step144278 : Forces 14 118 14 [1,3,12,0,8,13,6,11,9,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step144279 : Forces 14 118 14 [1,3,12,0,8,0,6,11,9,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104363 : Forces 14 118 13 [1,3,12,0,8,0,6,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step144276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144277⟩, True.intro⟩, step144278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104364 : Forces 14 118 13 [1,3,0,12,8,0,6,11,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step104365 : Forces 14 118 13 [1,3,0,0,8,12,6,11,9,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step104366 : Forces 14 118 13 [1,3,0,0,8,0,6,11,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60520 : Forces 14 118 12 [1,3,0,0,8,0,6,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step104362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104363⟩, step104364⟩, True.intro⟩, step104365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104367 : Forces 14 118 13 [1,3,0,0,8,0,6,0,9,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step104368 : Forces 14 118 13 [1,3,12,0,8,0,6,0,9,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step104369 : Forces 14 118 13 [1,3,0,12,8,0,6,0,9,10,11,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step104370 : Forces 14 118 13 [1,3,0,0,8,12,6,0,9,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step104371 : Forces 14 118 13 [1,3,0,0,8,0,6,12,9,10,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step60521 : Forces 14 118 12 [1,3,0,0,8,0,6,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step104367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104368⟩, step104369⟩, True.intro⟩, step104370⟩, True.intro⟩, step104371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32321 : Forces 14 118 11 [1,3,0,0,8,0,6,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step60516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60517⟩, step60518⟩, True.intro⟩, step60519⟩, True.intro⟩, step60520⟩, True.intro⟩, True.intro⟩, step60521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60522 : Forces 14 118 12 [1,3,0,0,8,0,6,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step60523 : Forces 14 118 12 [1,3,11,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step104372 : Forces 14 118 13 [1,3,0,11,8,0,6,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104373 : Forces 14 118 13 [1,3,12,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step144280 : Forces 14 118 14 [1,3,0,11,8,12,6,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144281 : Forces 14 118 14 [1,3,13,11,8,12,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144282 : Forces 14 118 14 [1,3,0,11,8,12,6,13,9,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step144283 : Forces 14 118 14 [1,3,0,11,8,12,6,0,9,13,10,5,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step104374 : Forces 14 118 13 [1,3,0,11,8,12,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step144280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144282⟩, True.intro⟩, step144283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144284 : Forces 14 118 14 [1,3,0,11,8,0,6,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144285 : Forces 14 118 14 [1,3,13,11,8,0,6,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144286 : Forces 14 118 14 [1,3,0,11,8,13,6,12,9,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144287 : Forces 14 118 14 [1,3,0,11,8,0,6,12,9,13,10,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step104375 : Forces 14 118 13 [1,3,0,11,8,0,6,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step144284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144285⟩, True.intro⟩, True.intro⟩, step144286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104376 : Forces 14 118 13 [1,3,0,11,8,0,6,0,9,12,10,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step60524 : Forces 14 118 12 [1,3,0,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step104372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104373⟩, True.intro⟩, True.intro⟩, step104374⟩, True.intro⟩, step104375⟩, True.intro⟩, step104376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60525 : Forces 14 118 12 [1,3,0,0,8,11,6,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step60526 : Forces 14 118 12 [1,3,0,0,8,0,6,11,9,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step104377 : Forces 14 118 13 [1,3,0,0,8,0,6,0,9,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step104378 : Forces 14 118 13 [1,3,12,0,8,0,6,0,9,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step104379 : Forces 14 118 13 [1,3,0,12,8,0,6,0,9,11,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step104380 : Forces 14 118 13 [1,3,0,0,8,12,6,0,9,11,10,5,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step104381 : Forces 14 118 13 [1,3,0,0,8,0,6,12,9,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step60527 : Forces 14 118 12 [1,3,0,0,8,0,6,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step104377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104378⟩, step104379⟩, True.intro⟩, step104380⟩, True.intro⟩, step104381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32322 : Forces 14 118 11 [1,3,0,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step60522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60523⟩, step60524⟩, True.intro⟩, step60525⟩, True.intro⟩, step60526⟩, True.intro⟩, step60527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17437 : Forces 14 118 10 [1,3,0,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step32316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32317⟩, step32318⟩, True.intro⟩, step32319⟩, True.intro⟩, step32320⟩, True.intro⟩, step32321⟩, step32322⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
