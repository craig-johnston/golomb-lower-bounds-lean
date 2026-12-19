import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32477 : Forces 14 118 11 [1,3,0,0,0,9,6,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step32478 : Forces 14 118 11 [1,3,10,0,0,9,6,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step61098 : Forces 14 118 12 [1,3,0,10,0,9,6,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step61099 : Forces 14 118 12 [1,3,11,10,0,9,6,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step105526 : Forces 14 118 13 [1,3,0,10,11,9,6,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step105527 : Forces 14 118 13 [1,3,12,10,11,9,6,0,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step145322 : Forces 14 118 14 [1,3,0,10,11,9,6,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145323 : Forces 14 118 14 [1,3,13,10,11,9,6,12,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step145324 : Forces 14 118 14 [1,3,0,10,11,9,6,12,13,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step145325 : Forces 14 118 14 [1,3,0,10,11,9,6,12,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step105528 : Forces 14 118 13 [1,3,0,10,11,9,6,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145324⟩, True.intro⟩, step145325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105529 : Forces 14 118 13 [1,3,0,10,11,9,6,0,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step105530 : Forces 14 118 13 [1,3,0,10,11,9,6,0,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step61100 : Forces 14 118 12 [1,3,0,10,11,9,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105528⟩, step105529⟩, True.intro⟩, step105530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105531 : Forces 14 118 13 [1,3,0,10,0,9,6,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step105532 : Forces 14 118 13 [1,3,12,10,0,9,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step145326 : Forces 14 118 14 [1,3,0,10,12,9,6,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145327 : Forces 14 118 14 [1,3,13,10,12,9,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145328 : Forces 14 118 14 [1,3,0,10,12,9,6,11,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145329 : Forces 14 118 14 [1,3,0,10,12,9,6,11,0,8,13,5,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step105533 : Forces 14 118 13 [1,3,0,10,12,9,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145328⟩, True.intro⟩, step145329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145330 : Forces 14 118 14 [1,3,0,10,0,9,6,11,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145331 : Forces 14 118 14 [1,3,13,10,0,9,6,11,12,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step145332 : Forces 14 118 14 [1,3,0,10,13,9,6,11,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step145333 : Forces 14 118 14 [1,3,0,10,0,9,6,11,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105534 : Forces 14 118 13 [1,3,0,10,0,9,6,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step145330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145331⟩, True.intro⟩, step145332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105535 : Forces 14 118 13 [1,3,0,10,0,9,6,11,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61101 : Forces 14 118 12 [1,3,0,10,0,9,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105532⟩, True.intro⟩, step105533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105534⟩, True.intro⟩, step105535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105536 : Forces 14 118 13 [1,3,0,10,0,9,6,0,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105537 : Forces 14 118 13 [1,3,12,10,0,9,6,0,11,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step105538 : Forces 14 118 13 [1,3,0,10,12,9,6,0,11,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step145334 : Forces 14 118 14 [1,3,0,10,0,9,6,12,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145335 : Forces 14 118 14 [1,3,13,10,0,9,6,12,11,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step145336 : Forces 14 118 14 [1,3,0,10,13,9,6,12,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step145337 : Forces 14 118 14 [1,3,0,10,0,9,6,12,11,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step105539 : Forces 14 118 13 [1,3,0,10,0,9,6,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step145334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145335⟩, True.intro⟩, step145336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105540 : Forces 14 118 13 [1,3,0,10,0,9,6,0,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61102 : Forces 14 118 12 [1,3,0,10,0,9,6,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step105536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105537⟩, True.intro⟩, step105538⟩, True.intro⟩, True.intro⟩, step105539⟩, True.intro⟩, True.intro⟩, step105540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61103 : Forces 14 118 12 [1,3,0,10,0,9,6,0,0,8,11,5,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step32479 : Forces 14 118 11 [1,3,0,10,0,9,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step61098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61099⟩, True.intro⟩, step61100⟩, True.intro⟩, True.intro⟩, step61101⟩, step61102⟩, True.intro⟩, step61103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61104 : Forces 14 118 12 [1,3,0,0,10,9,6,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step61105 : Forces 14 118 12 [1,3,11,0,10,9,6,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step105541 : Forces 14 118 13 [1,3,0,11,10,9,6,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step105542 : Forces 14 118 13 [1,3,12,11,10,9,6,0,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step145338 : Forces 14 118 14 [1,3,0,11,10,9,6,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145339 : Forces 14 118 14 [1,3,13,11,10,9,6,12,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step145340 : Forces 14 118 14 [1,3,0,11,10,9,6,12,13,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step145341 : Forces 14 118 14 [1,3,0,11,10,9,6,12,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step105543 : Forces 14 118 13 [1,3,0,11,10,9,6,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145340⟩, True.intro⟩, step145341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105544 : Forces 14 118 13 [1,3,0,11,10,9,6,0,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105545 : Forces 14 118 13 [1,3,0,11,10,9,6,0,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61106 : Forces 14 118 12 [1,3,0,11,10,9,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105543⟩, step105544⟩, True.intro⟩, step105545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105546 : Forces 14 118 13 [1,3,0,0,10,9,6,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step105547 : Forces 14 118 13 [1,3,12,0,10,9,6,11,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step145342 : Forces 14 118 14 [1,3,0,12,10,9,6,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145343 : Forces 14 118 14 [1,3,13,12,10,9,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step166370 : Forces 14 118 15 [1,3,0,12,10,9,6,11,13,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166371 : Forces 14 118 15 [1,3,14,12,10,9,6,11,13,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step166372 : Forces 14 118 15 [1,3,0,12,10,9,6,11,13,8,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step145344 : Forces 14 118 14 [1,3,0,12,10,9,6,11,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step166370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145345 : Forces 14 118 14 [1,3,0,12,10,9,6,11,0,8,13,5,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step105548 : Forces 14 118 13 [1,3,0,12,10,9,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145344⟩, True.intro⟩, step145345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145346 : Forces 14 118 14 [1,3,0,0,10,9,6,11,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step145347 : Forces 14 118 14 [1,3,13,0,10,9,6,11,12,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145348 : Forces 14 118 14 [1,3,0,13,10,9,6,11,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step145349 : Forces 14 118 14 [1,3,0,0,10,9,6,11,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105549 : Forces 14 118 13 [1,3,0,0,10,9,6,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step145346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145347⟩, step145348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105550 : Forces 14 118 13 [1,3,0,0,10,9,6,11,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61107 : Forces 14 118 12 [1,3,0,0,10,9,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105547⟩, step105548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105549⟩, True.intro⟩, step105550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61108 : Forces 14 118 12 [1,3,0,0,10,9,6,0,11,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step61109 : Forces 14 118 12 [1,3,0,0,10,9,6,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step32480 : Forces 14 118 11 [1,3,0,0,10,9,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step61104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61105⟩, step61106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61107⟩, step61108⟩, True.intro⟩, step61109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61110 : Forces 14 118 12 [1,3,0,0,0,9,6,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step61111 : Forces 14 118 12 [1,3,11,0,0,9,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step105551 : Forces 14 118 13 [1,3,0,11,0,9,6,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step105552 : Forces 14 118 13 [1,3,12,11,0,9,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145350 : Forces 14 118 14 [1,3,0,11,12,9,6,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145351 : Forces 14 118 14 [1,3,13,11,12,9,6,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145352 : Forces 14 118 14 [1,3,0,11,12,9,6,10,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145353 : Forces 14 118 14 [1,3,0,11,12,9,6,10,0,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step105553 : Forces 14 118 13 [1,3,0,11,12,9,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145352⟩, True.intro⟩, step145353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145354 : Forces 14 118 14 [1,3,0,11,0,9,6,10,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145355 : Forces 14 118 14 [1,3,13,11,0,9,6,10,12,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step145356 : Forces 14 118 14 [1,3,0,11,13,9,6,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step145357 : Forces 14 118 14 [1,3,0,11,0,9,6,10,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105554 : Forces 14 118 13 [1,3,0,11,0,9,6,10,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step145354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145355⟩, True.intro⟩, step145356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105555 : Forces 14 118 13 [1,3,0,11,0,9,6,10,0,8,12,5,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step61112 : Forces 14 118 12 [1,3,0,11,0,9,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105552⟩, True.intro⟩, step105553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105554⟩, True.intro⟩, step105555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105556 : Forces 14 118 13 [1,3,0,0,11,9,6,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step105557 : Forces 14 118 13 [1,3,12,0,11,9,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145358 : Forces 14 118 14 [1,3,0,12,11,9,6,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145359 : Forces 14 118 14 [1,3,13,12,11,9,6,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145360 : Forces 14 118 14 [1,3,0,12,11,9,6,10,13,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step145361 : Forces 14 118 14 [1,3,0,12,11,9,6,10,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step105558 : Forces 14 118 13 [1,3,0,12,11,9,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145360⟩, True.intro⟩, step145361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105559 : Forces 14 118 13 [1,3,0,0,11,9,6,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step105560 : Forces 14 118 13 [1,3,0,0,11,9,6,10,0,8,12,5,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step61113 : Forces 14 118 12 [1,3,0,0,11,9,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105557⟩, step105558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105559⟩, True.intro⟩, step105560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105561 : Forces 14 118 13 [1,3,0,0,0,9,6,10,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step105562 : Forces 14 118 13 [1,3,12,0,0,9,6,10,11,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145362 : Forces 14 118 14 [1,3,0,12,0,9,6,10,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145363 : Forces 14 118 14 [1,3,13,12,0,9,6,10,11,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step145364 : Forces 14 118 14 [1,3,0,12,13,9,6,10,11,8,0,5,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step145365 : Forces 14 118 14 [1,3,0,12,0,9,6,10,11,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step105563 : Forces 14 118 13 [1,3,0,12,0,9,6,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step145362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145363⟩, True.intro⟩, step145364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105564 : Forces 14 118 13 [1,3,0,0,12,9,6,10,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step105565 : Forces 14 118 13 [1,3,0,0,0,9,6,10,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61114 : Forces 14 118 12 [1,3,0,0,0,9,6,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step105561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105562⟩, step105563⟩, step105564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61115 : Forces 14 118 12 [1,3,0,0,0,9,6,10,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32481 : Forces 14 118 11 [1,3,0,0,0,9,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step61110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61111⟩, step61112⟩, step61113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61114⟩, True.intro⟩, step61115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61116 : Forces 14 118 12 [1,3,0,0,0,9,6,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step61117 : Forces 14 118 12 [1,3,11,0,0,9,6,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step105566 : Forces 14 118 13 [1,3,0,11,0,9,6,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105567 : Forces 14 118 13 [1,3,12,11,0,9,6,0,10,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step105568 : Forces 14 118 13 [1,3,0,11,12,9,6,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105569 : Forces 14 118 13 [1,3,0,11,0,9,6,12,10,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step105570 : Forces 14 118 13 [1,3,0,11,0,9,6,0,10,8,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step61118 : Forces 14 118 12 [1,3,0,11,0,9,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step105566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105567⟩, True.intro⟩, step105568⟩, True.intro⟩, True.intro⟩, step105569⟩, True.intro⟩, True.intro⟩, step105570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105571 : Forces 14 118 13 [1,3,0,0,11,9,6,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step105572 : Forces 14 118 13 [1,3,12,0,11,9,6,0,10,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step105573 : Forces 14 118 13 [1,3,0,12,11,9,6,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step105574 : Forces 14 118 13 [1,3,0,0,11,9,6,12,10,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step105575 : Forces 14 118 13 [1,3,0,0,11,9,6,0,10,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step61119 : Forces 14 118 12 [1,3,0,0,11,9,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step105571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105572⟩, step105573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105574⟩, True.intro⟩, True.intro⟩, step105575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105576 : Forces 14 118 13 [1,3,0,0,0,9,6,11,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step105577 : Forces 14 118 13 [1,3,12,0,0,9,6,11,10,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step145366 : Forces 14 118 14 [1,3,0,12,0,9,6,11,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145367 : Forces 14 118 14 [1,3,13,12,0,9,6,11,10,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step145368 : Forces 14 118 14 [1,3,0,12,13,9,6,11,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step145369 : Forces 14 118 14 [1,3,0,12,0,9,6,11,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step105578 : Forces 14 118 13 [1,3,0,12,0,9,6,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step145366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145367⟩, True.intro⟩, step145368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105579 : Forces 14 118 13 [1,3,0,0,12,9,6,11,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step105580 : Forces 14 118 13 [1,3,0,0,0,9,6,11,10,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61120 : Forces 14 118 12 [1,3,0,0,0,9,6,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step105576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105577⟩, step105578⟩, step105579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61121 : Forces 14 118 12 [1,3,0,0,0,9,6,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32482 : Forces 14 118 11 [1,3,0,0,0,9,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step61116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61117⟩, step61118⟩, step61119⟩, True.intro⟩, True.intro⟩, step61120⟩, True.intro⟩, True.intro⟩, step61121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32483 : Forces 14 118 11 [1,3,0,0,0,9,6,0,0,8,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step17468 : Forces 14 118 10 [1,3,0,0,0,9,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32478⟩, step32479⟩, step32480⟩, True.intro⟩, True.intro⟩, step32481⟩, step32482⟩, True.intro⟩, step32483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32484 : Forces 14 118 11 [1,3,0,0,0,0,6,9,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step32485 : Forces 14 118 11 [1,3,10,0,0,0,6,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c89e58841842082102),(1666,p 0x94a46962108)] ?_
  decide +kernel

theorem step61122 : Forces 14 118 12 [1,3,0,10,0,0,6,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step61123 : Forces 14 118 12 [1,3,11,10,0,0,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step105581 : Forces 14 118 13 [1,3,0,10,11,0,6,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step105582 : Forces 14 118 13 [1,3,12,10,11,0,6,9,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145370 : Forces 14 118 14 [1,3,0,10,11,12,6,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145371 : Forces 14 118 14 [1,3,13,10,11,12,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step145372 : Forces 14 118 14 [1,3,0,10,11,12,6,9,13,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step145373 : Forces 14 118 14 [1,3,0,10,11,12,6,9,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step105583 : Forces 14 118 13 [1,3,0,10,11,12,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145372⟩, True.intro⟩, step145373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105584 : Forces 14 118 13 [1,3,0,10,11,0,6,9,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step145374 : Forces 14 118 14 [1,3,0,10,11,0,6,9,0,8,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145375 : Forces 14 118 14 [1,3,13,10,11,0,6,9,0,8,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step145376 : Forces 14 118 14 [1,3,0,10,11,13,6,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step145377 : Forces 14 118 14 [1,3,0,10,11,0,6,9,13,8,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step105585 : Forces 14 118 13 [1,3,0,10,11,0,6,9,0,8,12,5,2] [] Required := by
  refine splitGap ?_ step145374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145375⟩, True.intro⟩, True.intro⟩, step145376⟩, True.intro⟩, True.intro⟩, step145377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61124 : Forces 14 118 12 [1,3,0,10,11,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105582⟩, True.intro⟩, True.intro⟩, step105583⟩, True.intro⟩, True.intro⟩, step105584⟩, True.intro⟩, step105585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105586 : Forces 14 118 13 [1,3,0,10,0,11,6,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step105587 : Forces 14 118 13 [1,3,12,10,0,11,6,9,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145378 : Forces 14 118 14 [1,3,0,10,12,11,6,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145379 : Forces 14 118 14 [1,3,13,10,12,11,6,9,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step145380 : Forces 14 118 14 [1,3,0,10,12,11,6,9,13,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step145381 : Forces 14 118 14 [1,3,0,10,12,11,6,9,0,8,13,5,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step105588 : Forces 14 118 13 [1,3,0,10,12,11,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145380⟩, True.intro⟩, step145381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145382 : Forces 14 118 14 [1,3,0,10,0,11,6,9,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145383 : Forces 14 118 14 [1,3,13,10,0,11,6,9,12,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step166373 : Forces 14 118 15 [1,3,0,10,13,11,6,9,12,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step166374 : Forces 14 118 15 [1,3,14,10,13,11,6,9,12,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step166375 : Forces 14 118 15 [1,3,0,10,13,11,6,9,12,8,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step145384 : Forces 14 118 14 [1,3,0,10,13,11,6,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step166373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145385 : Forces 14 118 14 [1,3,0,10,0,11,6,9,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105589 : Forces 14 118 13 [1,3,0,10,0,11,6,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step145382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145383⟩, True.intro⟩, step145384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105590 : Forces 14 118 13 [1,3,0,10,0,11,6,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61125 : Forces 14 118 12 [1,3,0,10,0,11,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105587⟩, True.intro⟩, step105588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105589⟩, True.intro⟩, step105590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105591 : Forces 14 118 13 [1,3,0,10,0,0,6,9,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step105592 : Forces 14 118 13 [1,3,12,10,0,0,6,9,11,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step105593 : Forces 14 118 13 [1,3,0,10,12,0,6,9,11,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step145386 : Forces 14 118 14 [1,3,0,10,0,12,6,9,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145387 : Forces 14 118 14 [1,3,13,10,0,12,6,9,11,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step145388 : Forces 14 118 14 [1,3,0,10,13,12,6,9,11,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step145389 : Forces 14 118 14 [1,3,0,10,0,12,6,9,11,8,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step105594 : Forces 14 118 13 [1,3,0,10,0,12,6,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step145386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145387⟩, True.intro⟩, step145388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105595 : Forces 14 118 13 [1,3,0,10,0,0,6,9,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61126 : Forces 14 118 12 [1,3,0,10,0,0,6,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step105591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105592⟩, True.intro⟩, step105593⟩, step105594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105596 : Forces 14 118 13 [1,3,0,10,0,0,6,9,0,8,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step105597 : Forces 14 118 13 [1,3,12,10,0,0,6,9,0,8,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step145390 : Forces 14 118 14 [1,3,0,10,12,0,6,9,0,8,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145391 : Forces 14 118 14 [1,3,13,10,12,0,6,9,0,8,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step145392 : Forces 14 118 14 [1,3,0,10,12,13,6,9,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step145393 : Forces 14 118 14 [1,3,0,10,12,0,6,9,13,8,11,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step105598 : Forces 14 118 13 [1,3,0,10,12,0,6,9,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step145390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145391⟩, True.intro⟩, True.intro⟩, step145392⟩, True.intro⟩, True.intro⟩, step145393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105599 : Forces 14 118 13 [1,3,0,10,0,12,6,9,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step105600 : Forces 14 118 13 [1,3,0,10,0,0,6,9,12,8,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step61127 : Forces 14 118 12 [1,3,0,10,0,0,6,9,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step105596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105597⟩, True.intro⟩, step105598⟩, step105599⟩, True.intro⟩, True.intro⟩, step105600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32486 : Forces 14 118 11 [1,3,0,10,0,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step61122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61123⟩, True.intro⟩, step61124⟩, step61125⟩, True.intro⟩, True.intro⟩, step61126⟩, True.intro⟩, step61127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61128 : Forces 14 118 12 [1,3,0,0,10,0,6,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step61129 : Forces 14 118 12 [1,3,11,0,10,0,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step105601 : Forces 14 118 13 [1,3,0,11,10,0,6,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step105602 : Forces 14 118 13 [1,3,12,11,10,0,6,9,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145394 : Forces 14 118 14 [1,3,0,11,10,12,6,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145395 : Forces 14 118 14 [1,3,13,11,10,12,6,9,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step145396 : Forces 14 118 14 [1,3,0,11,10,12,6,9,13,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step145397 : Forces 14 118 14 [1,3,0,11,10,12,6,9,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step105603 : Forces 14 118 13 [1,3,0,11,10,12,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145396⟩, True.intro⟩, step145397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105604 : Forces 14 118 13 [1,3,0,11,10,0,6,9,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step145398 : Forces 14 118 14 [1,3,0,11,10,0,6,9,0,8,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145399 : Forces 14 118 14 [1,3,13,11,10,0,6,9,0,8,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step145400 : Forces 14 118 14 [1,3,0,11,10,13,6,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step145401 : Forces 14 118 14 [1,3,0,11,10,0,6,9,13,8,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step105605 : Forces 14 118 13 [1,3,0,11,10,0,6,9,0,8,12,5,2] [] Required := by
  refine splitGap ?_ step145398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145399⟩, True.intro⟩, True.intro⟩, step145400⟩, True.intro⟩, True.intro⟩, step145401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61130 : Forces 14 118 12 [1,3,0,11,10,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105602⟩, True.intro⟩, True.intro⟩, step105603⟩, True.intro⟩, True.intro⟩, step105604⟩, True.intro⟩, step105605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105606 : Forces 14 118 13 [1,3,0,0,10,11,6,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step105607 : Forces 14 118 13 [1,3,12,0,10,11,6,9,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145402 : Forces 14 118 14 [1,3,0,12,10,11,6,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145403 : Forces 14 118 14 [1,3,13,12,10,11,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step145404 : Forces 14 118 14 [1,3,0,12,10,11,6,9,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145405 : Forces 14 118 14 [1,3,0,12,10,11,6,9,0,8,13,5,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step105608 : Forces 14 118 13 [1,3,0,12,10,11,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145404⟩, True.intro⟩, step145405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105609 : Forces 14 118 13 [1,3,0,0,10,11,6,9,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step105610 : Forces 14 118 13 [1,3,0,0,10,11,6,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step61131 : Forces 14 118 12 [1,3,0,0,10,11,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105607⟩, step105608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105609⟩, True.intro⟩, step105610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105611 : Forces 14 118 13 [1,3,0,0,10,0,6,9,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step105612 : Forces 14 118 13 [1,3,12,0,10,0,6,9,11,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step105613 : Forces 14 118 13 [1,3,0,12,10,0,6,9,11,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105614 : Forces 14 118 13 [1,3,0,0,10,12,6,9,11,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step105615 : Forces 14 118 13 [1,3,0,0,10,0,6,9,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61132 : Forces 14 118 12 [1,3,0,0,10,0,6,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step105611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105612⟩, step105613⟩, True.intro⟩, step105614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105616 : Forces 14 118 13 [1,3,0,0,10,0,6,9,0,8,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step105617 : Forces 14 118 13 [1,3,12,0,10,0,6,9,0,8,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step145406 : Forces 14 118 14 [1,3,0,12,10,0,6,9,0,8,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145407 : Forces 14 118 14 [1,3,13,12,10,0,6,9,0,8,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step145408 : Forces 14 118 14 [1,3,0,12,10,13,6,9,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step145409 : Forces 14 118 14 [1,3,0,12,10,0,6,9,13,8,11,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step105618 : Forces 14 118 13 [1,3,0,12,10,0,6,9,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step145406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145407⟩, True.intro⟩, True.intro⟩, step145408⟩, True.intro⟩, True.intro⟩, step145409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105619 : Forces 14 118 13 [1,3,0,0,10,12,6,9,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step105620 : Forces 14 118 13 [1,3,0,0,10,0,6,9,12,8,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step61133 : Forces 14 118 12 [1,3,0,0,10,0,6,9,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step105616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105617⟩, step105618⟩, True.intro⟩, step105619⟩, True.intro⟩, True.intro⟩, step105620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32487 : Forces 14 118 11 [1,3,0,0,10,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step61128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61129⟩, step61130⟩, True.intro⟩, step61131⟩, True.intro⟩, True.intro⟩, step61132⟩, True.intro⟩, step61133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61134 : Forces 14 118 12 [1,3,0,0,0,10,6,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step61135 : Forces 14 118 12 [1,3,11,0,0,10,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step105621 : Forces 14 118 13 [1,3,0,11,0,10,6,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step105622 : Forces 14 118 13 [1,3,12,11,0,10,6,9,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145410 : Forces 14 118 14 [1,3,0,11,12,10,6,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145411 : Forces 14 118 14 [1,3,13,11,12,10,6,9,0,8,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step145412 : Forces 14 118 14 [1,3,0,11,12,10,6,9,13,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step145413 : Forces 14 118 14 [1,3,0,11,12,10,6,9,0,8,13,5,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step105623 : Forces 14 118 13 [1,3,0,11,12,10,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145412⟩, True.intro⟩, step145413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145414 : Forces 14 118 14 [1,3,0,11,0,10,6,9,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145415 : Forces 14 118 14 [1,3,13,11,0,10,6,9,12,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step145416 : Forces 14 118 14 [1,3,0,11,13,10,6,9,12,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step145417 : Forces 14 118 14 [1,3,0,11,0,10,6,9,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step105624 : Forces 14 118 13 [1,3,0,11,0,10,6,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step145414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145415⟩, True.intro⟩, step145416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105625 : Forces 14 118 13 [1,3,0,11,0,10,6,9,0,8,12,5,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step61136 : Forces 14 118 12 [1,3,0,11,0,10,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105622⟩, True.intro⟩, step105623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105624⟩, True.intro⟩, step105625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105626 : Forces 14 118 13 [1,3,0,0,11,10,6,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step105627 : Forces 14 118 13 [1,3,12,0,11,10,6,9,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145418 : Forces 14 118 14 [1,3,0,12,11,10,6,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145419 : Forces 14 118 14 [1,3,13,12,11,10,6,9,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step145420 : Forces 14 118 14 [1,3,0,12,11,10,6,9,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145421 : Forces 14 118 14 [1,3,0,12,11,10,6,9,0,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step105628 : Forces 14 118 13 [1,3,0,12,11,10,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step145418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145420⟩, True.intro⟩, step145421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105629 : Forces 14 118 13 [1,3,0,0,11,10,6,9,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step105630 : Forces 14 118 13 [1,3,0,0,11,10,6,9,0,8,12,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step61137 : Forces 14 118 12 [1,3,0,0,11,10,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step105626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105627⟩, step105628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105629⟩, True.intro⟩, step105630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105631 : Forces 14 118 13 [1,3,0,0,0,10,6,9,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step105632 : Forces 14 118 13 [1,3,12,0,0,10,6,9,11,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step145422 : Forces 14 118 14 [1,3,0,12,0,10,6,9,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145423 : Forces 14 118 14 [1,3,13,12,0,10,6,9,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step145424 : Forces 14 118 14 [1,3,0,12,13,10,6,9,11,8,0,5,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step145425 : Forces 14 118 14 [1,3,0,12,0,10,6,9,11,8,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step105633 : Forces 14 118 13 [1,3,0,12,0,10,6,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step145422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145423⟩, True.intro⟩, step145424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105634 : Forces 14 118 13 [1,3,0,0,12,10,6,9,11,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step105635 : Forces 14 118 13 [1,3,0,0,0,10,6,9,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61138 : Forces 14 118 12 [1,3,0,0,0,10,6,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step105631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105632⟩, step105633⟩, step105634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61139 : Forces 14 118 12 [1,3,0,0,0,10,6,9,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32488 : Forces 14 118 11 [1,3,0,0,0,10,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step61134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61135⟩, step61136⟩, step61137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61138⟩, True.intro⟩, step61139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61140 : Forces 14 118 12 [1,3,0,0,0,0,6,9,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41344f34518828c2),(2,p 0xd9ab5113cd24418820c2),(2,p 0x1ab58f3491c318818c2)] ?_
  decide +kernel

theorem step61141 : Forces 14 118 12 [1,3,11,0,0,0,6,9,10,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step105636 : Forces 14 118 13 [1,3,0,11,0,0,6,9,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step105637 : Forces 14 118 13 [1,3,12,11,0,0,6,9,10,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step105638 : Forces 14 118 13 [1,3,0,11,12,0,6,9,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105639 : Forces 14 118 13 [1,3,0,11,0,12,6,9,10,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step105640 : Forces 14 118 13 [1,3,0,11,0,0,6,9,10,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step61142 : Forces 14 118 12 [1,3,0,11,0,0,6,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step105636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105637⟩, True.intro⟩, step105638⟩, step105639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105641 : Forces 14 118 13 [1,3,0,0,11,0,6,9,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step105642 : Forces 14 118 13 [1,3,12,0,11,0,6,9,10,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step105643 : Forces 14 118 13 [1,3,0,12,11,0,6,9,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105644 : Forces 14 118 13 [1,3,0,0,11,12,6,9,10,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step105645 : Forces 14 118 13 [1,3,0,0,11,0,6,9,10,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step61143 : Forces 14 118 12 [1,3,0,0,11,0,6,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step105641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105642⟩, step105643⟩, True.intro⟩, step105644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105646 : Forces 14 118 13 [1,3,0,0,0,11,6,9,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step105647 : Forces 14 118 13 [1,3,12,0,0,11,6,9,10,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step105648 : Forces 14 118 13 [1,3,0,12,0,11,6,9,10,8,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(666,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step105649 : Forces 14 118 13 [1,3,0,0,12,11,6,9,10,8,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad4356916b40f2c518828c2),(477,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step105650 : Forces 14 118 13 [1,3,0,0,0,11,6,9,10,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step61144 : Forces 14 118 12 [1,3,0,0,0,11,6,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step105646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105647⟩, step105648⟩, step105649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61145 : Forces 14 118 12 [1,3,0,0,0,0,6,9,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32489 : Forces 14 118 11 [1,3,0,0,0,0,6,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step61140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61141⟩, step61142⟩, step61143⟩, step61144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32490 : Forces 14 118 11 [1,3,0,0,0,0,6,9,0,8,10,5,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step17469 : Forces 14 118 10 [1,3,0,0,0,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32485⟩, step32486⟩, step32487⟩, step32488⟩, True.intro⟩, True.intro⟩, step32489⟩, True.intro⟩, step32490⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
