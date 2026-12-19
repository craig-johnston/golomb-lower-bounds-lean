import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29490 : Forces 14 118 11 [1,3,0,9,7,0,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step29491 : Forces 14 118 11 [1,3,10,9,7,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step29492 : Forces 14 118 11 [1,3,0,9,7,10,0,5,0,0,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x6db6cd4a0a92730939441c834618830c2),(370,p 0x6db5ca4a0990730839439c82c518828c2),(185,p 0x5ca52839ce),(185,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step54328 : Forces 14 118 12 [1,3,0,9,7,0,10,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step54329 : Forces 14 118 12 [1,3,11,9,7,0,10,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step54330 : Forces 14 118 12 [1,3,0,9,7,11,10,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xdb6c96940a49c4a4c2c518828c2),(555,p 0xdb6b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step54331 : Forces 14 118 12 [1,3,0,9,7,0,10,5,11,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step94235 : Forces 14 118 13 [1,3,0,9,7,0,10,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94236 : Forces 14 118 13 [1,3,12,9,7,0,10,5,0,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step94237 : Forces 14 118 13 [1,3,0,9,7,12,10,5,0,11,0,6,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(445,p 0x6cd5a8b94940a49c4a4c2c518828c2),(222,p 0x366ad45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step94238 : Forces 14 118 13 [1,3,0,9,7,0,10,5,12,11,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step136782 : Forces 14 118 14 [1,3,0,9,7,0,10,5,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136783 : Forces 14 118 14 [1,3,13,9,7,0,10,5,0,11,12,6,2] [] Required := by
  refine collision 2 5 9 12 29 ?_
  decide +kernel

theorem step136784 : Forces 14 118 14 [1,3,0,9,7,13,10,5,0,11,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step136785 : Forces 14 118 14 [1,3,0,9,7,0,10,5,13,11,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step94239 : Forces 14 118 13 [1,3,0,9,7,0,10,5,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step136782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136783⟩, True.intro⟩, True.intro⟩, step136784⟩, True.intro⟩, True.intro⟩, step136785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54332 : Forces 14 118 12 [1,3,0,9,7,0,10,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step94235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94236⟩, True.intro⟩, True.intro⟩, step94237⟩, True.intro⟩, True.intro⟩, step94238⟩, True.intro⟩, step94239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94240 : Forces 14 118 13 [1,3,0,9,7,0,10,5,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step94241 : Forces 14 118 13 [1,3,12,9,7,0,10,5,0,0,11,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step94242 : Forces 14 118 13 [1,3,0,9,7,12,10,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step94243 : Forces 14 118 13 [1,3,0,9,7,0,10,5,12,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step136786 : Forces 14 118 14 [1,3,0,9,7,0,10,5,0,12,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136787 : Forces 14 118 14 [1,3,13,9,7,0,10,5,0,12,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136788 : Forces 14 118 14 [1,3,0,9,7,13,10,5,0,12,11,6,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step136789 : Forces 14 118 14 [1,3,0,9,7,0,10,5,13,12,11,6,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step94244 : Forces 14 118 13 [1,3,0,9,7,0,10,5,0,12,11,6,2] [] Required := by
  refine splitGap ?_ step136786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136787⟩, True.intro⟩, True.intro⟩, step136788⟩, True.intro⟩, True.intro⟩, step136789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54333 : Forces 14 118 12 [1,3,0,9,7,0,10,5,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step94240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94241⟩, True.intro⟩, True.intro⟩, step94242⟩, True.intro⟩, True.intro⟩, step94243⟩, step94244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29493 : Forces 14 118 11 [1,3,0,9,7,0,10,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54329⟩, True.intro⟩, True.intro⟩, step54330⟩, True.intro⟩, True.intro⟩, step54331⟩, step54332⟩, step54333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54334 : Forces 14 118 12 [1,3,0,9,7,0,0,5,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step54335 : Forces 14 118 12 [1,3,11,9,7,0,0,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step54336 : Forces 14 118 12 [1,3,0,9,7,11,0,5,10,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step54337 : Forces 14 118 12 [1,3,0,9,7,0,11,5,10,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step54338 : Forces 14 118 12 [1,3,0,9,7,0,0,5,10,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step94245 : Forces 14 118 13 [1,3,0,9,7,0,0,5,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step94246 : Forces 14 118 13 [1,3,12,9,7,0,0,5,10,0,11,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step94247 : Forces 14 118 13 [1,3,0,9,7,12,0,5,10,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step94248 : Forces 14 118 13 [1,3,0,9,7,0,12,5,10,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step94249 : Forces 14 118 13 [1,3,0,9,7,0,0,5,10,12,11,6,2] [] Required := by
  refine priced 9997 [(771,p 0x154c8314398834518828c2),(143,p 0x134c7314318824418820c2),(57,p 0x99e318a24418820c2),(267,p 0x89e318a1c318818c2),(57,p 0x22398c1c318818c2),(38,p 0x1e398c1c318818c2),(5,p 0x1e398c),(114,p 0x318c)] ?_
  decide +kernel

theorem step54339 : Forces 14 118 12 [1,3,0,9,7,0,0,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step94245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94246⟩, True.intro⟩, True.intro⟩, step94247⟩, step94248⟩, True.intro⟩, True.intro⟩, step94249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29494 : Forces 14 118 11 [1,3,0,9,7,0,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step54334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54335⟩, True.intro⟩, True.intro⟩, step54336⟩, step54337⟩, True.intro⟩, True.intro⟩, step54338⟩, step54339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54340 : Forces 14 118 12 [1,3,0,9,7,0,0,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step54341 : Forces 14 118 12 [1,3,11,9,7,0,0,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step54342 : Forces 14 118 12 [1,3,0,9,7,11,0,5,0,10,0,6,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad46cd4a0a92730939441c834618830c2),(185,p 0x366ad45ca4a0990730839439c82c518828c2),(185,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step54343 : Forces 14 118 12 [1,3,0,9,7,0,11,5,0,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step54344 : Forces 14 118 12 [1,3,0,9,7,0,0,5,11,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step94250 : Forces 14 118 13 [1,3,0,9,7,0,0,5,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step94251 : Forces 14 118 13 [1,3,12,9,7,0,0,5,0,10,11,6,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step94252 : Forces 14 118 13 [1,3,0,9,7,12,0,5,0,10,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step94253 : Forces 14 118 13 [1,3,0,9,7,0,12,5,0,10,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step94254 : Forces 14 118 13 [1,3,0,9,7,0,0,5,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step54345 : Forces 14 118 12 [1,3,0,9,7,0,0,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step94250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94251⟩, True.intro⟩, True.intro⟩, step94252⟩, step94253⟩, True.intro⟩, step94254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29495 : Forces 14 118 11 [1,3,0,9,7,0,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step54340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54341⟩, True.intro⟩, True.intro⟩, step54342⟩, step54343⟩, True.intro⟩, step54344⟩, True.intro⟩, step54345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29496 : Forces 14 118 11 [1,3,0,9,7,0,0,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step15904 : Forces 14 118 10 [1,3,0,9,7,0,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step29490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29491⟩, True.intro⟩, True.intro⟩, step29492⟩, step29493⟩, True.intro⟩, step29494⟩, step29495⟩, step29496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29497 : Forces 14 118 11 [1,3,0,0,7,9,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step54346 : Forces 14 118 12 [1,3,10,0,7,9,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step54347 : Forces 14 118 12 [1,3,10,11,7,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step54348 : Forces 14 118 12 [1,3,10,0,7,9,11,5,0,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step54349 : Forces 14 118 12 [1,3,10,0,7,9,0,5,11,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step94255 : Forces 14 118 13 [1,3,10,0,7,9,0,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step94256 : Forces 14 118 13 [1,3,10,12,7,9,0,5,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step94257 : Forces 14 118 13 [1,3,10,0,7,9,12,5,0,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step94258 : Forces 14 118 13 [1,3,10,0,7,9,0,5,12,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step174649 : Forces 14 118 16 [1,3,10,0,7,9,0,5,0,11,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step174650 : Forces 14 118 16 [1,3,10,15,7,9,0,5,0,11,12,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step174651 : Forces 14 118 16 [1,3,10,0,7,9,15,5,0,11,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step174652 : Forces 14 118 16 [1,3,10,0,7,9,0,5,15,11,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step163106 : Forces 14 118 15 [1,3,10,0,7,9,0,5,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step174649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174650⟩, True.intro⟩, True.intro⟩, step174651⟩, True.intro⟩, step174652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136790 : Forces 14 118 14 [1,3,10,0,7,9,0,5,0,11,12,6,2] [] Required := by
  refine advance 0 3 ?_ step163106
  decide +kernel

theorem step94259 : Forces 14 118 13 [1,3,10,0,7,9,0,5,0,11,12,6,2] [] Required := by
  refine advance 1 3 ?_ step136790
  decide +kernel

theorem step54350 : Forces 14 118 12 [1,3,10,0,7,9,0,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step94255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94256⟩, True.intro⟩, True.intro⟩, step94257⟩, True.intro⟩, step94258⟩, True.intro⟩, step94259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54351 : Forces 14 118 12 [1,3,10,0,7,9,0,5,0,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x2e992940839c2908)] ?_
  decide +kernel

theorem step29498 : Forces 14 118 11 [1,3,10,0,7,9,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54347⟩, True.intro⟩, True.intro⟩, step54348⟩, True.intro⟩, step54349⟩, step54350⟩, step54351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54352 : Forces 14 118 12 [1,3,0,10,7,9,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step54353 : Forces 14 118 12 [1,3,11,10,7,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step54354 : Forces 14 118 12 [1,3,0,10,7,9,11,5,0,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step54355 : Forces 14 118 12 [1,3,0,10,7,9,0,5,11,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step54356 : Forces 14 118 12 [1,3,0,10,7,9,0,5,0,11,0,6,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad46cd4a0a92730939441c834618830c2),(185,p 0x366ad45ca4a0990730839439c82c518828c2),(185,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step54357 : Forces 14 118 12 [1,3,0,10,7,9,0,5,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step29499 : Forces 14 118 11 [1,3,0,10,7,9,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54354⟩, True.intro⟩, step54355⟩, step54356⟩, step54357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54358 : Forces 14 118 12 [1,3,0,0,7,9,10,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step54359 : Forces 14 118 12 [1,3,11,0,7,9,10,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step54360 : Forces 14 118 12 [1,3,0,11,7,9,10,5,0,0,0,6,2] [] Required := by
  refine priced 9997 [(392,p 0x1b6db352814938a4984a4a34618830c2),(588,p 0xdb6b94940949c4a4c2c518828c2),(393,p 0x2e5294)] ?_
  decide +kernel

theorem step54361 : Forces 14 118 12 [1,3,0,0,7,9,10,5,11,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step94260 : Forces 14 118 13 [1,3,0,0,7,9,10,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step94261 : Forces 14 118 13 [1,3,12,0,7,9,10,5,0,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step94262 : Forces 14 118 13 [1,3,0,12,7,9,10,5,0,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step94263 : Forces 14 118 13 [1,3,0,0,7,9,10,5,12,11,0,6,2] [] Required := by
  refine priced 5002 [(349,p 0x6cd5a86ad2356816b39134618830c2),(116,p 0xd96b5091c318818c2)] ?_
  decide +kernel

theorem step94264 : Forces 14 118 13 [1,3,0,0,7,9,10,5,0,11,12,6,2] [] Required := by
  refine collision 4 8 9 13 31 ?_
  decide +kernel

theorem step54362 : Forces 14 118 12 [1,3,0,0,7,9,10,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step94260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94261⟩, step94262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94263⟩, True.intro⟩, step94264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54363 : Forces 14 118 12 [1,3,0,0,7,9,10,5,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step29500 : Forces 14 118 11 [1,3,0,0,7,9,10,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54359⟩, step54360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54361⟩, step54362⟩, step54363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54364 : Forces 14 118 12 [1,3,0,0,7,9,0,5,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step54365 : Forces 14 118 12 [1,3,11,0,7,9,0,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step54366 : Forces 14 118 12 [1,3,0,11,7,9,0,5,10,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step54367 : Forces 14 118 12 [1,3,0,0,7,9,11,5,10,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step54368 : Forces 14 118 12 [1,3,0,0,7,9,0,5,10,11,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step94265 : Forces 14 118 13 [1,3,0,0,7,9,0,5,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step94266 : Forces 14 118 13 [1,3,12,0,7,9,0,5,10,0,11,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step94267 : Forces 14 118 13 [1,3,0,12,7,9,0,5,10,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step94268 : Forces 14 118 13 [1,3,0,0,7,9,12,5,10,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step94269 : Forces 14 118 13 [1,3,0,0,7,9,0,5,10,12,11,6,2] [] Required := by
  refine priced 10 [(1,p 0x1524e612728d34518828c2)] ?_
  decide +kernel

theorem step54369 : Forces 14 118 12 [1,3,0,0,7,9,0,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step94265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94266⟩, step94267⟩, True.intro⟩, True.intro⟩, step94268⟩, True.intro⟩, True.intro⟩, step94269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29501 : Forces 14 118 11 [1,3,0,0,7,9,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step54364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54365⟩, step54366⟩, True.intro⟩, True.intro⟩, step54367⟩, True.intro⟩, True.intro⟩, step54368⟩, step54369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54370 : Forces 14 118 12 [1,3,0,0,7,9,0,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step94270 : Forces 14 118 13 [1,3,11,0,7,9,0,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step94271 : Forces 14 118 13 [1,3,11,12,7,9,0,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step136791 : Forces 14 118 14 [1,3,11,0,7,9,12,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step136792 : Forces 14 118 14 [1,3,11,13,7,9,12,5,0,10,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step136793 : Forces 14 118 14 [1,3,11,0,7,9,12,5,13,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step136794 : Forces 14 118 14 [1,3,11,0,7,9,12,5,0,10,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step94272 : Forces 14 118 13 [1,3,11,0,7,9,12,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step136791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136793⟩, True.intro⟩, step136794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136795 : Forces 14 118 14 [1,3,11,0,7,9,0,5,12,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step136796 : Forces 14 118 14 [1,3,11,13,7,9,0,5,12,10,0,6,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step136797 : Forces 14 118 14 [1,3,11,0,7,9,13,5,12,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step136798 : Forces 14 118 14 [1,3,11,0,7,9,0,5,12,10,13,6,2] [] Required := by
  refine priced 9998 [(714,p 0xa92730939468c41862083102),(1429,p 0x839c2108)] ?_
  decide +kernel

theorem step94273 : Forces 14 118 13 [1,3,11,0,7,9,0,5,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step136795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136796⟩, True.intro⟩, True.intro⟩, step136797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136799 : Forces 14 118 14 [1,3,11,0,7,9,0,5,0,10,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step136800 : Forces 14 118 14 [1,3,11,13,7,9,0,5,0,10,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step136801 : Forces 14 118 14 [1,3,11,0,7,9,13,5,0,10,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step136802 : Forces 14 118 14 [1,3,11,0,7,9,0,5,13,10,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step94274 : Forces 14 118 13 [1,3,11,0,7,9,0,5,0,10,12,6,2] [] Required := by
  refine splitGap ?_ step136799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136800⟩, True.intro⟩, True.intro⟩, step136801⟩, True.intro⟩, step136802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54371 : Forces 14 118 12 [1,3,11,0,7,9,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step94270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step94271⟩, True.intro⟩, True.intro⟩, step94272⟩, True.intro⟩, step94273⟩, True.intro⟩, step94274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94275 : Forces 14 118 13 [1,3,0,11,7,9,0,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94276 : Forces 14 118 13 [1,3,12,11,7,9,0,5,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step136803 : Forces 14 118 14 [1,3,0,11,7,9,12,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136804 : Forces 14 118 14 [1,3,13,11,7,9,12,5,0,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step136805 : Forces 14 118 14 [1,3,0,11,7,9,12,5,13,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step136806 : Forces 14 118 14 [1,3,0,11,7,9,12,5,0,10,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step94277 : Forces 14 118 13 [1,3,0,11,7,9,12,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step136803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136805⟩, True.intro⟩, step136806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94278 : Forces 14 118 13 [1,3,0,11,7,9,0,5,12,10,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step94279 : Forces 14 118 13 [1,3,0,11,7,9,0,5,0,10,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step54372 : Forces 14 118 12 [1,3,0,11,7,9,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step94275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94277⟩, True.intro⟩, step94278⟩, True.intro⟩, step94279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54373 : Forces 14 118 12 [1,3,0,0,7,9,11,5,0,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step54374 : Forces 14 118 12 [1,3,0,0,7,9,0,5,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step94280 : Forces 14 118 13 [1,3,0,0,7,9,0,5,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step94281 : Forces 14 118 13 [1,3,12,0,7,9,0,5,0,10,11,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step94282 : Forces 14 118 13 [1,3,0,12,7,9,0,5,0,10,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step94283 : Forces 14 118 13 [1,3,0,0,7,9,12,5,0,10,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step94284 : Forces 14 118 13 [1,3,0,0,7,9,0,5,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step54375 : Forces 14 118 12 [1,3,0,0,7,9,0,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step94280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94281⟩, step94282⟩, True.intro⟩, True.intro⟩, step94283⟩, True.intro⟩, step94284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29502 : Forces 14 118 11 [1,3,0,0,7,9,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step54370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54371⟩, step54372⟩, True.intro⟩, True.intro⟩, step54373⟩, True.intro⟩, step54374⟩, True.intro⟩, step54375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29503 : Forces 14 118 11 [1,3,0,0,7,9,0,5,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step15905 : Forces 14 118 10 [1,3,0,0,7,9,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step29497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29498⟩, step29499⟩, True.intro⟩, True.intro⟩, step29500⟩, True.intro⟩, step29501⟩, step29502⟩, step29503⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
