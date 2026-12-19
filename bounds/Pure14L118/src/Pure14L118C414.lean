import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31728 : Forces 14 118 11 [1,3,0,8,6,0,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step31729 : Forces 14 118 11 [1,3,10,8,6,0,0,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step31730 : Forces 14 118 11 [1,3,0,8,6,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x6db6cb4a0a92730839441c834618830c2),(834,p 0x195494a439ce)] ?_
  decide +kernel

theorem step58512 : Forces 14 118 12 [1,3,0,8,6,0,10,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step58513 : Forces 14 118 12 [1,3,11,8,6,0,10,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step58514 : Forces 14 118 12 [1,3,0,8,6,11,10,9,0,0,0,5,2] [] Required := by
  refine priced 61 [(1,p 0x1b6db2d281493894984a4a34618830c2),(4,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0x6db54a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step100331 : Forces 14 118 13 [1,3,0,8,6,0,10,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step100332 : Forces 14 118 13 [1,3,12,8,6,0,10,9,11,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step100333 : Forces 14 118 13 [1,3,0,8,6,12,10,9,11,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step100334 : Forces 14 118 13 [1,3,0,8,6,0,10,9,11,12,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step100335 : Forces 14 118 13 [1,3,0,8,6,0,10,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58515 : Forces 14 118 12 [1,3,0,8,6,0,10,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step100331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100332⟩, True.intro⟩, True.intro⟩, step100333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100334⟩, step100335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100336 : Forces 14 118 13 [1,3,0,8,6,0,10,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100337 : Forces 14 118 13 [1,3,12,8,6,0,10,9,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step100338 : Forces 14 118 13 [1,3,0,8,6,12,10,9,0,11,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(278,p 0x366ad45ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step100339 : Forces 14 118 13 [1,3,0,8,6,0,10,9,12,11,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step100340 : Forces 14 118 13 [1,3,0,8,6,0,10,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58516 : Forces 14 118 12 [1,3,0,8,6,0,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100337⟩, True.intro⟩, True.intro⟩, step100338⟩, True.intro⟩, True.intro⟩, step100339⟩, True.intro⟩, step100340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100341 : Forces 14 118 13 [1,3,0,8,6,0,10,9,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100342 : Forces 14 118 13 [1,3,12,8,6,0,10,9,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100343 : Forces 14 118 13 [1,3,0,8,6,12,10,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step140957 : Forces 14 118 14 [1,3,0,8,6,0,10,9,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140958 : Forces 14 118 14 [1,3,13,8,6,0,10,9,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140959 : Forces 14 118 14 [1,3,0,8,6,13,10,9,12,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step140960 : Forces 14 118 14 [1,3,0,8,6,0,10,9,12,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step100344 : Forces 14 118 13 [1,3,0,8,6,0,10,9,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step140957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140958⟩, True.intro⟩, True.intro⟩, step140959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140961 : Forces 14 118 14 [1,3,0,8,6,0,10,9,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step140962 : Forces 14 118 14 [1,3,13,8,6,0,10,9,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140963 : Forces 14 118 14 [1,3,0,8,6,13,10,9,0,12,11,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step140964 : Forces 14 118 14 [1,3,0,8,6,0,10,9,13,12,11,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step100345 : Forces 14 118 13 [1,3,0,8,6,0,10,9,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step140961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140962⟩, True.intro⟩, True.intro⟩, step140963⟩, True.intro⟩, True.intro⟩, step140964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58517 : Forces 14 118 12 [1,3,0,8,6,0,10,9,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step100341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100342⟩, True.intro⟩, True.intro⟩, step100343⟩, True.intro⟩, True.intro⟩, step100344⟩, step100345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31731 : Forces 14 118 11 [1,3,0,8,6,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58513⟩, True.intro⟩, True.intro⟩, step58514⟩, True.intro⟩, True.intro⟩, step58515⟩, step58516⟩, step58517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58518 : Forces 14 118 12 [1,3,0,8,6,0,0,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step58519 : Forces 14 118 12 [1,3,11,8,6,0,0,9,10,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step58520 : Forces 14 118 12 [1,3,0,8,6,11,0,9,10,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step100346 : Forces 14 118 13 [1,3,0,8,6,0,11,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step100347 : Forces 14 118 13 [1,3,12,8,6,0,11,9,10,0,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step100348 : Forces 14 118 13 [1,3,0,8,6,12,11,9,10,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step100349 : Forces 14 118 13 [1,3,0,8,6,0,11,9,10,12,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step100350 : Forces 14 118 13 [1,3,0,8,6,0,11,9,10,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58521 : Forces 14 118 12 [1,3,0,8,6,0,11,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step100346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100347⟩, True.intro⟩, True.intro⟩, step100348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100349⟩, step100350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58522 : Forces 14 118 12 [1,3,0,8,6,0,0,9,10,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step100351 : Forces 14 118 13 [1,3,0,8,6,0,0,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step100352 : Forces 14 118 13 [1,3,12,8,6,0,0,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100353 : Forces 14 118 13 [1,3,0,8,6,12,0,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step140965 : Forces 14 118 14 [1,3,0,8,6,0,12,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140966 : Forces 14 118 14 [1,3,13,8,6,0,12,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140967 : Forces 14 118 14 [1,3,0,8,6,13,12,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step140968 : Forces 14 118 14 [1,3,0,8,6,0,12,9,10,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step100354 : Forces 14 118 13 [1,3,0,8,6,0,12,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step140965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140966⟩, True.intro⟩, True.intro⟩, step140967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100355 : Forces 14 118 13 [1,3,0,8,6,0,0,9,10,12,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x154c8314398834518828c2)] ?_
  decide +kernel

theorem step58523 : Forces 14 118 12 [1,3,0,8,6,0,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step100351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100352⟩, True.intro⟩, True.intro⟩, step100353⟩, step100354⟩, True.intro⟩, True.intro⟩, step100355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31732 : Forces 14 118 11 [1,3,0,8,6,0,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58519⟩, True.intro⟩, True.intro⟩, step58520⟩, step58521⟩, True.intro⟩, True.intro⟩, step58522⟩, step58523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58524 : Forces 14 118 12 [1,3,0,8,6,0,0,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step58525 : Forces 14 118 12 [1,3,11,8,6,0,0,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step58526 : Forces 14 118 12 [1,3,0,8,6,11,0,9,0,10,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad46cd4a0a92730839441c834618830c2),(416,p 0x366ad46cb4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step100356 : Forces 14 118 13 [1,3,0,8,6,0,11,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100357 : Forces 14 118 13 [1,3,12,8,6,0,11,9,0,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step100358 : Forces 14 118 13 [1,3,0,8,6,12,11,9,0,10,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8d96940a49c4a4c34518828c2),(257,p 0x366ad45ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step100359 : Forces 14 118 13 [1,3,0,8,6,0,11,9,12,10,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step140969 : Forces 14 118 14 [1,3,0,8,6,0,11,9,0,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step140970 : Forces 14 118 14 [1,3,13,8,6,0,11,9,0,10,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step140971 : Forces 14 118 14 [1,3,0,8,6,13,11,9,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step140972 : Forces 14 118 14 [1,3,0,8,6,0,11,9,13,10,12,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step100360 : Forces 14 118 13 [1,3,0,8,6,0,11,9,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step140969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140970⟩, True.intro⟩, True.intro⟩, step140971⟩, True.intro⟩, True.intro⟩, step140972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58527 : Forces 14 118 12 [1,3,0,8,6,0,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step100356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100357⟩, True.intro⟩, True.intro⟩, step100358⟩, True.intro⟩, True.intro⟩, step100359⟩, True.intro⟩, step100360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58528 : Forces 14 118 12 [1,3,0,8,6,0,0,9,11,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step58529 : Forces 14 118 12 [1,3,0,8,6,0,0,9,0,10,11,5,2] [] Required := by
  refine priced 9 [(1,p 0xd96941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step31733 : Forces 14 118 11 [1,3,0,8,6,0,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step58524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58525⟩, True.intro⟩, True.intro⟩, step58526⟩, step58527⟩, True.intro⟩, step58528⟩, True.intro⟩, step58529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58530 : Forces 14 118 12 [1,3,0,8,6,0,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step58531 : Forces 14 118 12 [1,3,11,8,6,0,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step58532 : Forces 14 118 12 [1,3,0,8,6,11,0,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step100361 : Forces 14 118 13 [1,3,0,8,6,0,11,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100362 : Forces 14 118 13 [1,3,12,8,6,0,11,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step140973 : Forces 14 118 14 [1,3,0,8,6,12,11,9,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step140974 : Forces 14 118 14 [1,3,13,8,6,12,11,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182079 : Forces 14 118 17 [1,3,0,8,6,12,11,9,13,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182080 : Forces 14 118 17 [1,3,16,8,6,12,11,9,13,0,10,5,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step182081 : Forces 14 118 17 [1,3,0,8,6,12,11,9,13,16,10,5,2] [] Required := by
  refine collision 6 9 9 13 33 ?_
  decide +kernel

theorem step175905 : Forces 14 118 16 [1,3,0,8,6,12,11,9,13,0,10,5,2] [] Required := by
  refine splitGap ?_ step182079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165508 : Forces 14 118 15 [1,3,0,8,6,12,11,9,13,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175905
  decide +kernel

theorem step140975 : Forces 14 118 14 [1,3,0,8,6,12,11,9,13,0,10,5,2] [] Required := by
  refine advance 3 5 ?_ step165508
  decide +kernel

theorem step140976 : Forces 14 118 14 [1,3,0,8,6,12,11,9,0,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step100363 : Forces 14 118 13 [1,3,0,8,6,12,11,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step140973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140975⟩, step140976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140977 : Forces 14 118 14 [1,3,0,8,6,0,11,9,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140978 : Forces 14 118 14 [1,3,13,8,6,0,11,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182082 : Forces 14 118 17 [1,3,0,8,6,13,11,9,12,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182083 : Forces 14 118 17 [1,3,16,8,6,13,11,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182084 : Forces 14 118 17 [1,3,0,8,6,13,11,9,12,16,10,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step175906 : Forces 14 118 16 [1,3,0,8,6,13,11,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step182082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165509 : Forces 14 118 15 [1,3,0,8,6,13,11,9,12,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175906
  decide +kernel

theorem step140979 : Forces 14 118 14 [1,3,0,8,6,13,11,9,12,0,10,5,2] [] Required := by
  refine advance 3 5 ?_ step165509
  decide +kernel

theorem step140980 : Forces 14 118 14 [1,3,0,8,6,0,11,9,12,13,10,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step100364 : Forces 14 118 13 [1,3,0,8,6,0,11,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step140977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140978⟩, True.intro⟩, True.intro⟩, step140979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100365 : Forces 14 118 13 [1,3,0,8,6,0,11,9,0,12,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x6ca4a04a4e44831439882c518828c2),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step58533 : Forces 14 118 12 [1,3,0,8,6,0,11,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step100361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100362⟩, True.intro⟩, True.intro⟩, step100363⟩, True.intro⟩, True.intro⟩, step100364⟩, step100365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100366 : Forces 14 118 13 [1,3,0,8,6,0,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step100367 : Forces 14 118 13 [1,3,12,8,6,0,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step140981 : Forces 14 118 14 [1,3,0,8,6,12,0,9,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140982 : Forces 14 118 14 [1,3,13,8,6,12,0,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182085 : Forces 14 118 17 [1,3,0,8,6,12,13,9,11,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182086 : Forces 14 118 17 [1,3,16,8,6,12,13,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182087 : Forces 14 118 17 [1,3,0,8,6,12,13,9,11,16,10,5,2] [] Required := by
  refine collision 6 9 9 13 33 ?_
  decide +kernel

theorem step175907 : Forces 14 118 16 [1,3,0,8,6,12,13,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step182085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165510 : Forces 14 118 15 [1,3,0,8,6,12,13,9,11,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175907
  decide +kernel

theorem step140983 : Forces 14 118 14 [1,3,0,8,6,12,13,9,11,0,10,5,2] [] Required := by
  refine advance 3 5 ?_ step165510
  decide +kernel

theorem step140984 : Forces 14 118 14 [1,3,0,8,6,12,0,9,11,13,10,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730839441c834618830c2)] ?_
  decide +kernel

theorem step100368 : Forces 14 118 13 [1,3,0,8,6,12,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step140981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140983⟩, True.intro⟩, True.intro⟩, step140984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140985 : Forces 14 118 14 [1,3,0,8,6,0,12,9,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140986 : Forces 14 118 14 [1,3,13,8,6,0,12,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182088 : Forces 14 118 17 [1,3,0,8,6,13,12,9,11,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182089 : Forces 14 118 17 [1,3,16,8,6,13,12,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182090 : Forces 14 118 17 [1,3,0,8,6,13,12,9,11,16,10,5,2] [] Required := by
  refine collision 4 7 9 12 31 ?_
  decide +kernel

theorem step175908 : Forces 14 118 16 [1,3,0,8,6,13,12,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step182088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165511 : Forces 14 118 15 [1,3,0,8,6,13,12,9,11,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175908
  decide +kernel

theorem step140987 : Forces 14 118 14 [1,3,0,8,6,13,12,9,11,0,10,5,2] [] Required := by
  refine advance 3 5 ?_ step165511
  decide +kernel

theorem step140988 : Forces 14 118 14 [1,3,0,8,6,0,12,9,11,13,10,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step100369 : Forces 14 118 13 [1,3,0,8,6,0,12,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step140985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140986⟩, True.intro⟩, True.intro⟩, step140987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100370 : Forces 14 118 13 [1,3,0,8,6,0,0,9,11,12,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x154c8314398834518828c2)] ?_
  decide +kernel

theorem step58534 : Forces 14 118 12 [1,3,0,8,6,0,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step100366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100367⟩, True.intro⟩, True.intro⟩, step100368⟩, step100369⟩, True.intro⟩, True.intro⟩, step100370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58535 : Forces 14 118 12 [1,3,0,8,6,0,0,9,0,11,10,5,2] [] Required := by
  refine priced 9 [(1,p 0xd96941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step31734 : Forces 14 118 11 [1,3,0,8,6,0,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step58530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58531⟩, True.intro⟩, True.intro⟩, step58532⟩, step58533⟩, True.intro⟩, step58534⟩, step58535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17316 : Forces 14 118 10 [1,3,0,8,6,0,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31729⟩, True.intro⟩, True.intro⟩, step31730⟩, step31731⟩, True.intro⟩, step31732⟩, step31733⟩, step31734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31735 : Forces 14 118 11 [1,3,0,8,6,0,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step31736 : Forces 14 118 11 [1,3,10,8,6,0,0,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step31737 : Forces 14 118 11 [1,3,0,8,6,10,0,0,9,0,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0x6db354932a92730939441c834618830c2),(313,p 0x6db35492ea92730839439c834518828c2),(312,p 0x6db35492a992730839439c834518828c2),(313,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step58536 : Forces 14 118 12 [1,3,0,8,6,0,10,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step58537 : Forces 14 118 12 [1,3,11,8,6,0,10,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step58538 : Forces 14 118 12 [1,3,0,8,6,11,10,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128308414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2),(526,p 0xb5ac4210)] ?_
  decide +kernel

theorem step100371 : Forces 14 118 13 [1,3,0,8,6,0,10,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step100372 : Forces 14 118 13 [1,3,12,8,6,0,10,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step100373 : Forces 14 118 13 [1,3,0,8,6,12,10,11,9,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step100374 : Forces 14 118 13 [1,3,0,8,6,0,10,11,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step140989 : Forces 14 118 14 [1,3,0,8,6,0,10,11,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140990 : Forces 14 118 14 [1,3,13,8,6,0,10,11,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step140991 : Forces 14 118 14 [1,3,0,8,6,13,10,11,9,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step140992 : Forces 14 118 14 [1,3,0,8,6,0,10,11,9,13,12,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step100375 : Forces 14 118 13 [1,3,0,8,6,0,10,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step140989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140990⟩, True.intro⟩, True.intro⟩, step140991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58539 : Forces 14 118 12 [1,3,0,8,6,0,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step100371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100372⟩, True.intro⟩, True.intro⟩, step100373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100374⟩, step100375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58540 : Forces 14 118 12 [1,3,0,8,6,0,10,0,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step100376 : Forces 14 118 13 [1,3,0,8,6,0,10,0,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100377 : Forces 14 118 13 [1,3,12,8,6,0,10,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100378 : Forces 14 118 13 [1,3,0,8,6,12,10,0,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step140993 : Forces 14 118 14 [1,3,0,8,6,0,10,12,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140994 : Forces 14 118 14 [1,3,13,8,6,0,10,12,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step175909 : Forces 14 118 16 [1,3,0,8,6,13,10,12,9,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175910 : Forces 14 118 16 [1,3,15,8,6,13,10,12,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step175911 : Forces 14 118 16 [1,3,0,8,6,13,10,12,9,15,11,5,2] [] Required := by
  refine collision 6 9 9 12 31 ?_
  decide +kernel

theorem step165512 : Forces 14 118 15 [1,3,0,8,6,13,10,12,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step175909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140995 : Forces 14 118 14 [1,3,0,8,6,13,10,12,9,0,11,5,2] [] Required := by
  refine advance 3 5 ?_ step165512
  decide +kernel

theorem step140996 : Forces 14 118 14 [1,3,0,8,6,0,10,12,9,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step100379 : Forces 14 118 13 [1,3,0,8,6,0,10,12,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step140993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140994⟩, True.intro⟩, True.intro⟩, step140995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100380 : Forces 14 118 13 [1,3,0,8,6,0,10,0,9,12,11,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step58541 : Forces 14 118 12 [1,3,0,8,6,0,10,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step100376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100377⟩, True.intro⟩, True.intro⟩, step100378⟩, True.intro⟩, step100379⟩, True.intro⟩, step100380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31738 : Forces 14 118 11 [1,3,0,8,6,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58537⟩, True.intro⟩, True.intro⟩, step58538⟩, True.intro⟩, step58539⟩, True.intro⟩, step58540⟩, step58541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58542 : Forces 14 118 12 [1,3,0,8,6,0,0,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step58543 : Forces 14 118 12 [1,3,11,8,6,0,0,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step58544 : Forces 14 118 12 [1,3,0,8,6,11,0,10,9,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step100381 : Forces 14 118 13 [1,3,0,8,6,0,11,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step100382 : Forces 14 118 13 [1,3,12,8,6,0,11,10,9,0,0,5,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step100383 : Forces 14 118 13 [1,3,0,8,6,12,11,10,9,0,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step100384 : Forces 14 118 13 [1,3,0,8,6,0,11,10,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step100385 : Forces 14 118 13 [1,3,0,8,6,0,11,10,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58545 : Forces 14 118 12 [1,3,0,8,6,0,11,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step100381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100382⟩, True.intro⟩, True.intro⟩, step100383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100384⟩, step100385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58546 : Forces 14 118 12 [1,3,0,8,6,0,0,10,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step100386 : Forces 14 118 13 [1,3,0,8,6,0,0,10,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step100387 : Forces 14 118 13 [1,3,12,8,6,0,0,10,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100388 : Forces 14 118 13 [1,3,0,8,6,12,0,10,9,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step140997 : Forces 14 118 14 [1,3,0,8,6,0,12,10,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140998 : Forces 14 118 14 [1,3,13,8,6,0,12,10,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140999 : Forces 14 118 14 [1,3,0,8,6,13,12,10,9,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step141000 : Forces 14 118 14 [1,3,0,8,6,0,12,10,9,13,11,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step100389 : Forces 14 118 13 [1,3,0,8,6,0,12,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step140997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140998⟩, True.intro⟩, True.intro⟩, step140999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100390 : Forces 14 118 13 [1,3,0,8,6,0,0,10,9,12,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x154c8314398834518828c2)] ?_
  decide +kernel

theorem step58547 : Forces 14 118 12 [1,3,0,8,6,0,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step100386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100387⟩, True.intro⟩, True.intro⟩, step100388⟩, step100389⟩, True.intro⟩, True.intro⟩, step100390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31739 : Forces 14 118 11 [1,3,0,8,6,0,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step58542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58543⟩, True.intro⟩, True.intro⟩, step58544⟩, step58545⟩, True.intro⟩, True.intro⟩, step58546⟩, step58547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31740 : Forces 14 118 11 [1,3,0,8,6,0,0,0,9,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step58548 : Forces 14 118 12 [1,3,0,8,6,0,0,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step58549 : Forces 14 118 12 [1,3,11,8,6,0,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step58550 : Forces 14 118 12 [1,3,0,8,6,11,0,0,9,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step100391 : Forces 14 118 13 [1,3,0,8,6,0,11,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100392 : Forces 14 118 13 [1,3,12,8,6,0,11,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step100393 : Forces 14 118 13 [1,3,0,8,6,12,11,0,9,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928388418420a2c518828c2)] ?_
  decide +kernel

theorem step141001 : Forces 14 118 14 [1,3,0,8,6,0,11,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141002 : Forces 14 118 14 [1,3,13,8,6,0,11,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182091 : Forces 14 118 17 [1,3,0,8,6,13,11,12,9,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182092 : Forces 14 118 17 [1,3,16,8,6,13,11,12,9,0,10,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step182093 : Forces 14 118 17 [1,3,0,8,6,13,11,12,9,16,10,5,2] [] Required := by
  refine collision 4 8 8 13 42 ?_
  decide +kernel

theorem step175912 : Forces 14 118 16 [1,3,0,8,6,13,11,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step182091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165513 : Forces 14 118 15 [1,3,0,8,6,13,11,12,9,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175912
  decide +kernel

theorem step141003 : Forces 14 118 14 [1,3,0,8,6,13,11,12,9,0,10,5,2] [] Required := by
  refine advance 3 5 ?_ step165513
  decide +kernel

theorem step141004 : Forces 14 118 14 [1,3,0,8,6,0,11,12,9,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step100394 : Forces 14 118 13 [1,3,0,8,6,0,11,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step141001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141002⟩, True.intro⟩, True.intro⟩, step141003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100395 : Forces 14 118 13 [1,3,0,8,6,0,11,0,9,12,10,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step58551 : Forces 14 118 12 [1,3,0,8,6,0,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step100391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100392⟩, True.intro⟩, True.intro⟩, step100393⟩, True.intro⟩, step100394⟩, True.intro⟩, step100395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100396 : Forces 14 118 13 [1,3,0,8,6,0,0,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step100397 : Forces 14 118 13 [1,3,12,8,6,0,0,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step141005 : Forces 14 118 14 [1,3,0,8,6,12,0,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step141006 : Forces 14 118 14 [1,3,13,8,6,12,0,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182094 : Forces 14 118 17 [1,3,0,8,6,12,13,11,9,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182095 : Forces 14 118 17 [1,3,16,8,6,12,13,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182096 : Forces 14 118 17 [1,3,0,8,6,12,13,11,9,16,10,5,2] [] Required := by
  refine collision 6 9 9 13 33 ?_
  decide +kernel

theorem step175913 : Forces 14 118 16 [1,3,0,8,6,12,13,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step182094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165514 : Forces 14 118 15 [1,3,0,8,6,12,13,11,9,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175913
  decide +kernel

theorem step141007 : Forces 14 118 14 [1,3,0,8,6,12,13,11,9,0,10,5,2] [] Required := by
  refine advance 3 5 ?_ step165514
  decide +kernel

theorem step141008 : Forces 14 118 14 [1,3,0,8,6,12,0,11,9,13,10,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730839441c834618830c2)] ?_
  decide +kernel

theorem step100398 : Forces 14 118 13 [1,3,0,8,6,12,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step141005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141007⟩, True.intro⟩, True.intro⟩, step141008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141009 : Forces 14 118 14 [1,3,0,8,6,0,12,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141010 : Forces 14 118 14 [1,3,13,8,6,0,12,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182097 : Forces 14 118 17 [1,3,0,8,6,13,12,11,9,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182098 : Forces 14 118 17 [1,3,16,8,6,13,12,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182099 : Forces 14 118 17 [1,3,0,8,6,13,12,11,9,16,10,5,2] [] Required := by
  refine collision 4 7 9 12 31 ?_
  decide +kernel

theorem step175914 : Forces 14 118 16 [1,3,0,8,6,13,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step182097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165515 : Forces 14 118 15 [1,3,0,8,6,13,12,11,9,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step175914
  decide +kernel

theorem step141011 : Forces 14 118 14 [1,3,0,8,6,13,12,11,9,0,10,5,2] [] Required := by
  refine advance 3 5 ?_ step165515
  decide +kernel

theorem step141012 : Forces 14 118 14 [1,3,0,8,6,0,12,11,9,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step100399 : Forces 14 118 13 [1,3,0,8,6,0,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step141009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141010⟩, True.intro⟩, True.intro⟩, step141011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100400 : Forces 14 118 13 [1,3,0,8,6,0,0,11,9,12,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x154c8314398834518828c2)] ?_
  decide +kernel

theorem step58552 : Forces 14 118 12 [1,3,0,8,6,0,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step100396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100397⟩, True.intro⟩, True.intro⟩, step100398⟩, step100399⟩, True.intro⟩, True.intro⟩, step100400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58553 : Forces 14 118 12 [1,3,0,8,6,0,0,0,9,11,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x5d54c8314398834518828c2)] ?_
  decide +kernel

theorem step31741 : Forces 14 118 11 [1,3,0,8,6,0,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step58548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58549⟩, True.intro⟩, True.intro⟩, step58550⟩, step58551⟩, step58552⟩, True.intro⟩, step58553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17317 : Forces 14 118 10 [1,3,0,8,6,0,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step31735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31736⟩, True.intro⟩, True.intro⟩, step31737⟩, step31738⟩, step31739⟩, True.intro⟩, step31740⟩, step31741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17318 : Forces 14 118 10 [1,3,0,8,6,0,0,0,0,9,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab51b5d54c8314418834518828c2),(527,p 0xd9ab51b55344831439882c518828c2)] ?_
  decide +kernel

theorem step17319 : Forces 14 118 10 [1,3,0,8,6,0,0,0,0,0,9,5,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step17320 : Forces 14 118 10 [1,3,0,0,6,8,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f34518828c2),(2,p 0x1b6d555320e60e728d24418820c2),(2,p 0xdaa9a688e73091c318818c2)] ?_
  decide +kernel

theorem step17321 : Forces 14 118 10 [1,3,9,0,6,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(505,p 0xdb6daa990730839478c41862083102),(253,p 0xdb6aaa990730839468a41852082902),(202,p 0x6d74d33c73982108),(252,p 0x6d54d33c73982108),(505,p 0x1b5534c739c2108),(202,p 0x1b55344739c2108),(253,p 0xbaa9a239ce),(2323,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step17322 : Forces 14 118 10 [1,3,0,9,6,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0xdb6daea92730839441c834618830c2),(417,p 0xdaa9a239ce),(417,p 0xbaa9a239ce)] ?_
  decide +kernel

end Pure14L118
