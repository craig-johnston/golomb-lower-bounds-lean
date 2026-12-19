import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29441 : Forces 14 118 11 [1,3,0,7,9,0,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step29442 : Forces 14 118 11 [1,3,10,7,9,0,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step54172 : Forces 14 118 12 [1,3,0,7,9,10,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step54173 : Forces 14 118 12 [1,3,11,7,9,10,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step54174 : Forces 14 118 12 [1,3,0,7,9,10,11,5,0,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step54175 : Forces 14 118 12 [1,3,0,7,9,10,0,5,11,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step54176 : Forces 14 118 12 [1,3,0,7,9,10,0,5,0,11,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x366ad46cc4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step54177 : Forces 14 118 12 [1,3,0,7,9,10,0,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step29443 : Forces 14 118 11 [1,3,0,7,9,10,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54174⟩, True.intro⟩, step54175⟩, step54176⟩, step54177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54178 : Forces 14 118 12 [1,3,0,7,9,0,10,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step54179 : Forces 14 118 12 [1,3,11,7,9,0,10,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step54180 : Forces 14 118 12 [1,3,0,7,9,11,10,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(769,p 0xdb6d96940a49c4a4c34518828c2),(257,p 0xdb6a94940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step54181 : Forces 14 118 12 [1,3,0,7,9,0,10,5,11,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step93978 : Forces 14 118 13 [1,3,0,7,9,0,10,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step93979 : Forces 14 118 13 [1,3,12,7,9,0,10,5,0,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step93980 : Forces 14 118 13 [1,3,0,7,9,12,10,5,0,11,0,6,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8d96940a49c4a4c2c518828c2),(445,p 0x6cd5a8b94940a49c4a4c2c518828c2),(222,p 0x366ad45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step93981 : Forces 14 118 13 [1,3,0,7,9,0,10,5,12,11,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step136604 : Forces 14 118 14 [1,3,0,7,9,0,10,5,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136605 : Forces 14 118 14 [1,3,13,7,9,0,10,5,0,11,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step136606 : Forces 14 118 14 [1,3,0,7,9,13,10,5,0,11,12,6,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step136607 : Forces 14 118 14 [1,3,0,7,9,0,10,5,13,11,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step93982 : Forces 14 118 13 [1,3,0,7,9,0,10,5,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step136604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136605⟩, True.intro⟩, True.intro⟩, step136606⟩, True.intro⟩, True.intro⟩, step136607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54182 : Forces 14 118 12 [1,3,0,7,9,0,10,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step93978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93979⟩, True.intro⟩, True.intro⟩, step93980⟩, True.intro⟩, True.intro⟩, step93981⟩, True.intro⟩, step93982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93983 : Forces 14 118 13 [1,3,0,7,9,0,10,5,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step93984 : Forces 14 118 13 [1,3,12,7,9,0,10,5,0,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step136608 : Forces 14 118 14 [1,3,0,7,9,12,10,5,0,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step136609 : Forces 14 118 14 [1,3,13,7,9,12,10,5,0,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136610 : Forces 14 118 14 [1,3,0,7,9,12,10,5,13,0,11,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step163087 : Forces 14 118 15 [1,3,0,7,9,12,10,5,0,13,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step163088 : Forces 14 118 15 [1,3,14,7,9,12,10,5,0,13,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163089 : Forces 14 118 15 [1,3,0,7,9,12,10,5,14,13,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step136611 : Forces 14 118 14 [1,3,0,7,9,12,10,5,0,13,11,6,2] [] Required := by
  refine splitGap ?_ step163087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93985 : Forces 14 118 13 [1,3,0,7,9,12,10,5,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step136608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136610⟩, step136611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93986 : Forces 14 118 13 [1,3,0,7,9,0,10,5,12,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step136612 : Forces 14 118 14 [1,3,0,7,9,0,10,5,0,12,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136613 : Forces 14 118 14 [1,3,13,7,9,0,10,5,0,12,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136614 : Forces 14 118 14 [1,3,0,7,9,13,10,5,0,12,11,6,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step136615 : Forces 14 118 14 [1,3,0,7,9,0,10,5,13,12,11,6,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step93987 : Forces 14 118 13 [1,3,0,7,9,0,10,5,0,12,11,6,2] [] Required := by
  refine splitGap ?_ step136612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136613⟩, True.intro⟩, True.intro⟩, step136614⟩, True.intro⟩, True.intro⟩, step136615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54183 : Forces 14 118 12 [1,3,0,7,9,0,10,5,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step93983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93984⟩, True.intro⟩, True.intro⟩, step93985⟩, True.intro⟩, True.intro⟩, step93986⟩, step93987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29444 : Forces 14 118 11 [1,3,0,7,9,0,10,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54179⟩, True.intro⟩, True.intro⟩, step54180⟩, True.intro⟩, True.intro⟩, step54181⟩, step54182⟩, step54183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54184 : Forces 14 118 12 [1,3,0,7,9,0,0,5,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step54185 : Forces 14 118 12 [1,3,11,7,9,0,0,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step54186 : Forces 14 118 12 [1,3,0,7,9,11,0,5,10,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step54187 : Forces 14 118 12 [1,3,0,7,9,0,11,5,10,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step54188 : Forces 14 118 12 [1,3,0,7,9,0,0,5,10,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step93988 : Forces 14 118 13 [1,3,0,7,9,0,0,5,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step93989 : Forces 14 118 13 [1,3,12,7,9,0,0,5,10,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step93990 : Forces 14 118 13 [1,3,0,7,9,12,0,5,10,0,11,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x2d4a2641cc24418820c2)] ?_
  decide +kernel

theorem step93991 : Forces 14 118 13 [1,3,0,7,9,0,12,5,10,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step93992 : Forces 14 118 13 [1,3,0,7,9,0,0,5,10,12,11,6,2] [] Required := by
  refine priced 9997 [(771,p 0x154c8314398834518828c2),(143,p 0x134c7314318824418820c2),(57,p 0x99e318a24418820c2),(267,p 0x89e318a1c318818c2),(57,p 0x22398c1c318818c2),(38,p 0x1e398c1c318818c2),(5,p 0x1e398c),(114,p 0x318c)] ?_
  decide +kernel

theorem step54189 : Forces 14 118 12 [1,3,0,7,9,0,0,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step93988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93989⟩, True.intro⟩, True.intro⟩, step93990⟩, step93991⟩, True.intro⟩, True.intro⟩, step93992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29445 : Forces 14 118 11 [1,3,0,7,9,0,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step54184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54185⟩, True.intro⟩, True.intro⟩, step54186⟩, step54187⟩, True.intro⟩, True.intro⟩, step54188⟩, step54189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54190 : Forces 14 118 12 [1,3,0,7,9,0,0,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step54191 : Forces 14 118 12 [1,3,11,7,9,0,0,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step93993 : Forces 14 118 13 [1,3,0,7,9,11,0,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step93994 : Forces 14 118 13 [1,3,12,7,9,11,0,5,0,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step93995 : Forces 14 118 13 [1,3,0,7,9,11,12,5,0,10,0,6,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8d96940a49c4a4c34518828c2),(257,p 0x366ad45ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step93996 : Forces 14 118 13 [1,3,0,7,9,11,0,5,12,10,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step93997 : Forces 14 118 13 [1,3,0,7,9,11,0,5,0,10,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step54192 : Forces 14 118 12 [1,3,0,7,9,11,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step93993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93995⟩, True.intro⟩, step93996⟩, True.intro⟩, step93997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54193 : Forces 14 118 12 [1,3,0,7,9,0,11,5,0,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step54194 : Forces 14 118 12 [1,3,0,7,9,0,0,5,11,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step93998 : Forces 14 118 13 [1,3,0,7,9,0,0,5,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step93999 : Forces 14 118 13 [1,3,12,7,9,0,0,5,0,10,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step94000 : Forces 14 118 13 [1,3,0,7,9,12,0,5,0,10,11,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step94001 : Forces 14 118 13 [1,3,0,7,9,0,12,5,0,10,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step94002 : Forces 14 118 13 [1,3,0,7,9,0,0,5,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step54195 : Forces 14 118 12 [1,3,0,7,9,0,0,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step93998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93999⟩, True.intro⟩, True.intro⟩, step94000⟩, step94001⟩, True.intro⟩, step94002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29446 : Forces 14 118 11 [1,3,0,7,9,0,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step54190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54191⟩, True.intro⟩, True.intro⟩, step54192⟩, step54193⟩, True.intro⟩, step54194⟩, True.intro⟩, step54195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29447 : Forces 14 118 11 [1,3,0,7,9,0,0,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step15896 : Forces 14 118 10 [1,3,0,7,9,0,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step29441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29442⟩, True.intro⟩, True.intro⟩, step29443⟩, step29444⟩, True.intro⟩, step29445⟩, step29446⟩, step29447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29448 : Forces 14 118 11 [1,3,0,7,0,9,0,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step29449 : Forces 14 118 11 [1,3,10,7,0,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step54196 : Forces 14 118 12 [1,3,0,7,10,9,0,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step54197 : Forces 14 118 12 [1,3,11,7,10,9,0,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step54198 : Forces 14 118 12 [1,3,0,7,10,9,11,5,0,0,0,6,2] [] Required := by
  refine priced 9997 [(392,p 0x1b6db352814938a4984a4a34618830c2),(588,p 0xdb6b94940949c4a4c2c518828c2),(393,p 0x2e5294)] ?_
  decide +kernel

theorem step54199 : Forces 14 118 12 [1,3,0,7,10,9,0,5,11,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step94003 : Forces 14 118 13 [1,3,0,7,10,9,0,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94004 : Forces 14 118 13 [1,3,12,7,10,9,0,5,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step94005 : Forces 14 118 13 [1,3,0,7,10,9,12,5,0,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step94006 : Forces 14 118 13 [1,3,0,7,10,9,0,5,12,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step136616 : Forces 14 118 14 [1,3,0,7,10,9,0,5,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step136617 : Forces 14 118 14 [1,3,13,7,10,9,0,5,0,11,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step136618 : Forces 14 118 14 [1,3,0,7,10,9,13,5,0,11,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step136619 : Forces 14 118 14 [1,3,0,7,10,9,0,5,13,11,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step94007 : Forces 14 118 13 [1,3,0,7,10,9,0,5,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step136616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136618⟩, True.intro⟩, step136619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54200 : Forces 14 118 12 [1,3,0,7,10,9,0,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step94003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94005⟩, True.intro⟩, step94006⟩, True.intro⟩, step94007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54201 : Forces 14 118 12 [1,3,0,7,10,9,0,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step29450 : Forces 14 118 11 [1,3,0,7,10,9,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54198⟩, True.intro⟩, step54199⟩, step54200⟩, step54201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54202 : Forces 14 118 12 [1,3,0,7,0,9,10,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step54203 : Forces 14 118 12 [1,3,11,7,0,9,10,5,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step94008 : Forces 14 118 13 [1,3,0,7,11,9,10,5,0,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step94009 : Forces 14 118 13 [1,3,12,7,11,9,10,5,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step94010 : Forces 14 118 13 [1,3,0,7,11,9,10,5,12,0,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step94011 : Forces 14 118 13 [1,3,0,7,11,9,10,5,0,12,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8c96940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step94012 : Forces 14 118 13 [1,3,0,7,11,9,10,5,0,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step54204 : Forces 14 118 12 [1,3,0,7,11,9,10,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step94008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94010⟩, step94011⟩, step94012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94013 : Forces 14 118 13 [1,3,0,7,0,9,10,5,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step94014 : Forces 14 118 13 [1,3,12,7,0,9,10,5,11,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step94015 : Forces 14 118 13 [1,3,0,7,12,9,10,5,11,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step136620 : Forces 14 118 14 [1,3,0,7,0,9,10,5,11,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step136621 : Forces 14 118 14 [1,3,13,7,0,9,10,5,11,12,0,6,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step136622 : Forces 14 118 14 [1,3,0,7,13,9,10,5,11,12,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad02c518828c2),(278,p 0x366ad42c518828c2)] ?_
  decide +kernel

theorem step136623 : Forces 14 118 14 [1,3,0,7,0,9,10,5,11,12,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step94016 : Forces 14 118 13 [1,3,0,7,0,9,10,5,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step136620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136621⟩, True.intro⟩, step136622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136624 : Forces 14 118 14 [1,3,0,7,0,9,10,5,11,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step136625 : Forces 14 118 14 [1,3,13,7,0,9,10,5,11,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step136626 : Forces 14 118 14 [1,3,0,7,13,9,10,5,11,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step136627 : Forces 14 118 14 [1,3,0,7,0,9,10,5,11,13,12,6,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step94017 : Forces 14 118 13 [1,3,0,7,0,9,10,5,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step136624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136625⟩, True.intro⟩, step136626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54205 : Forces 14 118 12 [1,3,0,7,0,9,10,5,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step94013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94014⟩, True.intro⟩, step94015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94016⟩, step94017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94018 : Forces 14 118 13 [1,3,0,7,0,9,10,5,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94019 : Forces 14 118 13 [1,3,12,7,0,9,10,5,0,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step94020 : Forces 14 118 13 [1,3,0,7,12,9,10,5,0,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step136628 : Forces 14 118 14 [1,3,0,7,0,9,10,5,12,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step136629 : Forces 14 118 14 [1,3,13,7,0,9,10,5,12,11,0,6,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step136630 : Forces 14 118 14 [1,3,0,7,13,9,10,5,12,11,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad02c518828c2),(278,p 0x366ad42c518828c2)] ?_
  decide +kernel

theorem step136631 : Forces 14 118 14 [1,3,0,7,0,9,10,5,12,11,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step94021 : Forces 14 118 13 [1,3,0,7,0,9,10,5,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step136628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136629⟩, True.intro⟩, step136630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136632 : Forces 14 118 14 [1,3,0,7,0,9,10,5,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step136633 : Forces 14 118 14 [1,3,13,7,0,9,10,5,0,11,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step136634 : Forces 14 118 14 [1,3,0,7,13,9,10,5,0,11,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step136635 : Forces 14 118 14 [1,3,0,7,0,9,10,5,13,11,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step94022 : Forces 14 118 13 [1,3,0,7,0,9,10,5,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step136632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136633⟩, True.intro⟩, step136634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54206 : Forces 14 118 12 [1,3,0,7,0,9,10,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step94018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94019⟩, True.intro⟩, step94020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94021⟩, True.intro⟩, step94022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54207 : Forces 14 118 12 [1,3,0,7,0,9,10,5,0,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step29451 : Forces 14 118 11 [1,3,0,7,0,9,10,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54203⟩, True.intro⟩, step54204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54205⟩, step54206⟩, step54207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54208 : Forces 14 118 12 [1,3,0,7,0,9,0,5,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step54209 : Forces 14 118 12 [1,3,11,7,0,9,0,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step54210 : Forces 14 118 12 [1,3,0,7,11,9,0,5,10,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step94023 : Forces 14 118 13 [1,3,0,7,0,9,11,5,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step94024 : Forces 14 118 13 [1,3,12,7,0,9,11,5,10,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step94025 : Forces 14 118 13 [1,3,0,7,12,9,11,5,10,0,0,6,2] [] Required := by
  refine priced 10002 [(625,p 0x6db35491aa40a51c528c34618830c2),(417,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step94026 : Forces 14 118 13 [1,3,0,7,0,9,11,5,10,12,0,6,2] [] Required := by
  refine priced 102 [(5,p 0xd9ab50d5a46ad02d6726414834618830c2),(3,p 0x366ad42d691e314824418820c2),(4,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step94027 : Forces 14 118 13 [1,3,0,7,0,9,11,5,10,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step54211 : Forces 14 118 12 [1,3,0,7,0,9,11,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step94023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94024⟩, True.intro⟩, step94025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94026⟩, step94027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54212 : Forces 14 118 12 [1,3,0,7,0,9,0,5,10,11,0,6,2] [] Required := by
  refine priced 42 [(1,p 0x366ad435691ab41728e626414834618830c2),(1,p 0x366ad435691ab41528e626414834618830c2),(2,p 0xd9ab51320e61a314824418820c2),(1,p 0xd98b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step94028 : Forces 14 118 13 [1,3,0,7,0,9,0,5,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step94029 : Forces 14 118 13 [1,3,12,7,0,9,0,5,10,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step94030 : Forces 14 118 13 [1,3,0,7,12,9,0,5,10,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step94031 : Forces 14 118 13 [1,3,0,7,0,9,12,5,10,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step94032 : Forces 14 118 13 [1,3,0,7,0,9,0,5,10,12,11,6,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step54213 : Forces 14 118 12 [1,3,0,7,0,9,0,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step94028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94029⟩, True.intro⟩, step94030⟩, True.intro⟩, step94031⟩, True.intro⟩, True.intro⟩, step94032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29452 : Forces 14 118 11 [1,3,0,7,0,9,0,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step54208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54209⟩, True.intro⟩, step54210⟩, True.intro⟩, step54211⟩, True.intro⟩, True.intro⟩, step54212⟩, step54213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54214 : Forces 14 118 12 [1,3,0,7,0,9,0,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step54215 : Forces 14 118 12 [1,3,11,7,0,9,0,5,0,10,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x366ad454a4a0990730f18a40a51852882942),(1429,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step94033 : Forces 14 118 13 [1,3,0,7,11,9,0,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step94034 : Forces 14 118 13 [1,3,12,7,11,9,0,5,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step136636 : Forces 14 118 14 [1,3,0,7,11,9,12,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136637 : Forces 14 118 14 [1,3,13,7,11,9,12,5,0,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step136638 : Forces 14 118 14 [1,3,0,7,11,9,12,5,13,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step136639 : Forces 14 118 14 [1,3,0,7,11,9,12,5,0,10,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step94035 : Forces 14 118 13 [1,3,0,7,11,9,12,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step136636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136638⟩, True.intro⟩, step136639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94036 : Forces 14 118 13 [1,3,0,7,11,9,0,5,12,10,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step94037 : Forces 14 118 13 [1,3,0,7,11,9,0,5,0,10,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step54216 : Forces 14 118 12 [1,3,0,7,11,9,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step94033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94035⟩, True.intro⟩, step94036⟩, True.intro⟩, step94037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94038 : Forces 14 118 13 [1,3,0,7,0,9,11,5,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step94039 : Forces 14 118 13 [1,3,12,7,0,9,11,5,0,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step136640 : Forces 14 118 14 [1,3,0,7,12,9,11,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step136641 : Forces 14 118 14 [1,3,13,7,12,9,11,5,0,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step136642 : Forces 14 118 14 [1,3,0,7,12,9,11,5,13,10,0,6,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step136643 : Forces 14 118 14 [1,3,0,7,12,9,11,5,0,10,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step94040 : Forces 14 118 13 [1,3,0,7,12,9,11,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step136640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136642⟩, True.intro⟩, step136643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136644 : Forces 14 118 14 [1,3,0,7,0,9,11,5,12,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step136645 : Forces 14 118 14 [1,3,13,7,0,9,11,5,12,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step136646 : Forces 14 118 14 [1,3,0,7,13,9,11,5,12,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step136647 : Forces 14 118 14 [1,3,0,7,0,9,11,5,12,10,13,6,2] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(1111,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step94041 : Forces 14 118 13 [1,3,0,7,0,9,11,5,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step136644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136645⟩, True.intro⟩, step136646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94042 : Forces 14 118 13 [1,3,0,7,0,9,11,5,0,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step54217 : Forces 14 118 12 [1,3,0,7,0,9,11,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step94038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94039⟩, True.intro⟩, step94040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94041⟩, True.intro⟩, step94042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54218 : Forces 14 118 12 [1,3,0,7,0,9,0,5,11,10,0,6,2] [] Required := by
  refine priced 42 [(1,p 0x366ad435691ab41728e626414834618830c2),(1,p 0x366ad435691ab41528e626414834618830c2),(2,p 0xd9ab51320e61a314824418820c2),(1,p 0xd98b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step94043 : Forces 14 118 13 [1,3,0,7,0,9,0,5,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step94044 : Forces 14 118 13 [1,3,12,7,0,9,0,5,0,10,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step94045 : Forces 14 118 13 [1,3,0,7,12,9,0,5,0,10,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step94046 : Forces 14 118 13 [1,3,0,7,0,9,12,5,0,10,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step94047 : Forces 14 118 13 [1,3,0,7,0,9,0,5,12,10,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step54219 : Forces 14 118 12 [1,3,0,7,0,9,0,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step94043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94044⟩, True.intro⟩, step94045⟩, True.intro⟩, step94046⟩, True.intro⟩, step94047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29453 : Forces 14 118 11 [1,3,0,7,0,9,0,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step54214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54215⟩, True.intro⟩, step54216⟩, True.intro⟩, step54217⟩, True.intro⟩, step54218⟩, True.intro⟩, step54219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54220 : Forces 14 118 12 [1,3,0,7,0,9,0,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step54221 : Forces 14 118 12 [1,3,11,7,0,9,0,5,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step54222 : Forces 14 118 12 [1,3,0,7,11,9,0,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step54223 : Forces 14 118 12 [1,3,0,7,0,9,11,5,0,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step54224 : Forces 14 118 12 [1,3,0,7,0,9,0,5,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step94048 : Forces 14 118 13 [1,3,0,7,0,9,0,5,0,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step94049 : Forces 14 118 13 [1,3,12,7,0,9,0,5,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step94050 : Forces 14 118 13 [1,3,0,7,12,9,0,5,0,11,10,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step94051 : Forces 14 118 13 [1,3,0,7,0,9,12,5,0,11,10,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step94052 : Forces 14 118 13 [1,3,0,7,0,9,0,5,12,11,10,6,2] [] Required := by
  refine priced 10000 [(175,p 0x1524e622414834518828c2),(351,p 0x1524e622394834518828c2),(176,p 0x1324e61e39482c518828c2),(351,p 0x1320e61e314824418820c2),(175,p 0x1320e61a314824418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step54225 : Forces 14 118 12 [1,3,0,7,0,9,0,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step94048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94049⟩, True.intro⟩, step94050⟩, True.intro⟩, step94051⟩, True.intro⟩, step94052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29454 : Forces 14 118 11 [1,3,0,7,0,9,0,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step54220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54221⟩, True.intro⟩, step54222⟩, True.intro⟩, step54223⟩, True.intro⟩, step54224⟩, step54225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15897 : Forces 14 118 10 [1,3,0,7,0,9,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step29448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29449⟩, True.intro⟩, step29450⟩, True.intro⟩, step29451⟩, True.intro⟩, step29452⟩, step29453⟩, step29454⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
