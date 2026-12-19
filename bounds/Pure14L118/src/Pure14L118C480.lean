import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32519 : Forces 14 118 11 [1,3,0,8,9,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step32520 : Forces 14 118 11 [1,3,10,8,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step61254 : Forces 14 118 12 [1,3,0,8,9,10,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step61255 : Forces 14 118 12 [1,3,11,8,9,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step61256 : Forces 14 118 12 [1,3,0,8,9,10,11,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step61257 : Forces 14 118 12 [1,3,0,8,9,10,0,6,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step105851 : Forces 14 118 13 [1,3,0,8,9,10,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step105852 : Forces 14 118 13 [1,3,12,8,9,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step145499 : Forces 14 118 14 [1,3,0,8,9,10,12,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145500 : Forces 14 118 14 [1,3,13,8,9,10,12,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step145501 : Forces 14 118 14 [1,3,0,8,9,10,12,6,13,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step145502 : Forces 14 118 14 [1,3,0,8,9,10,12,6,0,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step105853 : Forces 14 118 13 [1,3,0,8,9,10,12,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step145499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145501⟩, True.intro⟩, step145502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105854 : Forces 14 118 13 [1,3,0,8,9,10,0,6,12,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step105855 : Forces 14 118 13 [1,3,0,8,9,10,0,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61258 : Forces 14 118 12 [1,3,0,8,9,10,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step105851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105853⟩, True.intro⟩, step105854⟩, True.intro⟩, step105855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105856 : Forces 14 118 13 [1,3,0,8,9,10,0,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step105857 : Forces 14 118 13 [1,3,12,8,9,10,0,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step105858 : Forces 14 118 13 [1,3,0,8,9,10,12,6,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step105859 : Forces 14 118 13 [1,3,0,8,9,10,0,6,12,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step145503 : Forces 14 118 14 [1,3,0,8,9,10,0,6,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145504 : Forces 14 118 14 [1,3,13,8,9,10,0,6,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step145505 : Forces 14 118 14 [1,3,0,8,9,10,13,6,0,12,11,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step145506 : Forces 14 118 14 [1,3,0,8,9,10,0,6,13,12,11,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step105860 : Forces 14 118 13 [1,3,0,8,9,10,0,6,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step145503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145505⟩, True.intro⟩, step145506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61259 : Forces 14 118 12 [1,3,0,8,9,10,0,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step105856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105858⟩, True.intro⟩, step105859⟩, step105860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32521 : Forces 14 118 11 [1,3,0,8,9,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61256⟩, True.intro⟩, step61257⟩, step61258⟩, step61259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61260 : Forces 14 118 12 [1,3,0,8,9,0,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step61261 : Forces 14 118 12 [1,3,11,8,9,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step105861 : Forces 14 118 13 [1,3,0,8,9,11,10,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step105862 : Forces 14 118 13 [1,3,12,8,9,11,10,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step105863 : Forces 14 118 13 [1,3,0,8,9,11,10,6,12,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step145507 : Forces 14 118 14 [1,3,0,8,9,11,10,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145508 : Forces 14 118 14 [1,3,13,8,9,11,10,6,0,12,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145509 : Forces 14 118 14 [1,3,0,8,9,11,10,6,13,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145510 : Forces 14 118 14 [1,3,0,8,9,11,10,6,0,12,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step105864 : Forces 14 118 13 [1,3,0,8,9,11,10,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step145507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145509⟩, True.intro⟩, step145510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105865 : Forces 14 118 13 [1,3,0,8,9,11,10,6,0,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step61262 : Forces 14 118 12 [1,3,0,8,9,11,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step105861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105863⟩, step105864⟩, step105865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61263 : Forces 14 118 12 [1,3,0,8,9,0,10,6,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step105866 : Forces 14 118 13 [1,3,0,8,9,0,10,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step105867 : Forces 14 118 13 [1,3,12,8,9,0,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145511 : Forces 14 118 14 [1,3,0,8,9,12,10,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145512 : Forces 14 118 14 [1,3,13,8,9,12,10,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145513 : Forces 14 118 14 [1,3,0,8,9,12,10,6,13,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step145514 : Forces 14 118 14 [1,3,0,8,9,12,10,6,0,11,13,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step105868 : Forces 14 118 13 [1,3,0,8,9,12,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step145511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145513⟩, True.intro⟩, step145514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145515 : Forces 14 118 14 [1,3,0,8,9,0,10,6,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145516 : Forces 14 118 14 [1,3,13,8,9,0,10,6,12,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145517 : Forces 14 118 14 [1,3,0,8,9,13,10,6,12,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step145518 : Forces 14 118 14 [1,3,0,8,9,0,10,6,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step105869 : Forces 14 118 13 [1,3,0,8,9,0,10,6,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step145515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145516⟩, True.intro⟩, True.intro⟩, step145517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105870 : Forces 14 118 13 [1,3,0,8,9,0,10,6,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step61264 : Forces 14 118 12 [1,3,0,8,9,0,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step105866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105867⟩, True.intro⟩, True.intro⟩, step105868⟩, True.intro⟩, True.intro⟩, step105869⟩, True.intro⟩, step105870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61265 : Forces 14 118 12 [1,3,0,8,9,0,10,6,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32522 : Forces 14 118 11 [1,3,0,8,9,0,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61261⟩, True.intro⟩, True.intro⟩, step61262⟩, True.intro⟩, True.intro⟩, step61263⟩, step61264⟩, step61265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61266 : Forces 14 118 12 [1,3,0,8,9,0,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step61267 : Forces 14 118 12 [1,3,11,8,9,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step105871 : Forces 14 118 13 [1,3,0,8,9,11,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step105872 : Forces 14 118 13 [1,3,12,8,9,11,0,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step105873 : Forces 14 118 13 [1,3,0,8,9,11,12,6,10,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step105874 : Forces 14 118 13 [1,3,0,8,9,11,0,6,10,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step105875 : Forces 14 118 13 [1,3,0,8,9,11,0,6,10,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step61268 : Forces 14 118 12 [1,3,0,8,9,11,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step105871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105873⟩, True.intro⟩, True.intro⟩, step105874⟩, step105875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61269 : Forces 14 118 12 [1,3,0,8,9,0,11,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step105876 : Forces 14 118 13 [1,3,0,8,9,0,0,6,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c8314398834518828c2),(2,p 0xd9ab513447314318824418820c2),(2,p 0xd5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step105877 : Forces 14 118 13 [1,3,12,8,9,0,0,6,10,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step105878 : Forces 14 118 13 [1,3,0,8,9,12,0,6,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step145519 : Forces 14 118 14 [1,3,0,8,9,0,12,6,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step145520 : Forces 14 118 14 [1,3,13,8,9,0,12,6,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step145521 : Forces 14 118 14 [1,3,0,8,9,13,12,6,10,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145522 : Forces 14 118 14 [1,3,0,8,9,0,12,6,10,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step105879 : Forces 14 118 13 [1,3,0,8,9,0,12,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step145519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145520⟩, True.intro⟩, True.intro⟩, step145521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105880 : Forces 14 118 13 [1,3,0,8,9,0,0,6,10,11,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step61270 : Forces 14 118 12 [1,3,0,8,9,0,0,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step105876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105877⟩, True.intro⟩, True.intro⟩, step105878⟩, step105879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61271 : Forces 14 118 12 [1,3,0,8,9,0,0,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32523 : Forces 14 118 11 [1,3,0,8,9,0,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step61266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61267⟩, True.intro⟩, True.intro⟩, step61268⟩, step61269⟩, True.intro⟩, True.intro⟩, step61270⟩, step61271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61272 : Forces 14 118 12 [1,3,0,8,9,0,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step61273 : Forces 14 118 12 [1,3,11,8,9,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step105881 : Forces 14 118 13 [1,3,0,8,9,11,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step105882 : Forces 14 118 13 [1,3,12,8,9,11,0,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step145523 : Forces 14 118 14 [1,3,0,8,9,11,12,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145524 : Forces 14 118 14 [1,3,13,8,9,11,12,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step145525 : Forces 14 118 14 [1,3,0,8,9,11,12,6,13,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step145526 : Forces 14 118 14 [1,3,0,8,9,11,12,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step105883 : Forces 14 118 13 [1,3,0,8,9,11,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step145523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145525⟩, True.intro⟩, step145526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105884 : Forces 14 118 13 [1,3,0,8,9,11,0,6,12,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step105885 : Forces 14 118 13 [1,3,0,8,9,11,0,6,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step61274 : Forces 14 118 12 [1,3,0,8,9,11,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step105881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105883⟩, True.intro⟩, step105884⟩, True.intro⟩, step105885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61275 : Forces 14 118 12 [1,3,0,8,9,0,11,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step61276 : Forces 14 118 12 [1,3,0,8,9,0,0,6,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step105886 : Forces 14 118 13 [1,3,0,8,9,0,0,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step105887 : Forces 14 118 13 [1,3,12,8,9,0,0,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step105888 : Forces 14 118 13 [1,3,0,8,9,12,0,6,0,10,11,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step105889 : Forces 14 118 13 [1,3,0,8,9,0,12,6,0,10,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step105890 : Forces 14 118 13 [1,3,0,8,9,0,0,6,12,10,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step61277 : Forces 14 118 12 [1,3,0,8,9,0,0,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step105886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105887⟩, True.intro⟩, True.intro⟩, step105888⟩, step105889⟩, True.intro⟩, step105890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32524 : Forces 14 118 11 [1,3,0,8,9,0,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step61272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61273⟩, True.intro⟩, True.intro⟩, step61274⟩, step61275⟩, True.intro⟩, step61276⟩, True.intro⟩, step61277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32525 : Forces 14 118 11 [1,3,0,8,9,0,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step17482 : Forces 14 118 10 [1,3,0,8,9,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32520⟩, True.intro⟩, True.intro⟩, step32521⟩, step32522⟩, True.intro⟩, step32523⟩, step32524⟩, step32525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32526 : Forces 14 118 11 [1,3,0,8,0,9,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step32527 : Forces 14 118 11 [1,3,10,8,0,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xdaaa9294111ce61a2948)] ?_
  decide +kernel

theorem step61278 : Forces 14 118 12 [1,3,0,8,10,9,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step61279 : Forces 14 118 12 [1,3,11,8,10,9,0,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step105891 : Forces 14 118 13 [1,3,0,8,10,9,11,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step105892 : Forces 14 118 13 [1,3,12,8,10,9,11,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step105893 : Forces 14 118 13 [1,3,0,8,10,9,11,6,12,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step145527 : Forces 14 118 14 [1,3,0,8,10,9,11,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145528 : Forces 14 118 14 [1,3,13,8,10,9,11,6,0,12,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145529 : Forces 14 118 14 [1,3,0,8,10,9,11,6,13,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step145530 : Forces 14 118 14 [1,3,0,8,10,9,11,6,0,12,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step105894 : Forces 14 118 13 [1,3,0,8,10,9,11,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step145527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145529⟩, True.intro⟩, step145530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105895 : Forces 14 118 13 [1,3,0,8,10,9,11,6,0,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61280 : Forces 14 118 12 [1,3,0,8,10,9,11,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step105891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105893⟩, step105894⟩, step105895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105896 : Forces 14 118 13 [1,3,0,8,10,9,0,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step105897 : Forces 14 118 13 [1,3,12,8,10,9,0,6,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step105898 : Forces 14 118 13 [1,3,0,8,10,9,12,6,11,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step105899 : Forces 14 118 13 [1,3,0,8,10,9,0,6,11,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step105900 : Forces 14 118 13 [1,3,0,8,10,9,0,6,11,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61281 : Forces 14 118 12 [1,3,0,8,10,9,0,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step105896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105898⟩, True.intro⟩, True.intro⟩, step105899⟩, step105900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105901 : Forces 14 118 13 [1,3,0,8,10,9,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step105902 : Forces 14 118 13 [1,3,12,8,10,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step105903 : Forces 14 118 13 [1,3,0,8,10,9,12,6,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step105904 : Forces 14 118 13 [1,3,0,8,10,9,0,6,12,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step105905 : Forces 14 118 13 [1,3,0,8,10,9,0,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61282 : Forces 14 118 12 [1,3,0,8,10,9,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step105901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105903⟩, True.intro⟩, step105904⟩, True.intro⟩, step105905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61283 : Forces 14 118 12 [1,3,0,8,10,9,0,6,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32528 : Forces 14 118 11 [1,3,0,8,10,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61280⟩, True.intro⟩, step61281⟩, step61282⟩, step61283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61284 : Forces 14 118 12 [1,3,0,8,0,9,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step61285 : Forces 14 118 12 [1,3,11,8,0,9,10,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step61286 : Forces 14 118 12 [1,3,0,8,11,9,10,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step105906 : Forces 14 118 13 [1,3,0,8,0,9,10,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step105907 : Forces 14 118 13 [1,3,12,8,0,9,10,6,11,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145531 : Forces 14 118 14 [1,3,0,8,12,9,10,6,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step145532 : Forces 14 118 14 [1,3,13,8,12,9,10,6,11,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step145533 : Forces 14 118 14 [1,3,0,8,12,9,10,6,11,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145534 : Forces 14 118 14 [1,3,0,8,12,9,10,6,11,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step105908 : Forces 14 118 13 [1,3,0,8,12,9,10,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step145531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145533⟩, step145534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145535 : Forces 14 118 14 [1,3,0,8,0,9,10,6,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145536 : Forces 14 118 14 [1,3,13,8,0,9,10,6,11,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step145537 : Forces 14 118 14 [1,3,0,8,13,9,10,6,11,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145538 : Forces 14 118 14 [1,3,0,8,0,9,10,6,11,12,13,5,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step105909 : Forces 14 118 13 [1,3,0,8,0,9,10,6,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step145535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145536⟩, True.intro⟩, step145537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105910 : Forces 14 118 13 [1,3,0,8,0,9,10,6,11,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61287 : Forces 14 118 12 [1,3,0,8,0,9,10,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step105906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105907⟩, True.intro⟩, step105908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105909⟩, step105910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105911 : Forces 14 118 13 [1,3,0,8,0,9,10,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step105912 : Forces 14 118 13 [1,3,12,8,0,9,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145539 : Forces 14 118 14 [1,3,0,8,12,9,10,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145540 : Forces 14 118 14 [1,3,13,8,12,9,10,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145541 : Forces 14 118 14 [1,3,0,8,12,9,10,6,13,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step145542 : Forces 14 118 14 [1,3,0,8,12,9,10,6,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step105913 : Forces 14 118 13 [1,3,0,8,12,9,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step145539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145541⟩, True.intro⟩, step145542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145543 : Forces 14 118 14 [1,3,0,8,0,9,10,6,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145544 : Forces 14 118 14 [1,3,13,8,0,9,10,6,12,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step145545 : Forces 14 118 14 [1,3,0,8,13,9,10,6,12,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step145546 : Forces 14 118 14 [1,3,0,8,0,9,10,6,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step105914 : Forces 14 118 13 [1,3,0,8,0,9,10,6,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step145543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145544⟩, True.intro⟩, step145545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105915 : Forces 14 118 13 [1,3,0,8,0,9,10,6,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61288 : Forces 14 118 12 [1,3,0,8,0,9,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step105911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105912⟩, True.intro⟩, step105913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105914⟩, True.intro⟩, step105915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61289 : Forces 14 118 12 [1,3,0,8,0,9,10,6,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32529 : Forces 14 118 11 [1,3,0,8,0,9,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61285⟩, True.intro⟩, step61286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61287⟩, step61288⟩, step61289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61290 : Forces 14 118 12 [1,3,0,8,0,9,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step61291 : Forces 14 118 12 [1,3,11,8,0,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step105916 : Forces 14 118 13 [1,3,0,8,11,9,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step105917 : Forces 14 118 13 [1,3,12,8,11,9,0,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step105918 : Forces 14 118 13 [1,3,0,8,11,9,12,6,10,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step105919 : Forces 14 118 13 [1,3,0,8,11,9,0,6,10,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step105920 : Forces 14 118 13 [1,3,0,8,11,9,0,6,10,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61292 : Forces 14 118 12 [1,3,0,8,11,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step105916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105918⟩, True.intro⟩, True.intro⟩, step105919⟩, step105920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105921 : Forces 14 118 13 [1,3,0,8,0,9,11,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step105922 : Forces 14 118 13 [1,3,12,8,0,9,11,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step105923 : Forces 14 118 13 [1,3,0,8,12,9,11,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step145547 : Forces 14 118 14 [1,3,0,8,0,9,11,6,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145548 : Forces 14 118 14 [1,3,13,8,0,9,11,6,10,12,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step145549 : Forces 14 118 14 [1,3,0,8,13,9,11,6,10,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step145550 : Forces 14 118 14 [1,3,0,8,0,9,11,6,10,12,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step105924 : Forces 14 118 13 [1,3,0,8,0,9,11,6,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step145547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145548⟩, True.intro⟩, step145549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105925 : Forces 14 118 13 [1,3,0,8,0,9,11,6,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61293 : Forces 14 118 12 [1,3,0,8,0,9,11,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step105921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105922⟩, True.intro⟩, step105923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105924⟩, step105925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105926 : Forces 14 118 13 [1,3,0,8,0,9,0,6,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step105927 : Forces 14 118 13 [1,3,12,8,0,9,0,6,10,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step105928 : Forces 14 118 13 [1,3,0,8,12,9,0,6,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step105929 : Forces 14 118 13 [1,3,0,8,0,9,12,6,10,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step105930 : Forces 14 118 13 [1,3,0,8,0,9,0,6,10,11,12,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step61294 : Forces 14 118 12 [1,3,0,8,0,9,0,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step105926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105927⟩, True.intro⟩, step105928⟩, True.intro⟩, step105929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61295 : Forces 14 118 12 [1,3,0,8,0,9,0,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32530 : Forces 14 118 11 [1,3,0,8,0,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step61290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61291⟩, True.intro⟩, step61292⟩, True.intro⟩, step61293⟩, True.intro⟩, True.intro⟩, step61294⟩, step61295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61296 : Forces 14 118 12 [1,3,0,8,0,9,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step61297 : Forces 14 118 12 [1,3,11,8,0,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad454a4a0990730d18a40a51852882942),(1,p 0x6cb5a8a94941320e61a2948)] ?_
  decide +kernel

theorem step105931 : Forces 14 118 13 [1,3,0,8,11,9,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step105932 : Forces 14 118 13 [1,3,12,8,11,9,0,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step145551 : Forces 14 118 14 [1,3,0,8,11,9,12,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step145552 : Forces 14 118 14 [1,3,13,8,11,9,12,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step145553 : Forces 14 118 14 [1,3,0,8,11,9,12,6,13,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step145554 : Forces 14 118 14 [1,3,0,8,11,9,12,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step105933 : Forces 14 118 13 [1,3,0,8,11,9,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step145551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145553⟩, True.intro⟩, step145554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105934 : Forces 14 118 13 [1,3,0,8,11,9,0,6,12,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step105935 : Forces 14 118 13 [1,3,0,8,11,9,0,6,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61298 : Forces 14 118 12 [1,3,0,8,11,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step105931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105933⟩, True.intro⟩, step105934⟩, True.intro⟩, step105935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105936 : Forces 14 118 13 [1,3,0,8,0,9,11,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step105937 : Forces 14 118 13 [1,3,12,8,0,9,11,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step105938 : Forces 14 118 13 [1,3,0,8,12,9,11,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step145555 : Forces 14 118 14 [1,3,0,8,0,9,11,6,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145556 : Forces 14 118 14 [1,3,13,8,0,9,11,6,12,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step145557 : Forces 14 118 14 [1,3,0,8,13,9,11,6,12,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step145558 : Forces 14 118 14 [1,3,0,8,0,9,11,6,12,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step105939 : Forces 14 118 13 [1,3,0,8,0,9,11,6,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step145555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145556⟩, True.intro⟩, step145557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105940 : Forces 14 118 13 [1,3,0,8,0,9,11,6,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61299 : Forces 14 118 12 [1,3,0,8,0,9,11,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step105936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105937⟩, True.intro⟩, step105938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105939⟩, True.intro⟩, step105940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105941 : Forces 14 118 13 [1,3,0,8,0,9,0,6,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step105942 : Forces 14 118 13 [1,3,12,8,0,9,0,6,11,10,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51120e61a3148)] ?_
  decide +kernel

theorem step105943 : Forces 14 118 13 [1,3,0,8,12,9,0,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step105944 : Forces 14 118 13 [1,3,0,8,0,9,12,6,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step105945 : Forces 14 118 13 [1,3,0,8,0,9,0,6,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61300 : Forces 14 118 12 [1,3,0,8,0,9,0,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step105941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105942⟩, True.intro⟩, step105943⟩, True.intro⟩, step105944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105946 : Forces 14 118 13 [1,3,0,8,0,9,0,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step105947 : Forces 14 118 13 [1,3,12,8,0,9,0,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step105948 : Forces 14 118 13 [1,3,0,8,12,9,0,6,0,10,11,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step105949 : Forces 14 118 13 [1,3,0,8,0,9,12,6,0,10,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step105950 : Forces 14 118 13 [1,3,0,8,0,9,0,6,12,10,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step61301 : Forces 14 118 12 [1,3,0,8,0,9,0,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step105946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105947⟩, True.intro⟩, step105948⟩, True.intro⟩, step105949⟩, True.intro⟩, step105950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32531 : Forces 14 118 11 [1,3,0,8,0,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step61296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61297⟩, True.intro⟩, step61298⟩, True.intro⟩, step61299⟩, True.intro⟩, step61300⟩, True.intro⟩, step61301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61302 : Forces 14 118 12 [1,3,0,8,0,9,0,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step61303 : Forces 14 118 12 [1,3,11,8,0,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step105951 : Forces 14 118 13 [1,3,0,8,11,9,0,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step105952 : Forces 14 118 13 [1,3,12,8,11,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step145559 : Forces 14 118 14 [1,3,0,8,11,9,12,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step145560 : Forces 14 118 14 [1,3,13,8,11,9,12,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step145561 : Forces 14 118 14 [1,3,0,8,11,9,12,6,13,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step145562 : Forces 14 118 14 [1,3,0,8,11,9,12,6,0,13,10,5,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step105953 : Forces 14 118 13 [1,3,0,8,11,9,12,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step145559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145561⟩, step145562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145563 : Forces 14 118 14 [1,3,0,8,11,9,0,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step145564 : Forces 14 118 14 [1,3,13,8,11,9,0,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step145565 : Forces 14 118 14 [1,3,0,8,11,9,13,6,12,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step145566 : Forces 14 118 14 [1,3,0,8,11,9,0,6,12,13,10,5,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step105954 : Forces 14 118 13 [1,3,0,8,11,9,0,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step145563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145565⟩, True.intro⟩, True.intro⟩, step145566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145567 : Forces 14 118 14 [1,3,0,8,11,9,0,6,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145568 : Forces 14 118 14 [1,3,13,8,11,9,0,6,0,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step145569 : Forces 14 118 14 [1,3,0,8,11,9,13,6,0,12,10,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step145570 : Forces 14 118 14 [1,3,0,8,11,9,0,6,13,12,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step105955 : Forces 14 118 13 [1,3,0,8,11,9,0,6,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step145567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145569⟩, True.intro⟩, step145570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61304 : Forces 14 118 12 [1,3,0,8,11,9,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step105951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105953⟩, True.intro⟩, step105954⟩, step105955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61305 : Forces 14 118 12 [1,3,0,8,0,9,11,6,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step61306 : Forces 14 118 12 [1,3,0,8,0,9,0,6,11,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step105956 : Forces 14 118 13 [1,3,0,8,0,9,0,6,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step105957 : Forces 14 118 13 [1,3,12,8,0,9,0,6,0,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step105958 : Forces 14 118 13 [1,3,0,8,12,9,0,6,0,11,10,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step105959 : Forces 14 118 13 [1,3,0,8,0,9,12,6,0,11,10,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step105960 : Forces 14 118 13 [1,3,0,8,0,9,0,6,12,11,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step61307 : Forces 14 118 12 [1,3,0,8,0,9,0,6,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step105956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105957⟩, True.intro⟩, step105958⟩, True.intro⟩, step105959⟩, True.intro⟩, step105960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32532 : Forces 14 118 11 [1,3,0,8,0,9,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step61302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61303⟩, True.intro⟩, step61304⟩, True.intro⟩, step61305⟩, True.intro⟩, step61306⟩, step61307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17483 : Forces 14 118 10 [1,3,0,8,0,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32527⟩, True.intro⟩, step32528⟩, True.intro⟩, step32529⟩, True.intro⟩, step32530⟩, step32531⟩, step32532⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
