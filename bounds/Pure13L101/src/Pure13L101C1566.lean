import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87286 : Forces 13 101 10 [1,7,0,4,0,0,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step87287 : Forces 13 101 10 [1,7,9,4,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step149068 : Forces 13 101 11 [1,7,0,4,9,0,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step149069 : Forces 13 101 11 [1,7,10,4,9,0,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step227278 : Forces 13 101 12 [1,7,0,4,9,10,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step227279 : Forces 13 101 12 [1,7,11,4,9,10,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step320500 : Forces 13 101 13 [1,7,0,4,9,10,11,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320501 : Forces 13 101 13 [1,7,12,4,9,10,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step425196 : Forces 13 101 15 [1,7,0,4,9,10,11,6,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425197 : Forces 13 101 15 [1,7,14,4,9,10,11,6,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step425198 : Forces 13 101 15 [1,7,0,4,9,10,11,6,12,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step388711 : Forces 13 101 14 [1,7,0,4,9,10,11,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step425196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320502 : Forces 13 101 13 [1,7,0,4,9,10,11,6,12,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388711
  decide +kernel

theorem step320503 : Forces 13 101 13 [1,7,0,4,9,10,11,6,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227280 : Forces 13 101 12 [1,7,0,4,9,10,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step320500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320502⟩, step320503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320504 : Forces 13 101 13 [1,7,0,4,9,10,0,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320505 : Forces 13 101 13 [1,7,12,4,9,10,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step425199 : Forces 13 101 15 [1,7,0,4,9,10,12,6,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425200 : Forces 13 101 15 [1,7,14,4,9,10,12,6,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step425201 : Forces 13 101 15 [1,7,0,4,9,10,12,6,11,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step388712 : Forces 13 101 14 [1,7,0,4,9,10,12,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step425199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320506 : Forces 13 101 13 [1,7,0,4,9,10,12,6,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388712
  decide +kernel

theorem step320507 : Forces 13 101 13 [1,7,0,4,9,10,0,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227281 : Forces 13 101 12 [1,7,0,4,9,10,0,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step320504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320506⟩, True.intro⟩, True.intro⟩, step320507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320508 : Forces 13 101 13 [1,7,0,4,9,10,0,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step320509 : Forces 13 101 13 [1,7,12,4,9,10,0,6,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step441839 : Forces 13 101 16 [1,7,0,4,9,10,12,6,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441840 : Forces 13 101 16 [1,7,15,4,9,10,12,6,0,11,3,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step441841 : Forces 13 101 16 [1,7,0,4,9,10,12,6,15,11,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step425202 : Forces 13 101 15 [1,7,0,4,9,10,12,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step441839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388713 : Forces 13 101 14 [1,7,0,4,9,10,12,6,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425202
  decide +kernel

theorem step320510 : Forces 13 101 13 [1,7,0,4,9,10,12,6,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step388713
  decide +kernel

theorem step320511 : Forces 13 101 13 [1,7,0,4,9,10,0,6,12,11,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step227282 : Forces 13 101 12 [1,7,0,4,9,10,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step320508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320510⟩, True.intro⟩, step320511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149070 : Forces 13 101 11 [1,7,0,4,9,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227280⟩, True.intro⟩, step227281⟩, step227282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227283 : Forces 13 101 12 [1,7,0,4,9,0,10,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step320512 : Forces 13 101 13 [1,7,11,4,9,0,10,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step320513 : Forces 13 101 13 [1,7,11,4,9,12,10,6,0,0,3,2] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step320514 : Forces 13 101 13 [1,7,11,4,9,0,10,6,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step320515 : Forces 13 101 13 [1,7,11,4,9,0,10,6,0,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227284 : Forces 13 101 12 [1,7,11,4,9,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step320512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320513⟩, True.intro⟩, True.intro⟩, step320514⟩, step320515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320516 : Forces 13 101 13 [1,7,0,4,9,11,10,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320517 : Forces 13 101 13 [1,7,12,4,9,11,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step425203 : Forces 13 101 15 [1,7,0,4,9,11,10,6,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425204 : Forces 13 101 15 [1,7,14,4,9,11,10,6,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step441842 : Forces 13 101 16 [1,7,0,4,9,11,10,6,12,14,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step441843 : Forces 13 101 16 [1,7,15,4,9,11,10,6,12,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step425205 : Forces 13 101 15 [1,7,0,4,9,11,10,6,12,14,3,2] [] Required := by
  refine splitGap ?_ step441842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388714 : Forces 13 101 14 [1,7,0,4,9,11,10,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step425203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320518 : Forces 13 101 13 [1,7,0,4,9,11,10,6,12,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388714
  decide +kernel

theorem step425206 : Forces 13 101 15 [1,7,0,4,9,11,10,6,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step425207 : Forces 13 101 15 [1,7,14,4,9,11,10,6,0,12,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step425208 : Forces 13 101 15 [1,7,0,4,9,11,10,6,14,12,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step388715 : Forces 13 101 14 [1,7,0,4,9,11,10,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step425206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320519 : Forces 13 101 13 [1,7,0,4,9,11,10,6,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step388715
  decide +kernel

theorem step227285 : Forces 13 101 12 [1,7,0,4,9,11,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step320516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320518⟩, step320519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320520 : Forces 13 101 13 [1,7,0,4,9,0,10,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320521 : Forces 13 101 13 [1,7,12,4,9,0,10,6,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step425209 : Forces 13 101 15 [1,7,0,4,9,12,10,6,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425210 : Forces 13 101 15 [1,7,14,4,9,12,10,6,11,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step425211 : Forces 13 101 15 [1,7,0,4,9,12,10,6,11,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step388716 : Forces 13 101 14 [1,7,0,4,9,12,10,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step425209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320522 : Forces 13 101 13 [1,7,0,4,9,12,10,6,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388716
  decide +kernel

theorem step320523 : Forces 13 101 13 [1,7,0,4,9,0,10,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227286 : Forces 13 101 12 [1,7,0,4,9,0,10,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step320520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320521⟩, True.intro⟩, True.intro⟩, step320522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227287 : Forces 13 101 12 [1,7,0,4,9,0,10,6,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149071 : Forces 13 101 11 [1,7,0,4,9,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227284⟩, True.intro⟩, True.intro⟩, step227285⟩, True.intro⟩, True.intro⟩, step227286⟩, step227287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227288 : Forces 13 101 12 [1,7,0,4,9,0,0,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step227289 : Forces 13 101 12 [1,7,11,4,9,0,0,6,10,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x32629231482699062873103186),(1,p 0x19314914a4134473143188)] ?_
  decide +kernel

theorem step320524 : Forces 13 101 13 [1,7,0,4,9,11,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320525 : Forces 13 101 13 [1,7,12,4,9,11,0,6,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step425212 : Forces 13 101 15 [1,7,0,4,9,11,12,6,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425213 : Forces 13 101 15 [1,7,14,4,9,11,12,6,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step425214 : Forces 13 101 15 [1,7,0,4,9,11,12,6,10,14,3,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step388717 : Forces 13 101 14 [1,7,0,4,9,11,12,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step425212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320526 : Forces 13 101 13 [1,7,0,4,9,11,12,6,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388717
  decide +kernel

theorem step425215 : Forces 13 101 15 [1,7,0,4,9,11,0,6,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step425216 : Forces 13 101 15 [1,7,14,4,9,11,0,6,10,12,3,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step425217 : Forces 13 101 15 [1,7,0,4,9,11,14,6,10,12,3,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step388718 : Forces 13 101 14 [1,7,0,4,9,11,0,6,10,12,3,2] [] Required := by
  refine splitGap ?_ step425215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320527 : Forces 13 101 13 [1,7,0,4,9,11,0,6,10,12,3,2] [] Required := by
  refine advance 3 5 ?_ step388718
  decide +kernel

theorem step227290 : Forces 13 101 12 [1,7,0,4,9,11,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step320524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320526⟩, True.intro⟩, True.intro⟩, step320527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320528 : Forces 13 101 13 [1,7,0,4,9,0,11,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320529 : Forces 13 101 13 [1,7,12,4,9,0,11,6,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step425218 : Forces 13 101 15 [1,7,0,4,9,12,11,6,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425219 : Forces 13 101 15 [1,7,14,4,9,12,11,6,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step425220 : Forces 13 101 15 [1,7,0,4,9,12,11,6,10,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step388719 : Forces 13 101 14 [1,7,0,4,9,12,11,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step425218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320530 : Forces 13 101 13 [1,7,0,4,9,12,11,6,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step388719
  decide +kernel

theorem step320531 : Forces 13 101 13 [1,7,0,4,9,0,11,6,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227291 : Forces 13 101 12 [1,7,0,4,9,0,11,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step320528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320529⟩, True.intro⟩, True.intro⟩, step320530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227292 : Forces 13 101 12 [1,7,0,4,9,0,0,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149072 : Forces 13 101 11 [1,7,0,4,9,0,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step227288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227289⟩, True.intro⟩, True.intro⟩, step227290⟩, step227291⟩, True.intro⟩, True.intro⟩, step227292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149073 : Forces 13 101 11 [1,7,0,4,9,0,0,6,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step87288 : Forces 13 101 10 [1,7,0,4,9,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149069⟩, True.intro⟩, True.intro⟩, step149070⟩, step149071⟩, True.intro⟩, step149072⟩, step149073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149074 : Forces 13 101 11 [1,7,0,4,0,9,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step227293 : Forces 13 101 12 [1,7,10,4,0,9,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step227294 : Forces 13 101 12 [1,7,10,4,11,9,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step227295 : Forces 13 101 12 [1,7,10,4,0,9,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step227296 : Forces 13 101 12 [1,7,10,4,0,9,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step227297 : Forces 13 101 12 [1,7,10,4,0,9,0,6,0,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step149075 : Forces 13 101 11 [1,7,10,4,0,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227294⟩, True.intro⟩, step227295⟩, True.intro⟩, step227296⟩, step227297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227298 : Forces 13 101 12 [1,7,0,4,10,9,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step227299 : Forces 13 101 12 [1,7,11,4,10,9,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step320532 : Forces 13 101 13 [1,7,0,4,10,9,11,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320533 : Forces 13 101 13 [1,7,12,4,10,9,11,6,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step388720 : Forces 13 101 14 [1,7,0,4,10,9,11,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388721 : Forces 13 101 14 [1,7,13,4,10,9,11,6,12,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step388722 : Forces 13 101 14 [1,7,0,4,10,9,11,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step320534 : Forces 13 101 13 [1,7,0,4,10,9,11,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step388720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320535 : Forces 13 101 13 [1,7,0,4,10,9,11,6,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227300 : Forces 13 101 12 [1,7,0,4,10,9,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step320532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320534⟩, step320535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320536 : Forces 13 101 13 [1,7,0,4,10,9,0,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320537 : Forces 13 101 13 [1,7,12,4,10,9,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step388723 : Forces 13 101 14 [1,7,0,4,10,9,12,6,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388724 : Forces 13 101 14 [1,7,13,4,10,9,12,6,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step388725 : Forces 13 101 14 [1,7,0,4,10,9,12,6,11,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step320538 : Forces 13 101 13 [1,7,0,4,10,9,12,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step388723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320539 : Forces 13 101 13 [1,7,0,4,10,9,0,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227301 : Forces 13 101 12 [1,7,0,4,10,9,0,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step320536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320538⟩, True.intro⟩, True.intro⟩, step320539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227302 : Forces 13 101 12 [1,7,0,4,10,9,0,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149076 : Forces 13 101 11 [1,7,0,4,10,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227300⟩, True.intro⟩, step227301⟩, step227302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227303 : Forces 13 101 12 [1,7,0,4,0,9,10,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step227304 : Forces 13 101 12 [1,7,11,4,0,9,10,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step320540 : Forces 13 101 13 [1,7,0,4,11,9,10,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320541 : Forces 13 101 13 [1,7,12,4,11,9,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step388726 : Forces 13 101 14 [1,7,0,4,11,9,10,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388727 : Forces 13 101 14 [1,7,13,4,11,9,10,6,12,0,3,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step388728 : Forces 13 101 14 [1,7,0,4,11,9,10,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step320542 : Forces 13 101 13 [1,7,0,4,11,9,10,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step388726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320543 : Forces 13 101 13 [1,7,0,4,11,9,10,6,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227305 : Forces 13 101 12 [1,7,0,4,11,9,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step320540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320542⟩, step320543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320544 : Forces 13 101 13 [1,7,0,4,0,9,10,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320545 : Forces 13 101 13 [1,7,12,4,0,9,10,6,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step320546 : Forces 13 101 13 [1,7,0,4,12,9,10,6,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step320547 : Forces 13 101 13 [1,7,0,4,0,9,10,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227306 : Forces 13 101 12 [1,7,0,4,0,9,10,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step320544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320545⟩, True.intro⟩, step320546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227307 : Forces 13 101 12 [1,7,0,4,0,9,10,6,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149077 : Forces 13 101 11 [1,7,0,4,0,9,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227304⟩, True.intro⟩, step227305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227306⟩, step227307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227308 : Forces 13 101 12 [1,7,0,4,0,9,0,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step320548 : Forces 13 101 13 [1,7,11,4,0,9,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320549 : Forces 13 101 13 [1,7,11,4,12,9,0,6,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320550 : Forces 13 101 13 [1,7,11,4,0,9,12,6,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step320551 : Forces 13 101 13 [1,7,11,4,0,9,0,6,10,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227309 : Forces 13 101 12 [1,7,11,4,0,9,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step320548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320549⟩, True.intro⟩, step320550⟩, True.intro⟩, True.intro⟩, step320551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320552 : Forces 13 101 13 [1,7,0,4,11,9,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320553 : Forces 13 101 13 [1,7,12,4,11,9,0,6,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step388729 : Forces 13 101 14 [1,7,0,4,11,9,12,6,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388730 : Forces 13 101 14 [1,7,13,4,11,9,12,6,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step388731 : Forces 13 101 14 [1,7,0,4,11,9,12,6,10,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step320554 : Forces 13 101 13 [1,7,0,4,11,9,12,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step388729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320555 : Forces 13 101 13 [1,7,0,4,11,9,0,6,10,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227310 : Forces 13 101 12 [1,7,0,4,11,9,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step320552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320554⟩, True.intro⟩, True.intro⟩, step320555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320556 : Forces 13 101 13 [1,7,0,4,0,9,11,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320557 : Forces 13 101 13 [1,7,12,4,0,9,11,6,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320558 : Forces 13 101 13 [1,7,0,4,12,9,11,6,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320559 : Forces 13 101 13 [1,7,0,4,0,9,11,6,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227311 : Forces 13 101 12 [1,7,0,4,0,9,11,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step320556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320557⟩, True.intro⟩, step320558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227312 : Forces 13 101 12 [1,7,0,4,0,9,0,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149078 : Forces 13 101 11 [1,7,0,4,0,9,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step227308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227309⟩, True.intro⟩, step227310⟩, True.intro⟩, step227311⟩, True.intro⟩, True.intro⟩, step227312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227313 : Forces 13 101 12 [1,7,0,4,0,9,0,6,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step227314 : Forces 13 101 12 [1,7,11,4,0,9,0,6,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step227315 : Forces 13 101 12 [1,7,0,4,11,9,0,6,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step320560 : Forces 13 101 13 [1,7,0,4,0,9,11,6,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step320561 : Forces 13 101 13 [1,7,12,4,0,9,11,6,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step425221 : Forces 13 101 15 [1,7,0,4,12,9,11,6,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step425222 : Forces 13 101 15 [1,7,14,4,12,9,11,6,0,10,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step425223 : Forces 13 101 15 [1,7,0,4,12,9,11,6,14,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step388732 : Forces 13 101 14 [1,7,0,4,12,9,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step425221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320562 : Forces 13 101 13 [1,7,0,4,12,9,11,6,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388732
  decide +kernel

theorem step320563 : Forces 13 101 13 [1,7,0,4,0,9,11,6,12,10,3,2] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step227316 : Forces 13 101 12 [1,7,0,4,0,9,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step320560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320561⟩, True.intro⟩, step320562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227317 : Forces 13 101 12 [1,7,0,4,0,9,0,6,11,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step149079 : Forces 13 101 11 [1,7,0,4,0,9,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step227313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227314⟩, True.intro⟩, step227315⟩, True.intro⟩, step227316⟩, True.intro⟩, step227317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87289 : Forces 13 101 10 [1,7,0,4,0,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149075⟩, True.intro⟩, step149076⟩, True.intro⟩, step149077⟩, True.intro⟩, step149078⟩, step149079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149080 : Forces 13 101 11 [1,7,0,4,0,0,9,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step149081 : Forces 13 101 11 [1,7,10,4,0,0,9,6,0,0,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x194c94a07962948)] ?_
  decide +kernel

theorem step227318 : Forces 13 101 12 [1,7,0,4,10,0,9,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step227319 : Forces 13 101 12 [1,7,11,4,10,0,9,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step320564 : Forces 13 101 13 [1,7,0,4,10,11,9,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320565 : Forces 13 101 13 [1,7,12,4,10,11,9,6,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step388733 : Forces 13 101 14 [1,7,0,4,10,11,9,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388734 : Forces 13 101 14 [1,7,13,4,10,11,9,6,12,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step388735 : Forces 13 101 14 [1,7,0,4,10,11,9,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step320566 : Forces 13 101 13 [1,7,0,4,10,11,9,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step388733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320567 : Forces 13 101 13 [1,7,0,4,10,11,9,6,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step227320 : Forces 13 101 12 [1,7,0,4,10,11,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step320564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320566⟩, step320567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320568 : Forces 13 101 13 [1,7,0,4,10,0,9,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320569 : Forces 13 101 13 [1,7,12,4,10,0,9,6,11,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step320570 : Forces 13 101 13 [1,7,0,4,10,12,9,6,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step320571 : Forces 13 101 13 [1,7,0,4,10,0,9,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227321 : Forces 13 101 12 [1,7,0,4,10,0,9,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step320568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320569⟩, True.intro⟩, True.intro⟩, step320570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227322 : Forces 13 101 12 [1,7,0,4,10,0,9,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149082 : Forces 13 101 11 [1,7,0,4,10,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227319⟩, True.intro⟩, True.intro⟩, step227320⟩, True.intro⟩, True.intro⟩, step227321⟩, step227322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227323 : Forces 13 101 12 [1,7,0,4,0,10,9,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step227324 : Forces 13 101 12 [1,7,11,4,0,10,9,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step227325 : Forces 13 101 12 [1,7,0,4,11,10,9,6,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step320572 : Forces 13 101 13 [1,7,0,4,0,10,9,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320573 : Forces 13 101 13 [1,7,12,4,0,10,9,6,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step320574 : Forces 13 101 13 [1,7,0,4,12,10,9,6,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step320575 : Forces 13 101 13 [1,7,0,4,0,10,9,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227326 : Forces 13 101 12 [1,7,0,4,0,10,9,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step320572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320573⟩, True.intro⟩, step320574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320576 : Forces 13 101 13 [1,7,0,4,0,10,9,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step320577 : Forces 13 101 13 [1,7,12,4,0,10,9,6,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step320578 : Forces 13 101 13 [1,7,0,4,12,10,9,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step388736 : Forces 13 101 14 [1,7,0,4,0,10,9,6,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step388737 : Forces 13 101 14 [1,7,13,4,0,10,9,6,12,11,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step388738 : Forces 13 101 14 [1,7,0,4,13,10,9,6,12,11,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step320579 : Forces 13 101 13 [1,7,0,4,0,10,9,6,12,11,3,2] [] Required := by
  refine splitGap ?_ step388736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388737⟩, True.intro⟩, step388738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227327 : Forces 13 101 12 [1,7,0,4,0,10,9,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step320576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320577⟩, True.intro⟩, step320578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149083 : Forces 13 101 11 [1,7,0,4,0,10,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227324⟩, True.intro⟩, step227325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227326⟩, step227327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227328 : Forces 13 101 12 [1,7,0,4,0,0,9,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227329 : Forces 13 101 12 [1,7,11,4,0,0,9,6,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step227330 : Forces 13 101 12 [1,7,0,4,11,0,9,6,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step320580 : Forces 13 101 13 [1,7,0,4,0,11,9,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320581 : Forces 13 101 13 [1,7,12,4,0,11,9,6,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320582 : Forces 13 101 13 [1,7,0,4,12,11,9,6,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320583 : Forces 13 101 13 [1,7,0,4,0,11,9,6,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step227331 : Forces 13 101 12 [1,7,0,4,0,11,9,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step320580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320581⟩, True.intro⟩, step320582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227332 : Forces 13 101 12 [1,7,0,4,0,0,9,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149084 : Forces 13 101 11 [1,7,0,4,0,0,9,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step227328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227329⟩, True.intro⟩, step227330⟩, step227331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149085 : Forces 13 101 11 [1,7,0,4,0,0,9,6,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87290 : Forces 13 101 10 [1,7,0,4,0,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149081⟩, True.intro⟩, step149082⟩, step149083⟩, True.intro⟩, True.intro⟩, step149084⟩, step149085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149086 : Forces 13 101 11 [1,7,0,4,0,0,0,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step227333 : Forces 13 101 12 [1,7,10,4,0,0,0,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step227334 : Forces 13 101 12 [1,7,10,4,11,0,0,6,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step320584 : Forces 13 101 13 [1,7,10,4,0,11,0,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step388739 : Forces 13 101 14 [1,7,10,4,12,11,0,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step451008 : Forces 13 101 21 [1,7,10,4,12,11,13,6,9,0,3,2] [20] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step451009 : Forces 13 101 21 [1,7,10,4,12,11,13,6,9,20,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step450979 : Forces 13 101 20 [1,7,10,4,12,11,13,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step451008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step451009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450831 : Forces 13 101 19 [1,7,10,4,12,11,13,6,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step450979
  decide +kernel

theorem step450343 : Forces 13 101 18 [1,7,10,4,12,11,13,6,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step450831
  decide +kernel

theorem step448480 : Forces 13 101 17 [1,7,10,4,12,11,13,6,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step450343
  decide +kernel

theorem step441844 : Forces 13 101 16 [1,7,10,4,12,11,13,6,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step448480
  decide +kernel

theorem step425224 : Forces 13 101 15 [1,7,10,4,12,11,13,6,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step441844
  decide +kernel

theorem step388740 : Forces 13 101 14 [1,7,10,4,12,11,13,6,9,0,3,2] [] Required := by
  refine advance 2 4 ?_ step425224
  decide +kernel

theorem step388741 : Forces 13 101 14 [1,7,10,4,12,11,0,6,9,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step320585 : Forces 13 101 13 [1,7,10,4,12,11,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step388739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388740⟩, True.intro⟩, True.intro⟩, step388741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320586 : Forces 13 101 13 [1,7,10,4,0,11,12,6,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step320587 : Forces 13 101 13 [1,7,10,4,0,11,0,6,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step227335 : Forces 13 101 12 [1,7,10,4,0,11,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step320584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320585⟩, True.intro⟩, step320586⟩, True.intro⟩, True.intro⟩, step320587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227336 : Forces 13 101 12 [1,7,10,4,0,0,11,6,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step227337 : Forces 13 101 12 [1,7,10,4,0,0,0,6,9,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step149087 : Forces 13 101 11 [1,7,10,4,0,0,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step227333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227334⟩, step227335⟩, step227336⟩, True.intro⟩, True.intro⟩, step227337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227338 : Forces 13 101 12 [1,7,0,4,10,0,0,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step227339 : Forces 13 101 12 [1,7,11,4,10,0,0,6,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step320588 : Forces 13 101 13 [1,7,0,4,10,11,0,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320589 : Forces 13 101 13 [1,7,12,4,10,11,0,6,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step388742 : Forces 13 101 14 [1,7,0,4,10,11,12,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step388743 : Forces 13 101 14 [1,7,13,4,10,11,12,6,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step388744 : Forces 13 101 14 [1,7,0,4,10,11,12,6,9,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step320590 : Forces 13 101 13 [1,7,0,4,10,11,12,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step388742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320591 : Forces 13 101 13 [1,7,0,4,10,11,0,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step227340 : Forces 13 101 12 [1,7,0,4,10,11,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step320588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320590⟩, True.intro⟩, True.intro⟩, step320591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320592 : Forces 13 101 13 [1,7,0,4,10,0,11,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320593 : Forces 13 101 13 [1,7,12,4,10,0,11,6,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step320594 : Forces 13 101 13 [1,7,0,4,10,12,11,6,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step320595 : Forces 13 101 13 [1,7,0,4,10,0,11,6,9,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227341 : Forces 13 101 12 [1,7,0,4,10,0,11,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step320592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320593⟩, True.intro⟩, True.intro⟩, step320594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227342 : Forces 13 101 12 [1,7,0,4,10,0,0,6,9,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149088 : Forces 13 101 11 [1,7,0,4,10,0,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step227338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227339⟩, True.intro⟩, True.intro⟩, step227340⟩, step227341⟩, True.intro⟩, True.intro⟩, step227342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227343 : Forces 13 101 12 [1,7,0,4,0,10,0,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step227344 : Forces 13 101 12 [1,7,11,4,0,10,0,6,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step227345 : Forces 13 101 12 [1,7,0,4,11,10,0,6,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step320596 : Forces 13 101 13 [1,7,0,4,0,10,11,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step388745 : Forces 13 101 14 [1,7,12,4,0,10,11,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step388746 : Forces 13 101 14 [1,7,12,4,13,10,11,6,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step388747 : Forces 13 101 14 [1,7,12,4,0,10,11,6,9,13,3,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step320597 : Forces 13 101 13 [1,7,12,4,0,10,11,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step388745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320598 : Forces 13 101 13 [1,7,0,4,12,10,11,6,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step320599 : Forces 13 101 13 [1,7,0,4,0,10,11,6,9,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227346 : Forces 13 101 12 [1,7,0,4,0,10,11,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step320596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320597⟩, True.intro⟩, step320598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227347 : Forces 13 101 12 [1,7,0,4,0,10,0,6,9,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step149089 : Forces 13 101 11 [1,7,0,4,0,10,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step227343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227344⟩, True.intro⟩, step227345⟩, True.intro⟩, step227346⟩, True.intro⟩, True.intro⟩, step227347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227348 : Forces 13 101 12 [1,7,0,4,0,0,10,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227349 : Forces 13 101 12 [1,7,11,4,0,0,10,6,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step227350 : Forces 13 101 12 [1,7,0,4,11,0,10,6,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step320600 : Forces 13 101 13 [1,7,0,4,0,11,10,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320601 : Forces 13 101 13 [1,7,12,4,0,11,10,6,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step320602 : Forces 13 101 13 [1,7,0,4,12,11,10,6,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step320603 : Forces 13 101 13 [1,7,0,4,0,11,10,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step227351 : Forces 13 101 12 [1,7,0,4,0,11,10,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step320600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320601⟩, True.intro⟩, step320602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227352 : Forces 13 101 12 [1,7,0,4,0,0,10,6,9,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149090 : Forces 13 101 11 [1,7,0,4,0,0,10,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step227348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227349⟩, True.intro⟩, step227350⟩, step227351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149091 : Forces 13 101 11 [1,7,0,4,0,0,0,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87291 : Forces 13 101 10 [1,7,0,4,0,0,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step149086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149087⟩, True.intro⟩, step149088⟩, step149089⟩, step149090⟩, True.intro⟩, True.intro⟩, step149091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149092 : Forces 13 101 11 [1,7,0,4,0,0,0,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step149093 : Forces 13 101 11 [1,7,10,4,0,0,0,6,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step149094 : Forces 13 101 11 [1,7,0,4,10,0,0,6,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step227353 : Forces 13 101 12 [1,7,0,4,0,10,0,6,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step227354 : Forces 13 101 12 [1,7,11,4,0,10,0,6,0,9,3,2] [] Required := by
  refine priced 10001 [(1429,p 0xc92941120e61a3148),(1428,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step388748 : Forces 13 101 14 [1,7,0,4,11,10,0,6,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step388749 : Forces 13 101 14 [1,7,13,4,11,10,0,6,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step448481 : Forces 13 101 17 [1,7,0,4,11,10,13,6,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448482 : Forces 13 101 17 [1,7,16,4,11,10,13,6,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 23 ?_
  decide +kernel

theorem step448483 : Forces 13 101 17 [1,7,0,4,11,10,13,6,16,9,3,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step441845 : Forces 13 101 16 [1,7,0,4,11,10,13,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step448481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425225 : Forces 13 101 15 [1,7,0,4,11,10,13,6,0,9,3,2] [] Required := by
  refine advance 3 5 ?_ step441845
  decide +kernel

theorem step388750 : Forces 13 101 14 [1,7,0,4,11,10,13,6,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425225
  decide +kernel

theorem step388751 : Forces 13 101 14 [1,7,0,4,11,10,0,6,13,9,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step320604 : Forces 13 101 13 [1,7,0,4,11,10,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step388748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388750⟩, True.intro⟩, step388751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227355 : Forces 13 101 12 [1,7,0,4,11,10,0,6,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step320604
  decide +kernel

theorem step388752 : Forces 13 101 14 [1,7,0,4,0,10,11,6,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step388753 : Forces 13 101 14 [1,7,13,4,0,10,11,6,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step388754 : Forces 13 101 14 [1,7,0,4,13,10,11,6,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step388755 : Forces 13 101 14 [1,7,0,4,0,10,11,6,13,9,3,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step320605 : Forces 13 101 13 [1,7,0,4,0,10,11,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step388752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388753⟩, True.intro⟩, step388754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227356 : Forces 13 101 12 [1,7,0,4,0,10,11,6,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step320605
  decide +kernel

theorem step227357 : Forces 13 101 12 [1,7,0,4,0,10,0,6,11,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step149095 : Forces 13 101 11 [1,7,0,4,0,10,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step227353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227354⟩, True.intro⟩, step227355⟩, True.intro⟩, step227356⟩, True.intro⟩, step227357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227358 : Forces 13 101 12 [1,7,0,4,0,0,10,6,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step227359 : Forces 13 101 12 [1,7,11,4,0,0,10,6,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x5c94a079a2948),(1,p 0x4c94a079a2948),(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step227360 : Forces 13 101 12 [1,7,0,4,11,0,10,6,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step388756 : Forces 13 101 14 [1,7,0,4,0,11,10,6,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step388757 : Forces 13 101 14 [1,7,13,4,0,11,10,6,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step441846 : Forces 13 101 16 [1,7,0,4,13,11,10,6,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441847 : Forces 13 101 16 [1,7,15,4,13,11,10,6,0,9,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step441848 : Forces 13 101 16 [1,7,0,4,13,11,10,6,15,9,3,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step425226 : Forces 13 101 15 [1,7,0,4,13,11,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step441846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388758 : Forces 13 101 14 [1,7,0,4,13,11,10,6,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425226
  decide +kernel

theorem step388759 : Forces 13 101 14 [1,7,0,4,0,11,10,6,13,9,3,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step320606 : Forces 13 101 13 [1,7,0,4,0,11,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step388756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388757⟩, True.intro⟩, step388758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227361 : Forces 13 101 12 [1,7,0,4,0,11,10,6,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step320606
  decide +kernel

theorem step227362 : Forces 13 101 12 [1,7,0,4,0,0,10,6,11,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step149096 : Forces 13 101 11 [1,7,0,4,0,0,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step227358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227359⟩, True.intro⟩, step227360⟩, step227361⟩, True.intro⟩, True.intro⟩, step227362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149097 : Forces 13 101 11 [1,7,0,4,0,0,0,6,10,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step87292 : Forces 13 101 10 [1,7,0,4,0,0,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step149092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149093⟩, True.intro⟩, step149094⟩, step149095⟩, step149096⟩, True.intro⟩, step149097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42202 : Forces 13 101 9 [1,7,0,4,0,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step87286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87287⟩, True.intro⟩, step87288⟩, step87289⟩, step87290⟩, True.intro⟩, step87291⟩, step87292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19107 : Forces 13 101 8 [1,7,0,4,0,0,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42202
  decide +kernel

end Pure13L101
