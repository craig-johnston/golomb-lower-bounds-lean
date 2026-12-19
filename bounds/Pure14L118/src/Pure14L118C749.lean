import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10679 : Forces 14 118 9 [1,0,4,0,0,7,0,6,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37325 : Forces 14 118 11 [1,8,4,0,0,7,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step37326 : Forces 14 118 11 [1,8,4,10,0,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(345,p 0x1b6d729282641cc3462902946),(1034,p 0x1b5d529282641cc3462902946),(345,p 0x1b5d529282239cc3462902946),(690,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step70279 : Forces 14 118 12 [1,8,4,0,10,7,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step70280 : Forces 14 118 12 [1,8,4,11,10,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step70281 : Forces 14 118 12 [1,8,4,0,10,7,11,6,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step70282 : Forces 14 118 12 [1,8,4,0,10,7,0,6,11,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step169299 : Forces 14 118 15 [1,8,4,0,10,7,0,6,0,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step169300 : Forces 14 118 15 [1,8,4,14,10,7,0,6,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step178368 : Forces 14 118 16 [1,8,4,0,10,7,14,6,0,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178369 : Forces 14 118 16 [1,8,4,15,10,7,14,6,0,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step178370 : Forces 14 118 16 [1,8,4,0,10,7,14,6,15,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step178371 : Forces 14 118 16 [1,8,4,0,10,7,14,6,0,11,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step169301 : Forces 14 118 15 [1,8,4,0,10,7,14,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step178368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178370⟩, True.intro⟩, step178371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178372 : Forces 14 118 16 [1,8,4,0,10,7,0,6,14,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178373 : Forces 14 118 16 [1,8,4,15,10,7,0,6,14,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step183701 : Forces 14 118 17 [1,8,4,0,10,7,15,6,14,11,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183702 : Forces 14 118 17 [1,8,4,16,10,7,15,6,14,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step183703 : Forces 14 118 17 [1,8,4,0,10,7,15,6,14,11,16,3,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step178374 : Forces 14 118 16 [1,8,4,0,10,7,15,6,14,11,0,3,2] [] Required := by
  refine splitGap ?_ step183701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178375 : Forces 14 118 16 [1,8,4,0,10,7,0,6,14,11,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step169302 : Forces 14 118 15 [1,8,4,0,10,7,0,6,14,11,0,3,2] [] Required := by
  refine splitGap ?_ step178372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178373⟩, True.intro⟩, True.intro⟩, step178374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169303 : Forces 14 118 15 [1,8,4,0,10,7,0,6,0,11,14,3,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step151961 : Forces 14 118 14 [1,8,4,0,10,7,0,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step169299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169300⟩, True.intro⟩, True.intro⟩, step169301⟩, True.intro⟩, step169302⟩, True.intro⟩, step169303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116717 : Forces 14 118 13 [1,8,4,0,10,7,0,6,0,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151961
  decide +kernel

theorem step70283 : Forces 14 118 12 [1,8,4,0,10,7,0,6,0,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116717
  decide +kernel

theorem step70284 : Forces 14 118 12 [1,8,4,0,10,7,0,6,0,0,11,3,2] [] Required := by
  refine priced 16 [(1,p 0xdaa525044839868a41842082102),(3,p 0x2a99294111ce6122106),(3,p 0x2a992940739c2108)] ?_
  decide +kernel

theorem step37327 : Forces 14 118 11 [1,8,4,0,10,7,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70280⟩, True.intro⟩, True.intro⟩, step70281⟩, True.intro⟩, step70282⟩, step70283⟩, step70284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37328 : Forces 14 118 11 [1,8,4,0,0,7,10,6,0,0,0,3,2] [] Required := by
  refine priced 25 [(2,p 0x6db54a4a04a4e25262268a41842082102),(1,p 0x36daa525025271e68841842082102),(1,p 0x6d55494a06922106),(1,p 0x6555494a06922106),(1,p 0x1955325281a2108)] ?_
  decide +kernel

theorem step70285 : Forces 14 118 12 [1,8,4,0,0,7,0,6,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step70286 : Forces 14 118 12 [1,8,4,11,0,7,0,6,10,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x6d5294914a4131ce61a2948),(1,p 0x5ca528294a)] ?_
  decide +kernel

theorem step169304 : Forces 14 118 15 [1,8,4,0,11,7,0,6,10,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step169305 : Forces 14 118 15 [1,8,4,14,11,7,0,6,10,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step169306 : Forces 14 118 15 [1,8,4,0,11,7,14,6,10,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x36d96a48a52068c41852082902),(3,p 0x1b294a122106)] ?_
  decide +kernel

theorem step178376 : Forces 14 118 16 [1,8,4,0,11,7,0,6,10,14,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178377 : Forces 14 118 16 [1,8,4,15,11,7,0,6,10,14,0,3,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step178378 : Forces 14 118 16 [1,8,4,0,11,7,15,6,10,14,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x356b122106),(3334,p 0x2108)] ?_
  decide +kernel

theorem step178379 : Forces 14 118 16 [1,8,4,0,11,7,0,6,10,14,15,3,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step169307 : Forces 14 118 15 [1,8,4,0,11,7,0,6,10,14,0,3,2] [] Required := by
  refine splitGap ?_ step178376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178377⟩, True.intro⟩, True.intro⟩, step178378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169308 : Forces 14 118 15 [1,8,4,0,11,7,0,6,10,0,14,3,2] [] Required := by
  refine priced 5 [(1,p 0x14a5111ce6122106),(1,p 0x52941ce7122106),(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step151962 : Forces 14 118 14 [1,8,4,0,11,7,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step169304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169305⟩, True.intro⟩, True.intro⟩, step169306⟩, True.intro⟩, True.intro⟩, step169307⟩, step169308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116718 : Forces 14 118 13 [1,8,4,0,11,7,0,6,10,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151962
  decide +kernel

theorem step70287 : Forces 14 118 12 [1,8,4,0,11,7,0,6,10,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116718
  decide +kernel

theorem step70288 : Forces 14 118 12 [1,8,4,0,0,7,11,6,10,0,0,3,2] [] Required := by
  refine priced 9997 [(333,p 0x36d9aa48d520528e29462688e41862083102),(334,p 0xdaa529229481e58841842082102),(1666,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step169309 : Forces 14 118 15 [1,8,4,0,0,7,0,6,10,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step169310 : Forces 14 118 15 [1,8,4,14,0,7,0,6,10,11,0,3,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step169311 : Forces 14 118 15 [1,8,4,0,14,7,0,6,10,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step169312 : Forces 14 118 15 [1,8,4,0,0,7,14,6,10,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step169313 : Forces 14 118 15 [1,8,4,0,0,7,0,6,10,11,14,3,2] [] Required := by
  refine priced 2 [(1,p 0x3c73986922106)] ?_
  decide +kernel

theorem step151963 : Forces 14 118 14 [1,8,4,0,0,7,0,6,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step169309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169310⟩, step169311⟩, True.intro⟩, step169312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116719 : Forces 14 118 13 [1,8,4,0,0,7,0,6,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151963
  decide +kernel

theorem step70289 : Forces 14 118 12 [1,8,4,0,0,7,0,6,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116719
  decide +kernel

theorem step70290 : Forces 14 118 12 [1,8,4,0,0,7,0,6,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step37329 : Forces 14 118 11 [1,8,4,0,0,7,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70286⟩, step70287⟩, True.intro⟩, step70288⟩, True.intro⟩, True.intro⟩, step70289⟩, step70290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70291 : Forces 14 118 12 [1,8,4,0,0,7,0,6,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step70292 : Forces 14 118 12 [1,8,4,11,0,7,0,6,0,10,0,3,2] [] Required := by
  refine priced 10001 [(476,p 0x366ad46cb4a0a9473111ca40c51862883142),(476,p 0x6cd5a8a94941320e61e3148),(477,p 0x6cc5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step169314 : Forces 14 118 15 [1,8,4,0,11,7,0,6,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step169315 : Forces 14 118 15 [1,8,4,14,11,7,0,6,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step178380 : Forces 14 118 16 [1,8,4,0,11,7,14,6,0,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178381 : Forces 14 118 16 [1,8,4,15,11,7,14,6,0,10,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step178382 : Forces 14 118 16 [1,8,4,0,11,7,14,6,15,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step178383 : Forces 14 118 16 [1,8,4,0,11,7,14,6,0,10,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step169316 : Forces 14 118 15 [1,8,4,0,11,7,14,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step178380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178382⟩, True.intro⟩, step178383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178384 : Forces 14 118 16 [1,8,4,0,11,7,0,6,14,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178385 : Forces 14 118 16 [1,8,4,15,11,7,0,6,14,10,0,3,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step183704 : Forces 14 118 17 [1,8,4,0,11,7,15,6,14,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183705 : Forces 14 118 17 [1,8,4,16,11,7,15,6,14,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step183706 : Forces 14 118 17 [1,8,4,0,11,7,15,6,14,10,16,3,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step178386 : Forces 14 118 16 [1,8,4,0,11,7,15,6,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step183704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178387 : Forces 14 118 16 [1,8,4,0,11,7,0,6,14,10,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step169317 : Forces 14 118 15 [1,8,4,0,11,7,0,6,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step178384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178385⟩, True.intro⟩, True.intro⟩, step178386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169318 : Forces 14 118 15 [1,8,4,0,11,7,0,6,0,10,14,3,2] [] Required := by
  refine priced 10001 [(1429,p 0x2a525044839858841842082102),(1428,p 0xa9294111ce6122106)] ?_
  decide +kernel

theorem step151964 : Forces 14 118 14 [1,8,4,0,11,7,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step169314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169315⟩, True.intro⟩, True.intro⟩, step169316⟩, True.intro⟩, step169317⟩, True.intro⟩, step169318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116720 : Forces 14 118 13 [1,8,4,0,11,7,0,6,0,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151964
  decide +kernel

theorem step70293 : Forces 14 118 12 [1,8,4,0,11,7,0,6,0,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116720
  decide +kernel

theorem step70294 : Forces 14 118 12 [1,8,4,0,0,7,11,6,0,10,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a525025271e68a41842082102),(834,p 0x1b356a2a525025271e58841842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step169319 : Forces 14 118 15 [1,8,4,0,0,7,0,6,11,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step169320 : Forces 14 118 15 [1,8,4,14,0,7,0,6,11,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step169321 : Forces 14 118 15 [1,8,4,0,14,7,0,6,11,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step169322 : Forces 14 118 15 [1,8,4,0,0,7,14,6,11,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step169323 : Forces 14 118 15 [1,8,4,0,0,7,0,6,11,10,14,3,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step151965 : Forces 14 118 14 [1,8,4,0,0,7,0,6,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step169319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169320⟩, step169321⟩, True.intro⟩, step169322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116721 : Forces 14 118 13 [1,8,4,0,0,7,0,6,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151965
  decide +kernel

theorem step70295 : Forces 14 118 12 [1,8,4,0,0,7,0,6,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116721
  decide +kernel

theorem step70296 : Forces 14 118 12 [1,8,4,0,0,7,0,6,0,10,11,3,2] [] Required := by
  refine priced 10001 [(1667,p 0xa9494111ce61a58841842082102),(1666,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step37330 : Forces 14 118 11 [1,8,4,0,0,7,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step70291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70292⟩, step70293⟩, True.intro⟩, step70294⟩, True.intro⟩, step70295⟩, True.intro⟩, step70296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37331 : Forces 14 118 11 [1,8,4,0,0,7,0,6,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step20133 : Forces 14 118 10 [1,8,4,0,0,7,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37326⟩, step37327⟩, True.intro⟩, step37328⟩, True.intro⟩, step37329⟩, step37330⟩, step37331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10680 : Forces 14 118 9 [1,8,4,0,0,7,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20133
  decide +kernel

theorem step10681 : Forces 14 118 9 [1,0,4,8,0,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 10004 [(323,p 0xdb6d96941524e622394818a3162882),(483,p 0xdb6a94941320e61e314818a3122082),(162,p 0x6db54a4a0990730f18a4122082),(484,p 0x6d954a4a0990730d18a4122082),(161,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step20134 : Forces 14 118 10 [1,0,4,0,8,7,0,6,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70297 : Forces 14 118 12 [1,9,4,0,8,7,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step70298 : Forces 14 118 12 [1,9,4,11,8,7,0,6,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step70299 : Forces 14 118 12 [1,9,4,0,8,7,11,6,0,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6d5292814938949868c41852082902),(1,p 0xdb6a94940949c68a41842082102),(1,p 0x1b5552528162106),(5,p 0xbaa4a52)] ?_
  decide +kernel

theorem step116722 : Forces 14 118 13 [1,9,4,0,8,7,0,6,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step116723 : Forces 14 118 13 [1,9,4,12,8,7,0,6,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step116724 : Forces 14 118 13 [1,9,4,0,8,7,12,6,11,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x6db2d4914a40a51c68c41852082902),(1304,p 0x6ca5282108),(1739,p 0x5294)] ?_
  decide +kernel

theorem step116725 : Forces 14 118 13 [1,9,4,0,8,7,0,6,11,12,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48d5a0a94730939468c41862083102),(834,p 0x39ce)] ?_
  decide +kernel

theorem step116726 : Forces 14 118 13 [1,9,4,0,8,7,0,6,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step70300 : Forces 14 118 12 [1,9,4,0,8,7,0,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step116722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116723⟩, True.intro⟩, True.intro⟩, step116724⟩, True.intro⟩, True.intro⟩, step116725⟩, step116726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116727 : Forces 14 118 13 [1,9,4,0,8,7,0,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116728 : Forces 14 118 13 [1,9,4,12,8,7,0,6,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step116729 : Forces 14 118 13 [1,9,4,0,8,7,12,6,0,11,0,3,2] [] Required := by
  refine priced 10000 [(256,p 0x1b356a366a50292714930949488e41862083102),(770,p 0x6cd5a8a94940949c68c41842082102),(2307,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step116730 : Forces 14 118 13 [1,9,4,0,8,7,0,6,12,11,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a0a94730939478c41862083102),(385,p 0xc5ac39ce),(384,p 0x39ce)] ?_
  decide +kernel

theorem step116731 : Forces 14 118 13 [1,9,4,0,8,7,0,6,0,11,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step70301 : Forces 14 118 12 [1,9,4,0,8,7,0,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step116727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116728⟩, True.intro⟩, True.intro⟩, step116729⟩, True.intro⟩, step116730⟩, True.intro⟩, step116731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70302 : Forces 14 118 12 [1,9,4,0,8,7,0,6,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37332 : Forces 14 118 11 [1,9,4,0,8,7,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70298⟩, True.intro⟩, True.intro⟩, step70299⟩, True.intro⟩, step70300⟩, step70301⟩, step70302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20135 : Forces 14 118 10 [1,9,4,0,8,7,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37332
  decide +kernel

theorem step20136 : Forces 14 118 10 [1,0,4,9,8,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20137 : Forces 14 118 10 [1,0,4,0,8,7,9,6,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step20138 : Forces 14 118 10 [1,0,4,0,8,7,0,6,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step37333 : Forces 14 118 11 [1,0,4,0,8,7,0,6,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37334 : Forces 14 118 11 [1,10,4,0,8,7,0,6,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step37335 : Forces 14 118 11 [1,0,4,10,8,7,0,6,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37336 : Forces 14 118 11 [1,0,4,0,8,7,10,6,0,9,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37337 : Forces 14 118 11 [1,0,4,0,8,7,0,6,10,9,0,3,2] [] Required := by
  refine priced 5001 [(238,p 0x366ad435691ab41528e614728f1c831a3082),(159,p 0x366ad435691ab41524e610728d1883162882),(79,p 0x356b2239cc10840e1882)] ?_
  decide +kernel

theorem step37338 : Forces 14 118 11 [1,0,4,0,8,7,0,6,0,9,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step20139 : Forces 14 118 10 [1,0,4,0,8,7,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step37333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37334⟩, True.intro⟩, step37335⟩, True.intro⟩, True.intro⟩, step37336⟩, True.intro⟩, step37337⟩, True.intro⟩, step37338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20140 : Forces 14 118 10 [1,0,4,0,8,7,0,6,0,0,9,3,2] [] Required := by
  refine priced 9999 [(91,p 0x36d9a941524e612728f1c831a3082),(636,p 0x36d96941324e610728d1883162882),(91,p 0x36a92941120e610728d14830e1882),(182,p 0x36a92941120e60e728d14830e1882),(91,p 0x36a92941120e60e728b14830e1882),(636,p 0x55325282239cc10840e1882)] ?_
  decide +kernel

theorem step10682 : Forces 14 118 9 [1,0,4,0,8,7,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20135⟩, True.intro⟩, step20136⟩, True.intro⟩, True.intro⟩, step20137⟩, True.intro⟩, step20138⟩, step20139⟩, step20140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10683 : Forces 14 118 9 [1,0,4,0,0,7,8,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1071,p 0xdb6a94940a49c4a4c44d1483122082),(358,p 0x6db54a4a04a4e3cd1083122082),(357,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step10684 : Forces 14 118 9 [1,0,4,0,0,7,0,6,8,0,0,3,2] [] Required := by
  refine priced 10003 [(360,p 0xdb66a9235482a51cc4cf1c831a3082),(36,p 0xdb66a9235482a51cc44f18831a3082),(72,p 0xdb66a9235482a51cc44d18831a3082),(36,p 0xdb66a9235482a49cc44d18831a3082),(72,p 0xdb65a9229482649cc34d1483122082),(107,p 0xdb2529229482641cc34d1483122082),(972,p 0x6d529492239cc34910830e1882)] ?_
  decide +kernel

theorem step20141 : Forces 14 118 10 [1,0,4,0,0,7,0,6,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70303 : Forces 14 118 12 [1,9,4,0,0,7,0,6,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step70304 : Forces 14 118 12 [1,9,4,11,0,7,0,6,0,8,0,3,2] [] Required := by
  refine priced 10002 [(238,p 0x366ad46cd4a0a9273111ca40c51862883142),(952,p 0xd9ab51529282a41cc3c62902946),(239,p 0xd9ab51529282241cc3462902946)] ?_
  decide +kernel

theorem step116732 : Forces 14 118 13 [1,9,4,0,11,7,0,6,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116733 : Forces 14 118 13 [1,9,4,12,11,7,0,6,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step116734 : Forces 14 118 13 [1,9,4,0,11,7,12,6,0,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step116735 : Forces 14 118 13 [1,9,4,0,11,7,0,6,12,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step116736 : Forces 14 118 13 [1,9,4,0,11,7,0,6,0,8,12,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x2e525044839858a41842082102),(1428,p 0x264a504473982108)] ?_
  decide +kernel

theorem step70305 : Forces 14 118 12 [1,9,4,0,11,7,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step116732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116733⟩, True.intro⟩, True.intro⟩, step116734⟩, True.intro⟩, step116735⟩, True.intro⟩, step116736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70306 : Forces 14 118 12 [1,9,4,0,0,7,11,6,0,8,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad454a4a0524e25262268a41842082102),(666,p 0x1b356a2a525025272258a41842082102),(667,p 0x6ad65494a06922106)] ?_
  decide +kernel

theorem step70307 : Forces 14 118 12 [1,9,4,0,0,7,0,6,11,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b41528e62268c41852082902)] ?_
  decide +kernel

theorem step70308 : Forces 14 118 12 [1,9,4,0,0,7,0,6,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37339 : Forces 14 118 11 [1,9,4,0,0,7,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step70303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70304⟩, step70305⟩, True.intro⟩, step70306⟩, True.intro⟩, step70307⟩, True.intro⟩, step70308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20142 : Forces 14 118 10 [1,9,4,0,0,7,0,6,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37339
  decide +kernel

theorem step20143 : Forces 14 118 10 [1,0,4,9,0,7,0,6,0,8,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0x6cd5a8d96941528e62241481ca31a3082),(334,p 0x6cd5a8d96941524e622394818a3162882),(133,p 0x6cd5a8b94941320e61e314814a3122082),(600,p 0x366ad454a4a0990730f18a4122082),(133,p 0x366ad454a4a0890730d18a4122082),(400,p 0x25290a1082)] ?_
  decide +kernel

theorem step37340 : Forces 14 118 11 [1,0,4,0,9,7,0,6,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step116737 : Forces 14 118 13 [1,10,4,0,9,7,0,6,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116738 : Forces 14 118 13 [1,10,4,12,9,7,0,6,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step151966 : Forces 14 118 14 [1,10,4,0,9,7,12,6,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151967 : Forces 14 118 14 [1,10,4,13,9,7,12,6,0,8,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step151968 : Forces 14 118 14 [1,10,4,0,9,7,12,6,13,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step151969 : Forces 14 118 14 [1,10,4,0,9,7,12,6,0,8,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step116739 : Forces 14 118 13 [1,10,4,0,9,7,12,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step151966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151968⟩, True.intro⟩, step151969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116740 : Forces 14 118 13 [1,10,4,0,9,7,0,6,12,8,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48d5a0a94730939468c41862083102),(834,p 0x39ce)] ?_
  decide +kernel

theorem step116741 : Forces 14 118 13 [1,10,4,0,9,7,0,6,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step70309 : Forces 14 118 12 [1,10,4,0,9,7,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step116737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116738⟩, True.intro⟩, True.intro⟩, step116739⟩, True.intro⟩, step116740⟩, True.intro⟩, step116741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37341 : Forces 14 118 11 [1,10,4,0,9,7,0,6,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step70309
  decide +kernel

theorem step37342 : Forces 14 118 11 [1,0,4,10,9,7,0,6,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37343 : Forces 14 118 11 [1,0,4,0,9,7,10,6,0,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step37344 : Forces 14 118 11 [1,0,4,0,9,7,0,6,10,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step37345 : Forces 14 118 11 [1,0,4,0,9,7,0,6,0,8,10,3,2] [] Required := by
  refine priced 10002 [(30,p 0xd9a941528e612728f1c831a3082),(31,p 0xd96941528e612728f1c831a3082),(427,p 0xd94941524e610728d1883162882),(183,p 0xc94941324e610728d1883162882),(183,p 0xa94941320e610728b1483122082),(122,p 0xa94941320e60e728b1483122082),(609,p 0x5494a088e730910830e1882),(61,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step20144 : Forces 14 118 10 [1,0,4,0,9,7,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step37340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37341⟩, True.intro⟩, step37342⟩, True.intro⟩, True.intro⟩, step37343⟩, True.intro⟩, step37344⟩, True.intro⟩, step37345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20145 : Forces 14 118 10 [1,0,4,0,0,7,9,6,0,8,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20146 : Forces 14 118 10 [1,0,4,0,0,7,0,6,9,8,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step20147 : Forces 14 118 10 [1,0,4,0,0,7,0,6,0,8,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282a51cc4cf1c831a3082),(31,p 0x1b2d282a51cc4cf1c831a3082),(427,p 0x1b29282a49cc44d1883162882),(183,p 0x1929282649cc44d1883162882),(183,p 0x1529282641cc44b1483122082),(122,p 0x1529282641cc3cb1483122082),(609,p 0x1525282239cc34910830e1882),(61,p 0x94a439ce14a50e1882)] ?_
  decide +kernel

theorem step10685 : Forces 14 118 9 [1,0,4,0,0,7,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step20141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20142⟩, True.intro⟩, step20143⟩, step20144⟩, True.intro⟩, step20145⟩, True.intro⟩, step20146⟩, True.intro⟩, step20147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10686 : Forces 14 118 9 [1,0,4,0,0,7,0,6,0,0,8,3,2] [] Required := by
  refine priced 10003 [(267,p 0x6db35282a49cc44f1883162882),(333,p 0x6db2d282649cc44d1883162882),(67,p 0x6d729282641cc44d1883122082),(133,p 0x6d525282641cc3cd1483122082),(133,p 0x6d525282241cc3cb10830e1882),(134,p 0x6d525282241cc34b10830e1882),(733,p 0x55325282239cc34910830e1882)] ?_
  decide +kernel

theorem step4576 : Forces 14 118 8 [1,0,4,0,0,7,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10680⟩, True.intro⟩, step10681⟩, step10682⟩, True.intro⟩, step10683⟩, True.intro⟩, step10684⟩, step10685⟩, step10686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4577 : Forces 14 118 8 [1,0,4,0,0,0,7,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(102,p 0x1b6db31281493934cf1883162882),(102,p 0x1b6d7292814939344d1483162882),(204,p 0x1b6d7292814939344b1483122082),(816,p 0x1b6d5292812939144b1483122082),(103,p 0x1b6d529281293913cb1483122082),(408,p 0x1b555252812938f34b10830e1882)] ?_
  decide +kernel

theorem step10687 : Forces 14 118 9 [1,0,4,0,0,0,0,6,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f1883162882),(2,p 0x1b6ca52452904d13cd1083122082),(2,p 0xd94a5113cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10688 : Forces 14 118 9 [1,8,4,0,0,0,0,6,7,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step10689 : Forces 14 118 9 [1,0,4,8,0,0,0,6,7,0,0,3,2] [] Required := by
  refine priced 10003 [(560,p 0xdb66a922d482a9a2394818a3162882),(130,p 0xdb66a922d482a99e314818a3162882),(517,p 0xdae529229482689a294814a3122082),(259,p 0x36529444f18a50e1882),(86,p 0xd94a50d14a50e1882)] ?_
  decide +kernel

theorem step10690 : Forces 14 118 9 [1,0,4,0,8,0,0,6,7,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d482a992628d1883162882),(1,p 0x6d529492278c628b10830e1882)] ?_
  decide +kernel

theorem step10691 : Forces 14 118 9 [1,0,4,0,0,8,0,6,7,0,0,3,2] [] Required := by
  refine priced 10003 [(360,p 0xdb66a9235482a51cc4cf1c831a3082),(36,p 0xdb66a9235482a51cc44f18831a3082),(72,p 0xdb66a9235482a51cc44d18831a3082),(36,p 0xdb66a9235482a49cc44d18831a3082),(72,p 0xdb65a9229482649cc34d1483122082),(107,p 0xdb2529229482641cc34d1483122082),(972,p 0x6d529492239cc34910830e1882)] ?_
  decide +kernel

theorem step10692 : Forces 14 118 9 [1,0,4,0,0,0,8,6,7,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0xdb66a922d4814a3954cf1883162882),(227,p 0xdb66a92294814a39344d1483162882),(454,p 0x36a94a4912cb10830e1882),(228,p 0x36a94a48f2cb10830e1882),(454,p 0x36a94a48f2c910830e1882)] ?_
  decide +kernel

theorem step10693 : Forces 14 118 9 [1,0,4,0,0,0,0,6,7,8,0,3,2] [] Required := by
  refine priced 10002 [(230,p 0xd9ab50d5a46ad05554cf1c831a3082),(345,p 0x6cd5a86ad255344d1883162882),(14,p 0x366ad455144b1483162882),(331,p 0x366ad44d13cb1483122082),(100,p 0x3662d44d134b1483122082),(259,p 0x365ad444f34910830e1882),(115,p 0x1ab5913cd10840e1882),(186,p 0x5ad63cd14a50e1882)] ?_
  decide +kernel

theorem step10694 : Forces 14 118 9 [1,0,4,0,0,0,0,6,7,0,8,3,2] [] Required := by
  refine collision 7 9 10 13 13 ?_
  decide +kernel

theorem step4578 : Forces 14 118 8 [1,0,4,0,0,0,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step10687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10688⟩, True.intro⟩, step10689⟩, step10690⟩, step10691⟩, step10692⟩, True.intro⟩, True.intro⟩, step10693⟩, step10694⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
