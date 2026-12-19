import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33226 : Forces 14 118 11 [1,3,0,0,9,0,0,8,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step63600 : Forces 14 118 12 [1,3,10,0,9,0,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step63601 : Forces 14 118 12 [1,3,10,11,9,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step110548 : Forces 14 118 13 [1,3,10,0,9,11,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step110549 : Forces 14 118 13 [1,3,10,12,9,11,0,8,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step110550 : Forces 14 118 13 [1,3,10,0,9,11,12,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step110551 : Forces 14 118 13 [1,3,10,0,9,11,0,8,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step110552 : Forces 14 118 13 [1,3,10,0,9,11,0,8,0,6,12,5,2] [] Required := by
  refine priced 20 [(3,p 0x5ca4a0890730739468841842082102),(1,p 0x2a4a504473982108),(1,p 0x264a503c73982108)] ?_
  decide +kernel

theorem step63602 : Forces 14 118 12 [1,3,10,0,9,11,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110549⟩, True.intro⟩, True.intro⟩, step110550⟩, True.intro⟩, step110551⟩, True.intro⟩, step110552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110553 : Forces 14 118 13 [1,3,10,0,9,0,11,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step110554 : Forces 14 118 13 [1,3,10,12,9,0,11,8,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step177355 : Forces 14 118 16 [1,3,10,0,9,12,11,8,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177356 : Forces 14 118 16 [1,3,10,15,9,12,11,8,0,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e)] ?_
  decide +kernel

theorem step177357 : Forces 14 118 16 [1,3,10,0,9,12,11,8,15,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177358 : Forces 14 118 16 [1,3,10,0,9,12,11,8,0,6,15,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step167576 : Forces 14 118 15 [1,3,10,0,9,12,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177357⟩, True.intro⟩, step177358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149292 : Forces 14 118 14 [1,3,10,0,9,12,11,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167576
  decide +kernel

theorem step110555 : Forces 14 118 13 [1,3,10,0,9,12,11,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149292
  decide +kernel

theorem step177359 : Forces 14 118 16 [1,3,10,0,9,0,11,8,12,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177360 : Forces 14 118 16 [1,3,10,15,9,0,11,8,12,6,0,5,2] [] Required := by
  refine collision 1 5 6 10 37 ?_
  decide +kernel

theorem step177361 : Forces 14 118 16 [1,3,10,0,9,15,11,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 10 26 ?_
  decide +kernel

theorem step177362 : Forces 14 118 16 [1,3,10,0,9,0,11,8,12,6,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step167577 : Forces 14 118 15 [1,3,10,0,9,0,11,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step177359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177360⟩, True.intro⟩, step177361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149293 : Forces 14 118 14 [1,3,10,0,9,0,11,8,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167577
  decide +kernel

theorem step110556 : Forces 14 118 13 [1,3,10,0,9,0,11,8,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149293
  decide +kernel

theorem step110557 : Forces 14 118 13 [1,3,10,0,9,0,11,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63603 : Forces 14 118 12 [1,3,10,0,9,0,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110554⟩, True.intro⟩, step110555⟩, True.intro⟩, True.intro⟩, step110556⟩, True.intro⟩, step110557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110558 : Forces 14 118 13 [1,3,10,0,9,0,0,8,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step110559 : Forces 14 118 13 [1,3,10,12,9,0,0,8,11,6,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step177363 : Forces 14 118 16 [1,3,10,0,9,12,0,8,11,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step177364 : Forces 14 118 16 [1,3,10,15,9,12,0,8,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step183081 : Forces 14 118 17 [1,3,10,0,9,12,15,8,11,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183082 : Forces 14 118 17 [1,3,10,16,9,12,15,8,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step183083 : Forces 14 118 17 [1,3,10,0,9,12,15,8,11,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177365 : Forces 14 118 16 [1,3,10,0,9,12,15,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step183081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177366 : Forces 14 118 16 [1,3,10,0,9,12,0,8,11,6,15,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step167578 : Forces 14 118 15 [1,3,10,0,9,12,0,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step177363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177364⟩, True.intro⟩, True.intro⟩, step177365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149294 : Forces 14 118 14 [1,3,10,0,9,12,0,8,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167578
  decide +kernel

theorem step110560 : Forces 14 118 13 [1,3,10,0,9,12,0,8,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149294
  decide +kernel

theorem step110561 : Forces 14 118 13 [1,3,10,0,9,0,12,8,11,6,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831468a41852082902),(370,p 0x6cd5a85ad244731468a41852082902),(1852,p 0x318c)] ?_
  decide +kernel

theorem step110562 : Forces 14 118 13 [1,3,10,0,9,0,0,8,11,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63604 : Forces 14 118 12 [1,3,10,0,9,0,0,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110559⟩, True.intro⟩, step110560⟩, step110561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63605 : Forces 14 118 12 [1,3,10,0,9,0,0,8,0,6,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step33227 : Forces 14 118 11 [1,3,10,0,9,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63601⟩, True.intro⟩, step63602⟩, step63603⟩, True.intro⟩, step63604⟩, True.intro⟩, step63605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63606 : Forces 14 118 12 [1,3,0,10,9,0,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step63607 : Forces 14 118 12 [1,3,11,10,9,0,0,8,0,6,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step110563 : Forces 14 118 13 [1,3,0,10,9,11,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step110564 : Forces 14 118 13 [1,3,12,10,9,11,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step110565 : Forces 14 118 13 [1,3,0,10,9,11,12,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step110566 : Forces 14 118 13 [1,3,0,10,9,11,0,8,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step110567 : Forces 14 118 13 [1,3,0,10,9,11,0,8,0,6,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step63608 : Forces 14 118 12 [1,3,0,10,9,11,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110565⟩, True.intro⟩, step110566⟩, True.intro⟩, step110567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63609 : Forces 14 118 12 [1,3,0,10,9,0,11,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step63610 : Forces 14 118 12 [1,3,0,10,9,0,0,8,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step63611 : Forces 14 118 12 [1,3,0,10,9,0,0,8,0,6,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0xd96941544831439882c518828c2),(666,p 0xb949411447314318824418820c2),(667,p 0x1e318c)] ?_
  decide +kernel

theorem step33228 : Forces 14 118 11 [1,3,0,10,9,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63607⟩, True.intro⟩, True.intro⟩, step63608⟩, step63609⟩, True.intro⟩, step63610⟩, True.intro⟩, step63611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63612 : Forces 14 118 12 [1,3,0,0,9,10,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step110568 : Forces 14 118 13 [1,3,11,0,9,10,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step110569 : Forces 14 118 13 [1,3,11,12,9,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step149295 : Forces 14 118 14 [1,3,11,0,9,10,12,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149296 : Forces 14 118 14 [1,3,11,13,9,10,12,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step149297 : Forces 14 118 14 [1,3,11,0,9,10,12,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step149298 : Forces 14 118 14 [1,3,11,0,9,10,12,8,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110570 : Forces 14 118 13 [1,3,11,0,9,10,12,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149297⟩, True.intro⟩, step149298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149299 : Forces 14 118 14 [1,3,11,0,9,10,0,8,12,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step149300 : Forces 14 118 14 [1,3,11,13,9,10,0,8,12,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c8)] ?_
  decide +kernel

theorem step183084 : Forces 14 118 17 [1,3,11,0,9,10,13,8,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183085 : Forces 14 118 17 [1,3,11,16,9,10,13,8,12,6,0,5,2] [] Required := by
  refine collision 1 5 6 10 39 ?_
  decide +kernel

theorem step183086 : Forces 14 118 17 [1,3,11,0,9,10,13,8,12,6,16,5,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step177367 : Forces 14 118 16 [1,3,11,0,9,10,13,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step183084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167579 : Forces 14 118 15 [1,3,11,0,9,10,13,8,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step177367
  decide +kernel

theorem step149301 : Forces 14 118 14 [1,3,11,0,9,10,13,8,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step167579
  decide +kernel

theorem step149302 : Forces 14 118 14 [1,3,11,0,9,10,0,8,12,6,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step110571 : Forces 14 118 13 [1,3,11,0,9,10,0,8,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step149299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149300⟩, True.intro⟩, True.intro⟩, step149301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110572 : Forces 14 118 13 [1,3,11,0,9,10,0,8,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63613 : Forces 14 118 12 [1,3,11,0,9,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110569⟩, True.intro⟩, True.intro⟩, step110570⟩, True.intro⟩, step110571⟩, True.intro⟩, step110572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110573 : Forces 14 118 13 [1,3,0,11,9,10,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step110574 : Forces 14 118 13 [1,3,12,11,9,10,0,8,0,6,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step110575 : Forces 14 118 13 [1,3,0,11,9,10,12,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step110576 : Forces 14 118 13 [1,3,0,11,9,10,0,8,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step110577 : Forces 14 118 13 [1,3,0,11,9,10,0,8,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63614 : Forces 14 118 12 [1,3,0,11,9,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110575⟩, True.intro⟩, step110576⟩, True.intro⟩, step110577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63615 : Forces 14 118 12 [1,3,0,0,9,10,11,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step63616 : Forces 14 118 12 [1,3,0,0,9,10,0,8,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step63617 : Forces 14 118 12 [1,3,0,0,9,10,0,8,0,6,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step33229 : Forces 14 118 11 [1,3,0,0,9,10,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63613⟩, step63614⟩, True.intro⟩, True.intro⟩, step63615⟩, True.intro⟩, step63616⟩, True.intro⟩, step63617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63618 : Forces 14 118 12 [1,3,0,0,9,0,10,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step110578 : Forces 14 118 13 [1,3,11,0,9,0,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step110579 : Forces 14 118 13 [1,3,11,12,9,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step149303 : Forces 14 118 14 [1,3,11,0,9,12,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149304 : Forces 14 118 14 [1,3,11,13,9,12,10,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step149305 : Forces 14 118 14 [1,3,11,0,9,12,10,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step149306 : Forces 14 118 14 [1,3,11,0,9,12,10,8,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step110580 : Forces 14 118 13 [1,3,11,0,9,12,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149305⟩, True.intro⟩, step149306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110581 : Forces 14 118 13 [1,3,11,0,9,0,10,8,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110582 : Forces 14 118 13 [1,3,11,0,9,0,10,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step63619 : Forces 14 118 12 [1,3,11,0,9,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110579⟩, True.intro⟩, step110580⟩, True.intro⟩, True.intro⟩, step110581⟩, True.intro⟩, step110582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110583 : Forces 14 118 13 [1,3,0,11,9,0,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step110584 : Forces 14 118 13 [1,3,12,11,9,0,10,8,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step149307 : Forces 14 118 14 [1,3,0,11,9,12,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149308 : Forces 14 118 14 [1,3,13,11,9,12,10,8,0,6,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x6cd5a8d96940a49c524c),(909,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step149309 : Forces 14 118 14 [1,3,0,11,9,12,10,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step149310 : Forces 14 118 14 [1,3,0,11,9,12,10,8,0,6,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step110585 : Forces 14 118 13 [1,3,0,11,9,12,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149309⟩, True.intro⟩, step149310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110586 : Forces 14 118 13 [1,3,0,11,9,0,10,8,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110587 : Forces 14 118 13 [1,3,0,11,9,0,10,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step63620 : Forces 14 118 12 [1,3,0,11,9,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110584⟩, True.intro⟩, True.intro⟩, step110585⟩, True.intro⟩, True.intro⟩, step110586⟩, True.intro⟩, step110587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110588 : Forces 14 118 13 [1,3,0,0,9,11,10,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step149311 : Forces 14 118 14 [1,3,12,0,9,11,10,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149312 : Forces 14 118 14 [1,3,12,13,9,11,10,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step149313 : Forces 14 118 14 [1,3,12,0,9,11,10,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step149314 : Forces 14 118 14 [1,3,12,0,9,11,10,8,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110589 : Forces 14 118 13 [1,3,12,0,9,11,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149313⟩, True.intro⟩, step149314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110590 : Forces 14 118 13 [1,3,0,12,9,11,10,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step110591 : Forces 14 118 13 [1,3,0,0,9,11,10,8,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110592 : Forces 14 118 13 [1,3,0,0,9,11,10,8,0,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step63621 : Forces 14 118 12 [1,3,0,0,9,11,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110589⟩, step110590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110591⟩, True.intro⟩, step110592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110593 : Forces 14 118 13 [1,3,0,0,9,0,10,8,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step149315 : Forces 14 118 14 [1,3,12,0,9,0,10,8,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149316 : Forces 14 118 14 [1,3,12,13,9,0,10,8,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step167580 : Forces 14 118 15 [1,3,12,0,9,13,10,8,11,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167581 : Forces 14 118 15 [1,3,12,14,9,13,10,8,11,6,0,5,2] [] Required := by
  refine collision 2 5 6 10 35 ?_
  decide +kernel

theorem step167582 : Forces 14 118 15 [1,3,12,0,9,13,10,8,11,6,14,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step149317 : Forces 14 118 14 [1,3,12,0,9,13,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step167580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149318 : Forces 14 118 14 [1,3,12,0,9,0,10,8,11,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step110594 : Forces 14 118 13 [1,3,12,0,9,0,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step149315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149316⟩, True.intro⟩, step149317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149319 : Forces 14 118 14 [1,3,0,12,9,0,10,8,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step149320 : Forces 14 118 14 [1,3,13,12,9,0,10,8,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step149321 : Forces 14 118 14 [1,3,0,12,9,13,10,8,11,6,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step149322 : Forces 14 118 14 [1,3,0,12,9,0,10,8,11,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step110595 : Forces 14 118 13 [1,3,0,12,9,0,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step149319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149320⟩, True.intro⟩, True.intro⟩, step149321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149323 : Forces 14 118 14 [1,3,0,0,9,12,10,8,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step149324 : Forces 14 118 14 [1,3,13,0,9,12,10,8,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step149325 : Forces 14 118 14 [1,3,0,13,9,12,10,8,11,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step149326 : Forces 14 118 14 [1,3,0,0,9,12,10,8,11,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step110596 : Forces 14 118 13 [1,3,0,0,9,12,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step149323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149324⟩, step149325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110597 : Forces 14 118 13 [1,3,0,0,9,0,10,8,11,6,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step63622 : Forces 14 118 12 [1,3,0,0,9,0,10,8,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110594⟩, step110595⟩, True.intro⟩, step110596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63623 : Forces 14 118 12 [1,3,0,0,9,0,10,8,0,6,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step33230 : Forces 14 118 11 [1,3,0,0,9,0,10,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63619⟩, step63620⟩, True.intro⟩, step63621⟩, True.intro⟩, True.intro⟩, step63622⟩, True.intro⟩, step63623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63624 : Forces 14 118 12 [1,3,0,0,9,0,0,8,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step110598 : Forces 14 118 13 [1,3,11,0,9,0,0,8,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step110599 : Forces 14 118 13 [1,3,11,12,9,0,0,8,10,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1b356a16b4954473143188)] ?_
  decide +kernel

theorem step149327 : Forces 14 118 14 [1,3,11,0,9,12,0,8,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step149328 : Forces 14 118 14 [1,3,11,13,9,12,0,8,10,6,0,5,2] [] Required := by
  refine collision 2 4 7 10 24 ?_
  decide +kernel

theorem step149329 : Forces 14 118 14 [1,3,11,0,9,12,13,8,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step149330 : Forces 14 118 14 [1,3,11,0,9,12,0,8,10,6,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step110600 : Forces 14 118 13 [1,3,11,0,9,12,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149328⟩, True.intro⟩, True.intro⟩, step149329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110601 : Forces 14 118 13 [1,3,11,0,9,0,12,8,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c831468a41852082902),(1,p 0x63182108)] ?_
  decide +kernel

theorem step110602 : Forces 14 118 13 [1,3,11,0,9,0,0,8,10,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step63625 : Forces 14 118 12 [1,3,11,0,9,0,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110599⟩, True.intro⟩, step110600⟩, step110601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63626 : Forces 14 118 12 [1,3,0,11,9,0,0,8,10,6,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab415549314418834618830c2),(445,p 0x366ad4356916b4154c831431882c518828c2),(111,p 0x1b356a16b4954c731431882c518828c2),(111,p 0x1b356a16b49544731431882c518828c2)] ?_
  decide +kernel

theorem step110603 : Forces 14 118 13 [1,3,0,0,9,11,0,8,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step110604 : Forces 14 118 13 [1,3,12,0,9,11,0,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110605 : Forces 14 118 13 [1,3,0,12,9,11,0,8,10,6,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step110606 : Forces 14 118 13 [1,3,0,0,9,11,12,8,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step110607 : Forces 14 118 13 [1,3,0,0,9,11,0,8,10,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step63627 : Forces 14 118 12 [1,3,0,0,9,11,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110604⟩, step110605⟩, True.intro⟩, True.intro⟩, step110606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110608 : Forces 14 118 13 [1,3,0,0,9,0,11,8,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step110609 : Forces 14 118 13 [1,3,12,0,9,0,11,8,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110610 : Forces 14 118 13 [1,3,0,12,9,0,11,8,10,6,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0xd9ab50d5a46ad0549314418834618830c2),(454,p 0xd9ab50d5a45ad04c831439882c518828c2),(455,p 0x6cd5a862d24c831431882c518828c2)] ?_
  decide +kernel

theorem step149331 : Forces 14 118 14 [1,3,0,0,9,12,11,8,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step149332 : Forces 14 118 14 [1,3,13,0,9,12,11,8,10,6,0,5,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step149333 : Forces 14 118 14 [1,3,0,13,9,12,11,8,10,6,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step149334 : Forces 14 118 14 [1,3,0,0,9,12,11,8,10,6,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step110611 : Forces 14 118 13 [1,3,0,0,9,12,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149332⟩, step149333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110612 : Forces 14 118 13 [1,3,0,0,9,0,11,8,10,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63628 : Forces 14 118 12 [1,3,0,0,9,0,11,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110609⟩, step110610⟩, True.intro⟩, step110611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63629 : Forces 14 118 12 [1,3,0,0,9,0,0,8,10,6,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step33231 : Forces 14 118 11 [1,3,0,0,9,0,0,8,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63625⟩, step63626⟩, True.intro⟩, step63627⟩, step63628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33232 : Forces 14 118 11 [1,3,0,0,9,0,0,8,0,6,10,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1b2d2826890628f2c518828c2),(1333,p 0x1525282278c628b1c318818c2),(667,p 0x3c63182108)] ?_
  decide +kernel

theorem step17627 : Forces 14 118 10 [1,3,0,0,9,0,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33227⟩, step33228⟩, True.intro⟩, step33229⟩, step33230⟩, True.intro⟩, step33231⟩, True.intro⟩, step33232⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
