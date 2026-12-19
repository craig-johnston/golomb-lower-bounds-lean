import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10671 : Forces 14 118 9 [1,0,4,0,7,0,0,6,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37304 : Forces 14 118 11 [1,8,4,0,7,0,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step37305 : Forces 14 118 11 [1,8,4,10,7,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step70242 : Forces 14 118 12 [1,8,4,0,7,10,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step70243 : Forces 14 118 12 [1,8,4,11,7,10,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step70244 : Forces 14 118 12 [1,8,4,0,7,10,11,6,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step70245 : Forces 14 118 12 [1,8,4,0,7,10,0,6,11,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step169284 : Forces 14 118 15 [1,8,4,0,7,10,0,6,0,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step169285 : Forces 14 118 15 [1,8,4,14,7,10,0,6,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step178344 : Forces 14 118 16 [1,8,4,0,7,10,14,6,0,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178345 : Forces 14 118 16 [1,8,4,15,7,10,14,6,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step183691 : Forces 14 118 17 [1,8,4,0,7,10,14,6,15,11,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183692 : Forces 14 118 17 [1,8,4,16,7,10,14,6,15,11,0,3,2] [] Required := by
  refine collision 0 6 6 10 46 ?_
  decide +kernel

theorem step183693 : Forces 14 118 17 [1,8,4,0,7,10,14,6,15,11,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178346 : Forces 14 118 16 [1,8,4,0,7,10,14,6,15,11,0,3,2] [] Required := by
  refine splitGap ?_ step183691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178347 : Forces 14 118 16 [1,8,4,0,7,10,14,6,0,11,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step169286 : Forces 14 118 15 [1,8,4,0,7,10,14,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step178344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178346⟩, True.intro⟩, step178347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178348 : Forces 14 118 16 [1,8,4,0,7,10,0,6,14,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178349 : Forces 14 118 16 [1,8,4,15,7,10,0,6,14,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step178350 : Forces 14 118 16 [1,8,4,0,7,10,15,6,14,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step178351 : Forces 14 118 16 [1,8,4,0,7,10,0,6,14,11,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step169287 : Forces 14 118 15 [1,8,4,0,7,10,0,6,14,11,0,3,2] [] Required := by
  refine splitGap ?_ step178348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178349⟩, True.intro⟩, True.intro⟩, step178350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169288 : Forces 14 118 15 [1,8,4,0,7,10,0,6,0,11,14,3,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step151954 : Forces 14 118 14 [1,8,4,0,7,10,0,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step169284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169285⟩, True.intro⟩, True.intro⟩, step169286⟩, True.intro⟩, step169287⟩, True.intro⟩, step169288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116689 : Forces 14 118 13 [1,8,4,0,7,10,0,6,0,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151954
  decide +kernel

theorem step70246 : Forces 14 118 12 [1,8,4,0,7,10,0,6,0,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116689
  decide +kernel

theorem step70247 : Forces 14 118 12 [1,8,4,0,7,10,0,6,0,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step37306 : Forces 14 118 11 [1,8,4,0,7,10,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70243⟩, True.intro⟩, True.intro⟩, step70244⟩, True.intro⟩, step70245⟩, step70246⟩, step70247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70248 : Forces 14 118 12 [1,8,4,0,7,0,10,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step70249 : Forces 14 118 12 [1,8,4,11,7,0,10,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step70250 : Forces 14 118 12 [1,8,4,0,7,11,10,6,0,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6d5292814938949868c41852082902),(1,p 0xdb6a94940949c68a41842082102),(1,p 0x1b5552528162106),(5,p 0xbaa4a52)] ?_
  decide +kernel

theorem step70251 : Forces 14 118 12 [1,8,4,0,7,0,10,6,11,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step70252 : Forces 14 118 12 [1,8,4,0,7,0,10,6,0,11,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step70253 : Forces 14 118 12 [1,8,4,0,7,0,10,6,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step37307 : Forces 14 118 11 [1,8,4,0,7,0,10,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70249⟩, True.intro⟩, step70250⟩, True.intro⟩, True.intro⟩, step70251⟩, step70252⟩, step70253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70254 : Forces 14 118 12 [1,8,4,0,7,0,0,6,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step70255 : Forces 14 118 12 [1,8,4,11,7,0,0,6,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step169289 : Forces 14 118 15 [1,8,4,0,7,11,0,6,10,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step169290 : Forces 14 118 15 [1,8,4,14,7,11,0,6,10,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step169291 : Forces 14 118 15 [1,8,4,0,7,11,14,6,10,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x36d96a48a52068c41852082902),(3,p 0x1b294a122106)] ?_
  decide +kernel

theorem step178352 : Forces 14 118 16 [1,8,4,0,7,11,0,6,10,14,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178353 : Forces 14 118 16 [1,8,4,15,7,11,0,6,10,14,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step185822 : Forces 14 118 18 [1,8,4,0,7,11,15,6,10,14,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185823 : Forces 14 118 18 [1,8,4,17,7,11,15,6,10,14,0,3,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step185824 : Forces 14 118 18 [1,8,4,0,7,11,15,6,10,14,17,3,2] [] Required := by
  refine collision 6 9 9 11 31 ?_
  decide +kernel

theorem step183694 : Forces 14 118 17 [1,8,4,0,7,11,15,6,10,14,0,3,2] [] Required := by
  refine splitGap ?_ step185822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178354 : Forces 14 118 16 [1,8,4,0,7,11,15,6,10,14,0,3,2] [] Required := by
  refine advance 7 9 ?_ step183694
  decide +kernel

theorem step178355 : Forces 14 118 16 [1,8,4,0,7,11,0,6,10,14,15,3,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step169292 : Forces 14 118 15 [1,8,4,0,7,11,0,6,10,14,0,3,2] [] Required := by
  refine splitGap ?_ step178352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178353⟩, True.intro⟩, True.intro⟩, step178354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169293 : Forces 14 118 15 [1,8,4,0,7,11,0,6,10,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step151955 : Forces 14 118 14 [1,8,4,0,7,11,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step169289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169290⟩, True.intro⟩, True.intro⟩, step169291⟩, True.intro⟩, True.intro⟩, step169292⟩, step169293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116690 : Forces 14 118 13 [1,8,4,0,7,11,0,6,10,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151955
  decide +kernel

theorem step70256 : Forces 14 118 12 [1,8,4,0,7,11,0,6,10,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116690
  decide +kernel

theorem step70257 : Forces 14 118 12 [1,8,4,0,7,0,11,6,10,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step70258 : Forces 14 118 12 [1,8,4,0,7,0,0,6,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468c41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step70259 : Forces 14 118 12 [1,8,4,0,7,0,0,6,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step37308 : Forces 14 118 11 [1,8,4,0,7,0,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70255⟩, True.intro⟩, step70256⟩, step70257⟩, True.intro⟩, True.intro⟩, step70258⟩, step70259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70260 : Forces 14 118 12 [1,8,4,0,7,0,0,6,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step70261 : Forces 14 118 12 [1,8,4,11,7,0,0,6,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step169294 : Forces 14 118 15 [1,8,4,0,7,11,0,6,0,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step169295 : Forces 14 118 15 [1,8,4,14,7,11,0,6,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step178356 : Forces 14 118 16 [1,8,4,0,7,11,14,6,0,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step178357 : Forces 14 118 16 [1,8,4,15,7,11,14,6,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step178358 : Forces 14 118 16 [1,8,4,0,7,11,14,6,15,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step178359 : Forces 14 118 16 [1,8,4,0,7,11,14,6,0,10,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step169296 : Forces 14 118 15 [1,8,4,0,7,11,14,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step178356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178358⟩, True.intro⟩, step178359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178360 : Forces 14 118 16 [1,8,4,0,7,11,0,6,14,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step178361 : Forces 14 118 16 [1,8,4,15,7,11,0,6,14,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step183695 : Forces 14 118 17 [1,8,4,0,7,11,15,6,14,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183696 : Forces 14 118 17 [1,8,4,16,7,11,15,6,14,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step183697 : Forces 14 118 17 [1,8,4,0,7,11,15,6,14,10,16,3,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step178362 : Forces 14 118 16 [1,8,4,0,7,11,15,6,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step183695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178363 : Forces 14 118 16 [1,8,4,0,7,11,0,6,14,10,15,3,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step169297 : Forces 14 118 15 [1,8,4,0,7,11,0,6,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step178360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178361⟩, True.intro⟩, True.intro⟩, step178362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178364 : Forces 14 118 16 [1,8,4,0,7,11,0,6,0,10,14,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step178365 : Forces 14 118 16 [1,8,4,15,7,11,0,6,0,10,14,3,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step178366 : Forces 14 118 16 [1,8,4,0,7,11,15,6,0,10,14,3,2] [] Required := by
  refine priced 6 [(1,p 0x54a4a058a41842082102)] ?_
  decide +kernel

theorem step183698 : Forces 14 118 17 [1,8,4,0,7,11,0,6,15,10,14,3,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step183699 : Forces 14 118 17 [1,8,4,16,7,11,0,6,15,10,14,3,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step183700 : Forces 14 118 17 [1,8,4,0,7,11,16,6,15,10,14,3,2] [] Required := by
  refine collision 5 7 9 12 27 ?_
  decide +kernel

theorem step178367 : Forces 14 118 16 [1,8,4,0,7,11,0,6,15,10,14,3,2] [] Required := by
  refine splitGap ?_ step183698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183699⟩, True.intro⟩, True.intro⟩, step183700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169298 : Forces 14 118 15 [1,8,4,0,7,11,0,6,0,10,14,3,2] [] Required := by
  refine splitGap ?_ step178364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178365⟩, True.intro⟩, True.intro⟩, step178366⟩, True.intro⟩, step178367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151956 : Forces 14 118 14 [1,8,4,0,7,11,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step169294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169295⟩, True.intro⟩, True.intro⟩, step169296⟩, True.intro⟩, step169297⟩, True.intro⟩, step169298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116691 : Forces 14 118 13 [1,8,4,0,7,11,0,6,0,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151956
  decide +kernel

theorem step70262 : Forces 14 118 12 [1,8,4,0,7,11,0,6,0,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116691
  decide +kernel

theorem step70263 : Forces 14 118 12 [1,8,4,0,7,0,11,6,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step70264 : Forces 14 118 12 [1,8,4,0,7,0,0,6,11,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468c41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step70265 : Forces 14 118 12 [1,8,4,0,7,0,0,6,0,10,11,3,2] [] Required := by
  refine priced 10001 [(556,p 0xa9294113c631458a41842082102),(1666,p 0x2a4a5044f18c5162106),(1667,p 0x99294113463142108)] ?_
  decide +kernel

theorem step37309 : Forces 14 118 11 [1,8,4,0,7,0,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step70260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70261⟩, True.intro⟩, step70262⟩, step70263⟩, True.intro⟩, step70264⟩, True.intro⟩, step70265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37310 : Forces 14 118 11 [1,8,4,0,7,0,0,6,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step20104 : Forces 14 118 10 [1,8,4,0,7,0,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37305⟩, True.intro⟩, step37306⟩, step37307⟩, True.intro⟩, step37308⟩, step37309⟩, step37310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10672 : Forces 14 118 9 [1,8,4,0,7,0,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20104
  decide +kernel

theorem step10673 : Forces 14 118 9 [1,0,4,8,7,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20105 : Forces 14 118 10 [1,0,4,0,7,8,0,6,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70266 : Forces 14 118 12 [1,9,4,0,7,8,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step70267 : Forces 14 118 12 [1,9,4,11,7,8,0,6,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step70268 : Forces 14 118 12 [1,9,4,0,7,8,11,6,0,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6d5292814938949868c41852082902),(1,p 0xdb6a94940949c68a41842082102),(1,p 0x1b5552528162106),(5,p 0xbaa4a52)] ?_
  decide +kernel

theorem step116692 : Forces 14 118 13 [1,9,4,0,7,8,0,6,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step116693 : Forces 14 118 13 [1,9,4,12,7,8,0,6,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step116694 : Forces 14 118 13 [1,9,4,0,7,8,12,6,11,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x6db2d4914a40a51c68c41852082902),(1304,p 0x6ca5282108),(1739,p 0x5294)] ?_
  decide +kernel

theorem step116695 : Forces 14 118 13 [1,9,4,0,7,8,0,6,11,12,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48d5a0a94730939468c41862083102),(834,p 0x39ce)] ?_
  decide +kernel

theorem step116696 : Forces 14 118 13 [1,9,4,0,7,8,0,6,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step70269 : Forces 14 118 12 [1,9,4,0,7,8,0,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step116692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116693⟩, True.intro⟩, True.intro⟩, step116694⟩, True.intro⟩, True.intro⟩, step116695⟩, step116696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116697 : Forces 14 118 13 [1,9,4,0,7,8,0,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116698 : Forces 14 118 13 [1,9,4,12,7,8,0,6,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step116699 : Forces 14 118 13 [1,9,4,0,7,8,12,6,0,11,0,3,2] [] Required := by
  refine priced 10000 [(256,p 0x1b356a366a50292714930949488e41862083102),(770,p 0x6cd5a8a94940949c68c41842082102),(2307,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step116700 : Forces 14 118 13 [1,9,4,0,7,8,0,6,12,11,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a0a94730939478c41862083102),(385,p 0xc5ac39ce),(384,p 0x39ce)] ?_
  decide +kernel

theorem step116701 : Forces 14 118 13 [1,9,4,0,7,8,0,6,0,11,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step70270 : Forces 14 118 12 [1,9,4,0,7,8,0,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step116697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116698⟩, True.intro⟩, True.intro⟩, step116699⟩, True.intro⟩, step116700⟩, True.intro⟩, step116701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70271 : Forces 14 118 12 [1,9,4,0,7,8,0,6,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37311 : Forces 14 118 11 [1,9,4,0,7,8,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70267⟩, True.intro⟩, True.intro⟩, step70268⟩, True.intro⟩, step70269⟩, step70270⟩, step70271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20106 : Forces 14 118 10 [1,9,4,0,7,8,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37311
  decide +kernel

theorem step20107 : Forces 14 118 10 [1,0,4,9,7,8,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20108 : Forces 14 118 10 [1,0,4,0,7,8,9,6,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step20109 : Forces 14 118 10 [1,0,4,0,7,8,0,6,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step37312 : Forces 14 118 11 [1,0,4,0,7,8,0,6,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37313 : Forces 14 118 11 [1,10,4,0,7,8,0,6,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step37314 : Forces 14 118 11 [1,0,4,10,7,8,0,6,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37315 : Forces 14 118 11 [1,0,4,0,7,8,10,6,0,9,0,3,2] [] Required := by
  refine priced 10001 [(224,p 0x366ad46cd4a0524e292614929120831e3882),(149,p 0x1b356a2e5250292712930f1c83162882),(1045,p 0xd9ab515292812938b14830e1882)] ?_
  decide +kernel

theorem step37316 : Forces 14 118 11 [1,0,4,0,7,8,0,6,10,9,0,3,2] [] Required := by
  refine priced 5001 [(238,p 0x366ad435691ab41528e614728f1c831a3082),(159,p 0x366ad435691ab41524e610728d1883162882),(79,p 0x356b2239cc10840e1882)] ?_
  decide +kernel

theorem step37317 : Forces 14 118 11 [1,0,4,0,7,8,0,6,0,9,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step20110 : Forces 14 118 10 [1,0,4,0,7,8,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step37312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37313⟩, True.intro⟩, step37314⟩, True.intro⟩, True.intro⟩, step37315⟩, True.intro⟩, step37316⟩, True.intro⟩, step37317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20111 : Forces 14 118 10 [1,0,4,0,7,8,0,6,0,0,9,3,2] [] Required := by
  refine priced 9999 [(91,p 0x36d9a941524e612728f1c831a3082),(636,p 0x36d96941324e610728d1883162882),(91,p 0x36a92941120e610728d14830e1882),(182,p 0x36a92941120e60e728d14830e1882),(91,p 0x36a92941120e60e728b14830e1882),(636,p 0x55325282239cc10840e1882)] ?_
  decide +kernel

theorem step10674 : Forces 14 118 9 [1,0,4,0,7,8,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20106⟩, True.intro⟩, step20107⟩, True.intro⟩, True.intro⟩, step20108⟩, True.intro⟩, step20109⟩, step20110⟩, step20111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20112 : Forces 14 118 10 [1,0,4,0,7,0,8,6,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20113 : Forces 14 118 10 [1,9,4,0,7,0,8,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step20114 : Forces 14 118 10 [1,0,4,9,7,0,8,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20115 : Forces 14 118 10 [1,0,4,0,7,9,8,6,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step20116 : Forces 14 118 10 [1,0,4,0,7,0,8,6,9,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db354914a40a51c992628d1483162882),(834,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20117 : Forces 14 118 10 [1,0,4,0,7,0,8,6,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step20118 : Forces 14 118 10 [1,0,4,0,7,0,8,6,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step10675 : Forces 14 118 9 [1,0,4,0,7,0,8,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20113⟩, True.intro⟩, step20114⟩, True.intro⟩, step20115⟩, True.intro⟩, True.intro⟩, step20116⟩, step20117⟩, step20118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20119 : Forces 14 118 10 [1,0,4,0,7,0,0,6,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f1883162882),(2,p 0xdb6529229482688e628d1083122082),(2,p 0x6ca52889e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20120 : Forces 14 118 10 [1,9,4,0,7,0,0,6,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step20121 : Forces 14 118 10 [1,0,4,9,7,0,0,6,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398818c3162882),(2,p 0x36d94a48a5209a2398a18c4122082),(2,p 0x36529444f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20122 : Forces 14 118 10 [1,0,4,0,7,9,0,6,8,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step20123 : Forces 14 118 10 [1,0,4,0,7,0,9,6,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db354914a40a51c992628d1483162882),(834,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20124 : Forces 14 118 10 [1,0,4,0,7,0,0,6,8,9,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step20125 : Forces 14 118 10 [1,0,4,0,7,0,0,6,8,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step10676 : Forces 14 118 9 [1,0,4,0,7,0,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step20119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20120⟩, True.intro⟩, step20121⟩, True.intro⟩, step20122⟩, step20123⟩, True.intro⟩, True.intro⟩, step20124⟩, step20125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20126 : Forces 14 118 10 [1,0,4,0,7,0,0,6,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70272 : Forces 14 118 12 [1,9,4,0,7,0,0,6,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step70273 : Forces 14 118 12 [1,9,4,11,7,0,0,6,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step116702 : Forces 14 118 13 [1,9,4,0,7,11,0,6,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116703 : Forces 14 118 13 [1,9,4,12,7,11,0,6,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step116704 : Forces 14 118 13 [1,9,4,0,7,11,12,6,0,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step116705 : Forces 14 118 13 [1,9,4,0,7,11,0,6,12,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step116706 : Forces 14 118 13 [1,9,4,0,7,11,0,6,0,8,12,3,2] [] Required := by
  refine priced 9998 [(204,p 0x6cd4a0a92730839478c41862083102),(612,p 0x5ca4a0990730839468a41852082902),(1837,p 0x992940839c2108)] ?_
  decide +kernel

theorem step70274 : Forces 14 118 12 [1,9,4,0,7,11,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step116702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116703⟩, True.intro⟩, True.intro⟩, step116704⟩, True.intro⟩, step116705⟩, True.intro⟩, step116706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116707 : Forces 14 118 13 [1,9,4,0,7,0,11,6,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116708 : Forces 14 118 13 [1,9,4,12,7,0,11,6,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step116709 : Forces 14 118 13 [1,9,4,0,7,12,11,6,0,8,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c58a41842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step116710 : Forces 14 118 13 [1,9,4,0,7,0,11,6,12,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c831468c41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step116711 : Forces 14 118 13 [1,9,4,0,7,0,11,6,0,8,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70275 : Forces 14 118 12 [1,9,4,0,7,0,11,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step116707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116708⟩, True.intro⟩, step116709⟩, True.intro⟩, True.intro⟩, step116710⟩, True.intro⟩, step116711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70276 : Forces 14 118 12 [1,9,4,0,7,0,0,6,11,8,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad4356918b4154c931478c41852082902),(476,p 0x366ad4356916b4154c831468c41852082902),(477,p 0x1e318c)] ?_
  decide +kernel

theorem step70277 : Forces 14 118 12 [1,9,4,0,7,0,0,6,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37318 : Forces 14 118 11 [1,9,4,0,7,0,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step70272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70273⟩, True.intro⟩, step70274⟩, step70275⟩, True.intro⟩, step70276⟩, True.intro⟩, step70277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20127 : Forces 14 118 10 [1,9,4,0,7,0,0,6,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37318
  decide +kernel

theorem step20128 : Forces 14 118 10 [1,0,4,9,7,0,0,6,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37319 : Forces 14 118 11 [1,0,4,0,7,9,0,6,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f1883162882),(2,p 0x6cd5a8a94941320e60e728d1083122082),(2,p 0x1ab59325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step116712 : Forces 14 118 13 [1,10,4,0,7,9,0,6,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116713 : Forces 14 118 13 [1,10,4,12,7,9,0,6,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step151957 : Forces 14 118 14 [1,10,4,0,7,9,12,6,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step151958 : Forces 14 118 14 [1,10,4,13,7,9,12,6,0,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step151959 : Forces 14 118 14 [1,10,4,0,7,9,12,6,13,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step151960 : Forces 14 118 14 [1,10,4,0,7,9,12,6,0,8,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step116714 : Forces 14 118 13 [1,10,4,0,7,9,12,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step151957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151959⟩, True.intro⟩, step151960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116715 : Forces 14 118 13 [1,10,4,0,7,9,0,6,12,8,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48d5a0a94730939468c41862083102),(834,p 0x39ce)] ?_
  decide +kernel

theorem step116716 : Forces 14 118 13 [1,10,4,0,7,9,0,6,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step70278 : Forces 14 118 12 [1,10,4,0,7,9,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step116712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116713⟩, True.intro⟩, True.intro⟩, step116714⟩, True.intro⟩, step116715⟩, True.intro⟩, step116716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37320 : Forces 14 118 11 [1,10,4,0,7,9,0,6,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step70278
  decide +kernel

theorem step37321 : Forces 14 118 11 [1,0,4,10,7,9,0,6,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939841ca1ce4162882),(2,p 0xd9ab51529282641cc1ce5122082),(2,p 0xd5ac99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37322 : Forces 14 118 11 [1,0,4,0,7,9,10,6,0,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step37323 : Forces 14 118 11 [1,0,4,0,7,9,0,6,10,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step37324 : Forces 14 118 11 [1,0,4,0,7,9,0,6,0,8,10,3,2] [] Required := by
  refine priced 10002 [(30,p 0xd9a941528e612728f1c831a3082),(31,p 0xd96941528e612728f1c831a3082),(427,p 0xd94941524e610728d1883162882),(183,p 0xc94941324e610728d1883162882),(183,p 0xa94941320e610728b1483122082),(122,p 0xa94941320e60e728b1483122082),(609,p 0x5494a088e730910830e1882),(61,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step20129 : Forces 14 118 10 [1,0,4,0,7,9,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step37319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37320⟩, True.intro⟩, step37321⟩, True.intro⟩, True.intro⟩, step37322⟩, True.intro⟩, step37323⟩, True.intro⟩, step37324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20130 : Forces 14 118 10 [1,0,4,0,7,0,9,6,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step20131 : Forces 14 118 10 [1,0,4,0,7,0,0,6,9,8,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step20132 : Forces 14 118 10 [1,0,4,0,7,0,0,6,0,8,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282aa92628f1c831a3082),(31,p 0x1b2d282aa92628f1c831a3082),(427,p 0x1b29282a990628d1883162882),(183,p 0x19292826990628d1883162882),(183,p 0x15292826890628b1483122082),(122,p 0x1529282688e628b1483122082),(609,p 0x1525282278c628910830e1882),(61,p 0x12948f18c60e1882)] ?_
  decide +kernel

theorem step10677 : Forces 14 118 9 [1,0,4,0,7,0,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step20126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20127⟩, True.intro⟩, step20128⟩, True.intro⟩, step20129⟩, step20130⟩, True.intro⟩, step20131⟩, True.intro⟩, step20132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10678 : Forces 14 118 9 [1,0,4,0,7,0,0,6,0,0,8,3,2] [] Required := by
  refine priced 5000 [(149,p 0x6db35282a992628f1c83162882),(89,p 0x6db35282a992628d1883162882),(119,p 0x6d525282278c628b10830e1882),(655,p 0x5d325282278c628b10830e1882)] ?_
  decide +kernel

theorem step4575 : Forces 14 118 8 [1,0,4,0,7,0,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10672⟩, True.intro⟩, step10673⟩, True.intro⟩, step10674⟩, step10675⟩, True.intro⟩, step10676⟩, step10677⟩, step10678⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
