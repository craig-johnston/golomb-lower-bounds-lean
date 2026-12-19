import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31903 : Forces 14 118 11 [1,3,0,0,6,0,0,0,8,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa990628f34518828c2),(2,p 0x6cd5a8aa688e628d24418820c2),(2,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step59100 : Forces 14 118 12 [1,3,10,0,6,0,0,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d54c831478c41852082902),(2,p 0x366ad455344731468841842082102),(2,p 0x6ad64d13c63142108)] ?_
  decide +kernel

theorem step59101 : Forces 14 118 12 [1,3,10,11,6,0,0,0,8,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step59102 : Forces 14 118 12 [1,3,10,0,6,11,0,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step101369 : Forces 14 118 13 [1,3,10,0,6,0,11,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step101370 : Forces 14 118 13 [1,3,10,12,6,0,11,0,8,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step176136 : Forces 14 118 16 [1,3,10,0,6,12,11,0,8,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176137 : Forces 14 118 16 [1,3,10,15,6,12,11,0,8,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step176138 : Forces 14 118 16 [1,3,10,0,6,12,11,15,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step176139 : Forces 14 118 16 [1,3,10,0,6,12,11,0,8,9,15,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step165661 : Forces 14 118 15 [1,3,10,0,6,12,11,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step176136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176138⟩, True.intro⟩, True.intro⟩, step176139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141766 : Forces 14 118 14 [1,3,10,0,6,12,11,0,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165661
  decide +kernel

theorem step101371 : Forces 14 118 13 [1,3,10,0,6,12,11,0,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141766
  decide +kernel

theorem step101372 : Forces 14 118 13 [1,3,10,0,6,0,11,12,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step101373 : Forces 14 118 13 [1,3,10,0,6,0,11,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step59103 : Forces 14 118 12 [1,3,10,0,6,0,11,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step101369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101370⟩, True.intro⟩, step101371⟩, True.intro⟩, step101372⟩, True.intro⟩, True.intro⟩, step101373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101374 : Forces 14 118 13 [1,3,10,0,6,0,0,11,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step101375 : Forces 14 118 13 [1,3,10,12,6,0,0,11,8,9,0,5,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step101376 : Forces 14 118 13 [1,3,10,0,6,12,0,11,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step101377 : Forces 14 118 13 [1,3,10,0,6,0,12,11,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step101378 : Forces 14 118 13 [1,3,10,0,6,0,0,11,8,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59104 : Forces 14 118 12 [1,3,10,0,6,0,0,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step101374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101375⟩, True.intro⟩, step101376⟩, step101377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59105 : Forces 14 118 12 [1,3,10,0,6,0,0,0,8,9,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x55344731468841842082102)] ?_
  decide +kernel

theorem step31904 : Forces 14 118 11 [1,3,10,0,6,0,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step59100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59101⟩, True.intro⟩, step59102⟩, step59103⟩, step59104⟩, True.intro⟩, True.intro⟩, step59105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31905 : Forces 14 118 11 [1,3,0,10,6,0,0,0,8,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step59106 : Forces 14 118 12 [1,3,0,0,6,10,0,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step101379 : Forces 14 118 13 [1,3,11,0,6,10,0,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step101380 : Forces 14 118 13 [1,3,11,12,6,10,0,0,8,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step141767 : Forces 14 118 14 [1,3,11,0,6,10,12,0,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141768 : Forces 14 118 14 [1,3,11,13,6,10,12,0,8,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step186549 : Forces 14 118 19 [1,3,11,0,6,10,12,13,8,9,0,5,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186550 : Forces 14 118 19 [1,3,11,18,6,10,12,13,8,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 33 ?_
  decide +kernel

theorem step186551 : Forces 14 118 19 [1,3,11,0,6,10,12,13,8,9,18,5,2] [] Required := by
  refine collision 6 8 10 13 25 ?_
  decide +kernel

theorem step185458 : Forces 14 118 18 [1,3,11,0,6,10,12,13,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step186549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182227 : Forces 14 118 17 [1,3,11,0,6,10,12,13,8,9,0,5,2] [] Required := by
  refine advance 8 10 ?_ step185458
  decide +kernel

theorem step176140 : Forces 14 118 16 [1,3,11,0,6,10,12,13,8,9,0,5,2] [] Required := by
  refine advance 4 6 ?_ step182227
  decide +kernel

theorem step165662 : Forces 14 118 15 [1,3,11,0,6,10,12,13,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176140
  decide +kernel

theorem step141769 : Forces 14 118 14 [1,3,11,0,6,10,12,13,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165662
  decide +kernel

theorem step141770 : Forces 14 118 14 [1,3,11,0,6,10,12,0,8,9,13,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step101381 : Forces 14 118 13 [1,3,11,0,6,10,12,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step141767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141769⟩, True.intro⟩, True.intro⟩, step141770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141771 : Forces 14 118 14 [1,3,11,0,6,10,0,12,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141772 : Forces 14 118 14 [1,3,11,13,6,10,0,12,8,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step141773 : Forces 14 118 14 [1,3,11,0,6,10,13,12,8,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step141774 : Forces 14 118 14 [1,3,11,0,6,10,0,12,8,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step101382 : Forces 14 118 13 [1,3,11,0,6,10,0,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step141771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141772⟩, True.intro⟩, True.intro⟩, step141773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101383 : Forces 14 118 13 [1,3,11,0,6,10,0,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step59107 : Forces 14 118 12 [1,3,11,0,6,10,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step101379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101380⟩, True.intro⟩, True.intro⟩, step101381⟩, step101382⟩, True.intro⟩, True.intro⟩, step101383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59108 : Forces 14 118 12 [1,3,0,11,6,10,0,0,8,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step101384 : Forces 14 118 13 [1,3,0,0,6,10,11,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step101385 : Forces 14 118 13 [1,3,12,0,6,10,11,0,8,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step101386 : Forces 14 118 13 [1,3,0,12,6,10,11,0,8,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step141775 : Forces 14 118 14 [1,3,0,0,6,10,11,12,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step141776 : Forces 14 118 14 [1,3,13,0,6,10,11,12,8,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step141777 : Forces 14 118 14 [1,3,0,13,6,10,11,12,8,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step141778 : Forces 14 118 14 [1,3,0,0,6,10,11,12,8,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step101387 : Forces 14 118 13 [1,3,0,0,6,10,11,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step141775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141776⟩, step141777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101388 : Forces 14 118 13 [1,3,0,0,6,10,11,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step59109 : Forces 14 118 12 [1,3,0,0,6,10,11,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step101384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101385⟩, step101386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101387⟩, True.intro⟩, True.intro⟩, step101388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101389 : Forces 14 118 13 [1,3,0,0,6,10,0,11,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step101390 : Forces 14 118 13 [1,3,12,0,6,10,0,11,8,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step101391 : Forces 14 118 13 [1,3,0,12,6,10,0,11,8,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step101392 : Forces 14 118 13 [1,3,0,0,6,10,12,11,8,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step101393 : Forces 14 118 13 [1,3,0,0,6,10,0,11,8,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59110 : Forces 14 118 12 [1,3,0,0,6,10,0,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step101389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101390⟩, step101391⟩, True.intro⟩, True.intro⟩, step101392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59111 : Forces 14 118 12 [1,3,0,0,6,10,0,0,8,9,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step31906 : Forces 14 118 11 [1,3,0,0,6,10,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step59106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59107⟩, step59108⟩, True.intro⟩, True.intro⟩, step59109⟩, step59110⟩, True.intro⟩, True.intro⟩, step59111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59112 : Forces 14 118 12 [1,3,0,0,6,0,10,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step101394 : Forces 14 118 13 [1,3,11,0,6,0,10,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step101395 : Forces 14 118 13 [1,3,11,12,6,0,10,0,8,9,0,5,2] [] Required := by
  refine priced 10002 [(31,p 0x6cd5a86ad25ca41ca9062873103186),(550,p 0x6cd5a86ad25ca41c99062873103186),(31,p 0x366ad435692a520e4c83143188),(168,p 0x366ad431692a4a0e4473143188),(321,p 0x1b356a2a4a0e4473143188),(107,p 0xd9ab515210722398a),(31,p 0x8420398c),(382,p 0x8420318c)] ?_
  decide +kernel

theorem step141779 : Forces 14 118 14 [1,3,11,0,6,12,10,0,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141780 : Forces 14 118 14 [1,3,11,13,6,12,10,0,8,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step182228 : Forces 14 118 17 [1,3,11,0,6,12,10,13,8,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182229 : Forces 14 118 17 [1,3,11,16,6,12,10,13,8,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step182230 : Forces 14 118 17 [1,3,11,0,6,12,10,13,8,9,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step176141 : Forces 14 118 16 [1,3,11,0,6,12,10,13,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step182228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165663 : Forces 14 118 15 [1,3,11,0,6,12,10,13,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176141
  decide +kernel

theorem step141781 : Forces 14 118 14 [1,3,11,0,6,12,10,13,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165663
  decide +kernel

theorem step141782 : Forces 14 118 14 [1,3,11,0,6,12,10,0,8,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step101396 : Forces 14 118 13 [1,3,11,0,6,12,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step141779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141781⟩, True.intro⟩, True.intro⟩, step141782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141783 : Forces 14 118 14 [1,3,11,0,6,0,10,12,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141784 : Forces 14 118 14 [1,3,11,13,6,0,10,12,8,9,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step141785 : Forces 14 118 14 [1,3,11,0,6,13,10,12,8,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step141786 : Forces 14 118 14 [1,3,11,0,6,0,10,12,8,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step101397 : Forces 14 118 13 [1,3,11,0,6,0,10,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step141783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141784⟩, True.intro⟩, step141785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101398 : Forces 14 118 13 [1,3,11,0,6,0,10,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step59113 : Forces 14 118 12 [1,3,11,0,6,0,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step101394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101395⟩, True.intro⟩, step101396⟩, True.intro⟩, step101397⟩, True.intro⟩, True.intro⟩, step101398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59114 : Forces 14 118 12 [1,3,0,11,6,0,10,0,8,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step59115 : Forces 14 118 12 [1,3,0,0,6,11,10,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step101399 : Forces 14 118 13 [1,3,0,0,6,0,10,11,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step141787 : Forces 14 118 14 [1,3,12,0,6,0,10,11,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141788 : Forces 14 118 14 [1,3,12,13,6,0,10,11,8,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step141789 : Forces 14 118 14 [1,3,12,0,6,13,10,11,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step141790 : Forces 14 118 14 [1,3,12,0,6,0,10,11,8,9,13,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step101400 : Forces 14 118 13 [1,3,12,0,6,0,10,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step141787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141788⟩, True.intro⟩, step141789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101401 : Forces 14 118 13 [1,3,0,12,6,0,10,11,8,9,0,5,2] [] Required := by
  refine priced 10001 [(108,p 0xd9ab50d5a46ad0549314418834618830c2),(645,p 0xd9ab50d5a45ad04c831439882c518828c2),(322,p 0x6cd5a85ad244831439882c518828c2)] ?_
  decide +kernel

theorem step101402 : Forces 14 118 13 [1,3,0,0,6,12,10,11,8,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step101403 : Forces 14 118 13 [1,3,0,0,6,0,10,11,8,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59116 : Forces 14 118 12 [1,3,0,0,6,0,10,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step101399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101400⟩, step101401⟩, True.intro⟩, step101402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59117 : Forces 14 118 12 [1,3,0,0,6,0,10,0,8,9,11,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step31907 : Forces 14 118 11 [1,3,0,0,6,0,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step59112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59113⟩, step59114⟩, True.intro⟩, step59115⟩, True.intro⟩, step59116⟩, True.intro⟩, True.intro⟩, step59117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59118 : Forces 14 118 12 [1,3,0,0,6,0,0,10,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step101404 : Forces 14 118 13 [1,3,11,0,6,0,0,10,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step101405 : Forces 14 118 13 [1,3,11,12,6,0,0,10,8,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step101406 : Forces 14 118 13 [1,3,11,0,6,12,0,10,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step141791 : Forces 14 118 14 [1,3,11,0,6,0,12,10,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141792 : Forces 14 118 14 [1,3,11,13,6,0,12,10,8,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step182231 : Forces 14 118 17 [1,3,11,0,6,13,12,10,8,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182232 : Forces 14 118 17 [1,3,11,16,6,13,12,10,8,9,0,5,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step182233 : Forces 14 118 17 [1,3,11,0,6,13,12,10,8,9,16,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step176142 : Forces 14 118 16 [1,3,11,0,6,13,12,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step182231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165664 : Forces 14 118 15 [1,3,11,0,6,13,12,10,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176142
  decide +kernel

theorem step141793 : Forces 14 118 14 [1,3,11,0,6,13,12,10,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165664
  decide +kernel

theorem step141794 : Forces 14 118 14 [1,3,11,0,6,0,12,10,8,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step101407 : Forces 14 118 13 [1,3,11,0,6,0,12,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step141791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141792⟩, True.intro⟩, step141793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101408 : Forces 14 118 13 [1,3,11,0,6,0,0,10,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step59119 : Forces 14 118 12 [1,3,11,0,6,0,0,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step101404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101405⟩, True.intro⟩, step101406⟩, step101407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59120 : Forces 14 118 12 [1,3,0,11,6,0,0,10,8,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step59121 : Forces 14 118 12 [1,3,0,0,6,11,0,10,8,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step101409 : Forces 14 118 13 [1,3,0,0,6,0,11,10,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step141795 : Forces 14 118 14 [1,3,12,0,6,0,11,10,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141796 : Forces 14 118 14 [1,3,12,13,6,0,11,10,8,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step165665 : Forces 14 118 15 [1,3,12,0,6,13,11,10,8,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165666 : Forces 14 118 15 [1,3,12,14,6,13,11,10,8,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step165667 : Forces 14 118 15 [1,3,12,0,6,13,11,10,8,9,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step141797 : Forces 14 118 14 [1,3,12,0,6,13,11,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step165665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141798 : Forces 14 118 14 [1,3,12,0,6,0,11,10,8,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step101410 : Forces 14 118 13 [1,3,12,0,6,0,11,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step141795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141796⟩, True.intro⟩, step141797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101411 : Forces 14 118 13 [1,3,0,12,6,0,11,10,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step101412 : Forces 14 118 13 [1,3,0,0,6,12,11,10,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step101413 : Forces 14 118 13 [1,3,0,0,6,0,11,10,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step59122 : Forces 14 118 12 [1,3,0,0,6,0,11,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step101409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101410⟩, step101411⟩, True.intro⟩, step101412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59123 : Forces 14 118 12 [1,3,0,0,6,0,0,10,8,9,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31908 : Forces 14 118 11 [1,3,0,0,6,0,0,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step59118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59119⟩, step59120⟩, True.intro⟩, step59121⟩, step59122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31909 : Forces 14 118 11 [1,3,0,0,6,0,0,0,8,9,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step17350 : Forces 14 118 10 [1,3,0,0,6,0,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step31903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31904⟩, step31905⟩, True.intro⟩, step31906⟩, step31907⟩, step31908⟩, True.intro⟩, True.intro⟩, step31909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31910 : Forces 14 118 11 [1,3,0,0,6,0,0,0,8,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step31911 : Forces 14 118 11 [1,3,10,0,6,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step31912 : Forces 14 118 11 [1,3,0,10,6,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step31913 : Forces 14 118 11 [1,3,0,0,6,10,0,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step59124 : Forces 14 118 12 [1,3,0,0,6,0,10,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step59125 : Forces 14 118 12 [1,3,11,0,6,0,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step101414 : Forces 14 118 13 [1,3,0,11,6,0,10,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step101415 : Forces 14 118 13 [1,3,12,11,6,0,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step141799 : Forces 14 118 14 [1,3,0,11,6,12,10,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step141800 : Forces 14 118 14 [1,3,13,11,6,12,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176143 : Forces 14 118 16 [1,3,0,11,6,12,10,13,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176144 : Forces 14 118 16 [1,3,15,11,6,12,10,13,8,0,9,5,2] [] Required := by
  refine collision 1 5 5 8 35 ?_
  decide +kernel

theorem step176145 : Forces 14 118 16 [1,3,0,11,6,12,10,13,8,15,9,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step165668 : Forces 14 118 15 [1,3,0,11,6,12,10,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step176143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141801 : Forces 14 118 14 [1,3,0,11,6,12,10,13,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165668
  decide +kernel

theorem step141802 : Forces 14 118 14 [1,3,0,11,6,12,10,0,8,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step101416 : Forces 14 118 13 [1,3,0,11,6,12,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step141799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141801⟩, True.intro⟩, step141802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141803 : Forces 14 118 14 [1,3,0,11,6,0,10,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141804 : Forces 14 118 14 [1,3,13,11,6,0,10,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141805 : Forces 14 118 14 [1,3,0,11,6,13,10,12,8,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step141806 : Forces 14 118 14 [1,3,0,11,6,0,10,12,8,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step101417 : Forces 14 118 13 [1,3,0,11,6,0,10,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step141803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141804⟩, True.intro⟩, True.intro⟩, step141805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101418 : Forces 14 118 13 [1,3,0,11,6,0,10,0,8,12,9,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step59126 : Forces 14 118 12 [1,3,0,11,6,0,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step101414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101415⟩, True.intro⟩, True.intro⟩, step101416⟩, True.intro⟩, step101417⟩, True.intro⟩, step101418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101419 : Forces 14 118 13 [1,3,0,0,6,11,10,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step101420 : Forces 14 118 13 [1,3,12,0,6,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step141807 : Forces 14 118 14 [1,3,0,12,6,11,10,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step141808 : Forces 14 118 14 [1,3,13,12,6,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141809 : Forces 14 118 14 [1,3,0,12,6,11,10,13,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step141810 : Forces 14 118 14 [1,3,0,12,6,11,10,0,8,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step101421 : Forces 14 118 13 [1,3,0,12,6,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step141807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141809⟩, True.intro⟩, step141810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141811 : Forces 14 118 14 [1,3,0,0,6,11,10,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141812 : Forces 14 118 14 [1,3,13,0,6,11,10,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141813 : Forces 14 118 14 [1,3,0,13,6,11,10,12,8,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step141814 : Forces 14 118 14 [1,3,0,0,6,11,10,12,8,13,9,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step101422 : Forces 14 118 13 [1,3,0,0,6,11,10,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step141811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141812⟩, step141813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101423 : Forces 14 118 13 [1,3,0,0,6,11,10,0,8,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step59127 : Forces 14 118 12 [1,3,0,0,6,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step101419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101420⟩, step101421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101422⟩, True.intro⟩, step101423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101424 : Forces 14 118 13 [1,3,0,0,6,0,10,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step101425 : Forces 14 118 13 [1,3,12,0,6,0,10,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step141815 : Forces 14 118 14 [1,3,0,12,6,0,10,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141816 : Forces 14 118 14 [1,3,13,12,6,0,10,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141817 : Forces 14 118 14 [1,3,0,12,6,13,10,11,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step141818 : Forces 14 118 14 [1,3,0,12,6,0,10,11,8,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step101426 : Forces 14 118 13 [1,3,0,12,6,0,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step141815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141816⟩, True.intro⟩, True.intro⟩, step141817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141819 : Forces 14 118 14 [1,3,0,0,6,12,10,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141820 : Forces 14 118 14 [1,3,13,0,6,12,10,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141821 : Forces 14 118 14 [1,3,0,13,6,12,10,11,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141822 : Forces 14 118 14 [1,3,0,0,6,12,10,11,8,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step101427 : Forces 14 118 13 [1,3,0,0,6,12,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step141819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141820⟩, step141821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101428 : Forces 14 118 13 [1,3,0,0,6,0,10,11,8,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step59128 : Forces 14 118 12 [1,3,0,0,6,0,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step101424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101425⟩, step101426⟩, True.intro⟩, step101427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59129 : Forces 14 118 12 [1,3,0,0,6,0,10,0,8,11,9,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step31914 : Forces 14 118 11 [1,3,0,0,6,0,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step59124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59125⟩, step59126⟩, True.intro⟩, step59127⟩, True.intro⟩, step59128⟩, True.intro⟩, step59129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59130 : Forces 14 118 12 [1,3,0,0,6,0,0,10,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step59131 : Forces 14 118 12 [1,3,11,0,6,0,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step101429 : Forces 14 118 13 [1,3,0,11,6,0,0,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step101430 : Forces 14 118 13 [1,3,12,11,6,0,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step101431 : Forces 14 118 13 [1,3,0,11,6,12,0,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step141823 : Forces 14 118 14 [1,3,0,11,6,0,12,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141824 : Forces 14 118 14 [1,3,13,11,6,0,12,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141825 : Forces 14 118 14 [1,3,0,11,6,13,12,10,8,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step141826 : Forces 14 118 14 [1,3,0,11,6,0,12,10,8,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step101432 : Forces 14 118 13 [1,3,0,11,6,0,12,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step141823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141824⟩, True.intro⟩, True.intro⟩, step141825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101433 : Forces 14 118 13 [1,3,0,11,6,0,0,10,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step59132 : Forces 14 118 12 [1,3,0,11,6,0,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step101429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101430⟩, True.intro⟩, True.intro⟩, step101431⟩, step101432⟩, True.intro⟩, True.intro⟩, step101433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101434 : Forces 14 118 13 [1,3,0,0,6,11,0,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step101435 : Forces 14 118 13 [1,3,12,0,6,11,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step101436 : Forces 14 118 13 [1,3,0,12,6,11,0,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step141827 : Forces 14 118 14 [1,3,0,0,6,11,12,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141828 : Forces 14 118 14 [1,3,13,0,6,11,12,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step141829 : Forces 14 118 14 [1,3,0,13,6,11,12,10,8,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step141830 : Forces 14 118 14 [1,3,0,0,6,11,12,10,8,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step101437 : Forces 14 118 13 [1,3,0,0,6,11,12,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step141827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141828⟩, step141829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101438 : Forces 14 118 13 [1,3,0,0,6,11,0,10,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step59133 : Forces 14 118 12 [1,3,0,0,6,11,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step101434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101435⟩, step101436⟩, True.intro⟩, True.intro⟩, step101437⟩, True.intro⟩, True.intro⟩, step101438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101439 : Forces 14 118 13 [1,3,0,0,6,0,11,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step101440 : Forces 14 118 13 [1,3,12,0,6,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step101441 : Forces 14 118 13 [1,3,0,12,6,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step101442 : Forces 14 118 13 [1,3,0,0,6,12,11,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step101443 : Forces 14 118 13 [1,3,0,0,6,0,11,10,8,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step59134 : Forces 14 118 12 [1,3,0,0,6,0,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step101439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101440⟩, step101441⟩, True.intro⟩, step101442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59135 : Forces 14 118 12 [1,3,0,0,6,0,0,10,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step31915 : Forces 14 118 11 [1,3,0,0,6,0,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step59130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59131⟩, step59132⟩, True.intro⟩, step59133⟩, step59134⟩, True.intro⟩, True.intro⟩, step59135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31916 : Forces 14 118 11 [1,3,0,0,6,0,0,0,8,10,9,5,2] [] Required := by
  refine priced 9999 [(593,p 0xba6990628f2c518828c2),(85,p 0xba698e628d2c418820c2),(169,p 0xaa698e628d24418820c2),(170,p 0x9a688e628d24418820c2),(169,p 0x9a278c628b24318818c2),(424,p 0x9a278c628b1c318818c2),(85,p 0x4cf18c61218c6)] ?_
  decide +kernel

theorem step17351 : Forces 14 118 10 [1,3,0,0,6,0,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31911⟩, step31912⟩, True.intro⟩, step31913⟩, step31914⟩, step31915⟩, True.intro⟩, step31916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17352 : Forces 14 118 10 [1,3,0,0,6,0,0,0,0,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step17353 : Forces 14 118 10 [1,3,9,0,6,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51755344731468a41852082902),(2,p 0x2d6b2689e318c),(1,p 0x2689e318c)] ?_
  decide +kernel

theorem step31917 : Forces 14 118 11 [1,3,0,9,6,0,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c8314398834518828c2),(2,p 0xd9ab515553447314318824418820c2),(2,p 0xd5ac9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step31918 : Forces 14 118 11 [1,3,10,9,6,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step31919 : Forces 14 118 11 [1,3,0,9,6,10,0,0,0,8,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8daea92730839441c834518828c2),(527,p 0x6cd5a8daa990730839439c82c518828c2)] ?_
  decide +kernel

theorem step31920 : Forces 14 118 11 [1,3,0,9,6,0,10,0,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step59136 : Forces 14 118 12 [1,3,0,9,6,0,0,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step59137 : Forces 14 118 12 [1,3,11,9,6,0,0,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step101444 : Forces 14 118 13 [1,3,0,9,6,11,0,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step101445 : Forces 14 118 13 [1,3,12,9,6,11,0,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step141831 : Forces 14 118 14 [1,3,0,9,6,11,12,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141832 : Forces 14 118 14 [1,3,13,9,6,11,12,10,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step141833 : Forces 14 118 14 [1,3,0,9,6,11,12,10,13,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step141834 : Forces 14 118 14 [1,3,0,9,6,11,12,10,0,8,13,5,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step101446 : Forces 14 118 13 [1,3,0,9,6,11,12,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141833⟩, True.intro⟩, step141834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101447 : Forces 14 118 13 [1,3,0,9,6,11,0,10,12,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step101448 : Forces 14 118 13 [1,3,0,9,6,11,0,10,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59138 : Forces 14 118 12 [1,3,0,9,6,11,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101446⟩, True.intro⟩, step101447⟩, True.intro⟩, step101448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59139 : Forces 14 118 12 [1,3,0,9,6,0,11,10,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step59140 : Forces 14 118 12 [1,3,0,9,6,0,0,10,11,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step59141 : Forces 14 118 12 [1,3,0,9,6,0,0,10,0,8,11,5,2] [] Required := by
  refine priced 9 [(1,p 0xd96941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step31921 : Forces 14 118 11 [1,3,0,9,6,0,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step59136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59137⟩, True.intro⟩, True.intro⟩, step59138⟩, step59139⟩, True.intro⟩, step59140⟩, True.intro⟩, step59141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31922 : Forces 14 118 11 [1,3,0,9,6,0,0,0,10,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step31923 : Forces 14 118 11 [1,3,0,9,6,0,0,0,0,8,10,5,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step17354 : Forces 14 118 10 [1,3,0,9,6,0,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31918⟩, True.intro⟩, True.intro⟩, step31919⟩, step31920⟩, step31921⟩, step31922⟩, True.intro⟩, step31923⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
