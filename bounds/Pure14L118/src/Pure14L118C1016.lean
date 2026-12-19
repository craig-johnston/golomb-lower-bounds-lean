import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42632 : Forces 14 118 11 [3,1,0,8,0,0,0,6,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step42633 : Forces 14 118 11 [3,1,10,8,0,0,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step81464 : Forces 14 118 12 [3,1,0,8,10,0,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step81465 : Forces 14 118 12 [3,1,11,8,10,0,0,6,0,0,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db2d282a99062873103186),(2,p 0x36a9494134473143188),(2,p 0x154c94a089e318a)] ?_
  decide +kernel

theorem step129584 : Forces 14 118 13 [3,1,0,8,10,11,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step129585 : Forces 14 118 13 [3,1,12,8,10,11,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step129586 : Forces 14 118 13 [3,1,0,8,10,11,12,6,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step129587 : Forces 14 118 13 [3,1,0,8,10,11,0,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step129588 : Forces 14 118 13 [3,1,0,8,10,11,0,6,0,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step81466 : Forces 14 118 12 [3,1,0,8,10,11,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step129584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129586⟩, True.intro⟩, step129587⟩, step129588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129589 : Forces 14 118 13 [3,1,0,8,10,0,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step129590 : Forces 14 118 13 [3,1,12,8,10,0,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158922 : Forces 14 118 14 [3,1,0,8,10,12,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158923 : Forces 14 118 14 [3,1,13,8,10,12,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158924 : Forces 14 118 14 [3,1,0,8,10,12,11,6,13,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step158925 : Forces 14 118 14 [3,1,0,8,10,12,11,6,0,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step129591 : Forces 14 118 13 [3,1,0,8,10,12,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step158922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158924⟩, step158925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129592 : Forces 14 118 13 [3,1,0,8,10,0,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step129593 : Forces 14 118 13 [3,1,0,8,10,0,11,6,0,12,9,5,2] [] Required := by
  refine priced 10002 [(476,p 0x6cb4a0524e4c831439882c518828c2),(953,p 0x54a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step81467 : Forces 14 118 12 [3,1,0,8,10,0,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step129589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129590⟩, True.intro⟩, True.intro⟩, step129591⟩, True.intro⟩, True.intro⟩, step129592⟩, step129593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129594 : Forces 14 118 13 [3,1,0,8,10,0,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step129595 : Forces 14 118 13 [3,1,12,8,10,0,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step129596 : Forces 14 118 13 [3,1,0,8,10,12,0,6,11,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step129597 : Forces 14 118 13 [3,1,0,8,10,0,12,6,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step129598 : Forces 14 118 13 [3,1,0,8,10,0,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step81468 : Forces 14 118 12 [3,1,0,8,10,0,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step129594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129595⟩, True.intro⟩, True.intro⟩, step129596⟩, step129597⟩, True.intro⟩, True.intro⟩, step129598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81469 : Forces 14 118 12 [3,1,0,8,10,0,0,6,0,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0xb949413447314318824418820c2)] ?_
  decide +kernel

theorem step42634 : Forces 14 118 11 [3,1,0,8,10,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step81464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81465⟩, True.intro⟩, True.intro⟩, step81466⟩, step81467⟩, True.intro⟩, step81468⟩, step81469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81470 : Forces 14 118 12 [3,1,0,8,0,10,0,6,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step81471 : Forces 14 118 12 [3,1,11,8,0,10,0,6,0,0,9,5,2] [] Required := by
  refine priced 10002 [(517,p 0x1b6cb4a0a9273111ca40c51852882942),(62,p 0x1b5ca4a099073111ca40a51852882942),(27,p 0x1b5ca4a0990730f18a40a51852882942),(418,p 0x36b94941320e61e3148),(27,p 0x36b9294131ce61e3148),(10,p 0x3299294111ce61a3148),(99,p 0x2e99294111ce61a2948),(275,p 0xaa64a50447398314a),(89,p 0x2a992940839c314a),(10,p 0xa92948839c294a),(179,p 0x12948739c294a)] ?_
  decide +kernel

theorem step129599 : Forces 14 118 13 [3,1,0,8,11,10,0,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step129600 : Forces 14 118 13 [3,1,12,8,11,10,0,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158926 : Forces 14 118 14 [3,1,0,8,11,10,12,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158927 : Forces 14 118 14 [3,1,13,8,11,10,12,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158928 : Forces 14 118 14 [3,1,0,8,11,10,12,6,13,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step158929 : Forces 14 118 14 [3,1,0,8,11,10,12,6,0,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step129601 : Forces 14 118 13 [3,1,0,8,11,10,12,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step158926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158928⟩, step158929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158930 : Forces 14 118 14 [3,1,0,8,11,10,0,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step158931 : Forces 14 118 14 [3,1,13,8,11,10,0,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158932 : Forces 14 118 14 [3,1,0,8,11,10,13,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step158933 : Forces 14 118 14 [3,1,0,8,11,10,0,6,12,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step129602 : Forces 14 118 13 [3,1,0,8,11,10,0,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step158930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158932⟩, True.intro⟩, True.intro⟩, step158933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129603 : Forces 14 118 13 [3,1,0,8,11,10,0,6,0,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step81472 : Forces 14 118 12 [3,1,0,8,11,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step129599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129601⟩, True.intro⟩, step129602⟩, step129603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129604 : Forces 14 118 13 [3,1,0,8,0,10,11,6,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step129605 : Forces 14 118 13 [3,1,12,8,0,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158934 : Forces 14 118 14 [3,1,0,8,12,10,11,6,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158935 : Forces 14 118 14 [3,1,13,8,12,10,11,6,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158936 : Forces 14 118 14 [3,1,0,8,12,10,11,6,13,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step158937 : Forces 14 118 14 [3,1,0,8,12,10,11,6,0,13,9,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step129606 : Forces 14 118 13 [3,1,0,8,12,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step158934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158936⟩, step158937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158938 : Forces 14 118 14 [3,1,0,8,0,10,11,6,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158939 : Forces 14 118 14 [3,1,13,8,0,10,11,6,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158940 : Forces 14 118 14 [3,1,0,8,13,10,11,6,12,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step158941 : Forces 14 118 14 [3,1,0,8,0,10,11,6,12,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step129607 : Forces 14 118 13 [3,1,0,8,0,10,11,6,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step158938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158939⟩, True.intro⟩, step158940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129608 : Forces 14 118 13 [3,1,0,8,0,10,11,6,0,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step81473 : Forces 14 118 12 [3,1,0,8,0,10,11,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step129604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129605⟩, True.intro⟩, step129606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129607⟩, step129608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129609 : Forces 14 118 13 [3,1,0,8,0,10,0,6,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129610 : Forces 14 118 13 [3,1,12,8,0,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158942 : Forces 14 118 14 [3,1,0,8,12,10,0,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step158943 : Forces 14 118 14 [3,1,13,8,12,10,0,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158944 : Forces 14 118 14 [3,1,0,8,12,10,13,6,11,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step158945 : Forces 14 118 14 [3,1,0,8,12,10,0,6,11,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step129611 : Forces 14 118 13 [3,1,0,8,12,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step158942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158944⟩, True.intro⟩, True.intro⟩, step158945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158946 : Forces 14 118 14 [3,1,0,8,0,10,12,6,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158947 : Forces 14 118 14 [3,1,13,8,0,10,12,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180355 : Forces 14 118 16 [3,1,0,8,13,10,12,6,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180356 : Forces 14 118 16 [3,1,15,8,13,10,12,6,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180357 : Forces 14 118 16 [3,1,0,8,13,10,12,6,11,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step172790 : Forces 14 118 15 [3,1,0,8,13,10,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step180355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158948 : Forces 14 118 14 [3,1,0,8,13,10,12,6,11,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172790
  decide +kernel

theorem step158949 : Forces 14 118 14 [3,1,0,8,0,10,12,6,11,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step129612 : Forces 14 118 13 [3,1,0,8,0,10,12,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step158946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158947⟩, True.intro⟩, step158948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129613 : Forces 14 118 13 [3,1,0,8,0,10,0,6,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81474 : Forces 14 118 12 [3,1,0,8,0,10,0,6,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step129609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129610⟩, True.intro⟩, step129611⟩, True.intro⟩, step129612⟩, True.intro⟩, True.intro⟩, step129613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81475 : Forces 14 118 12 [3,1,0,8,0,10,0,6,0,11,9,5,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941524e622414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2),(833,p 0x12948739c294a)] ?_
  decide +kernel

theorem step42635 : Forces 14 118 11 [3,1,0,8,0,10,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step81470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81471⟩, True.intro⟩, step81472⟩, True.intro⟩, step81473⟩, True.intro⟩, step81474⟩, step81475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42636 : Forces 14 118 11 [3,1,0,8,0,0,10,6,0,0,9,5,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step42637 : Forces 14 118 11 [3,1,0,8,0,0,0,6,10,0,9,5,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step42638 : Forces 14 118 11 [3,1,0,8,0,0,0,6,0,10,9,5,2] [] Required := by
  refine priced 9996 [(370,p 0x1b35282a8a239482c518828c2),(1111,p 0x1529282689e314824418820c2)] ?_
  decide +kernel

theorem step22558 : Forces 14 118 10 [3,1,0,8,0,0,0,6,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step42632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42633⟩, True.intro⟩, step42634⟩, step42635⟩, step42636⟩, True.intro⟩, step42637⟩, step42638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22559 : Forces 14 118 10 [3,1,0,0,8,0,0,6,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step22560 : Forces 14 118 10 [3,1,9,0,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 9997 [(98,p 0xdb6d96941544831468c41862082902),(98,p 0xdb6d96941544831468a41852082902),(98,p 0xdb6d96941344831468a41852082902),(784,p 0xdb6a94941344831468a41852082902),(98,p 0xdaa99294113463142108),(2059,p 0x5d525291e318c)] ?_
  decide +kernel

theorem step42639 : Forces 14 118 11 [3,1,0,9,8,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step42640 : Forces 14 118 11 [3,1,10,9,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step42641 : Forces 14 118 11 [3,1,0,9,8,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6db6cc4a0a92730939441c834618830c2),(555,p 0x36daa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step81476 : Forces 14 118 12 [3,1,0,9,8,0,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step81477 : Forces 14 118 12 [3,1,11,9,8,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step81478 : Forces 14 118 12 [3,1,0,9,8,11,10,6,0,0,0,5,2] [] Required := by
  refine priced 9998 [(139,p 0xdb6d96940a49c4a4c34618830c2),(694,p 0xdb6d96940a49c4a4c34518828c2),(139,p 0xdb6a94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step81479 : Forces 14 118 12 [3,1,0,9,8,0,10,6,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step81480 : Forces 14 118 12 [3,1,0,9,8,0,10,6,0,11,0,5,2] [] Required := by
  refine priced 10001 [(625,p 0x366ad46cb4a0524e4c831441882c518828c2),(208,p 0x366ad45ca4a04a4e44831439882c518828c2),(104,p 0x366ad45ca4a04a4e44831439882c518820c2),(209,p 0x366ad45ca4a04a4e44731431882c518820c2)] ?_
  decide +kernel

theorem step81481 : Forces 14 118 12 [3,1,0,9,8,0,10,6,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step42642 : Forces 14 118 11 [3,1,0,9,8,0,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81477⟩, True.intro⟩, True.intro⟩, step81478⟩, True.intro⟩, True.intro⟩, step81479⟩, step81480⟩, step81481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42643 : Forces 14 118 11 [3,1,0,9,8,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0x6db35491aa4154c9314418834618830c2),(85,p 0x6db354916a4154c831439882c518828c2),(342,p 0x6db2d4914a41344731431882c518828c2),(598,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step42644 : Forces 14 118 11 [3,1,0,9,8,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 9998 [(301,p 0x6cd5a8d9a94154c8314418834618828c2),(181,p 0x6cd5a8d9694154c831441882c518828c2),(120,p 0x6cd5a8d96941544831439882c518828c2),(121,p 0x6cd5a8b94941344831439882c518828c2),(241,p 0x6cd5a8b94941344831439882c518820c2),(120,p 0x6cd5a8b94941344731431882c518820c2)] ?_
  decide +kernel

theorem step42645 : Forces 14 118 11 [3,1,0,9,8,0,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step22561 : Forces 14 118 10 [3,1,0,9,8,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42640⟩, True.intro⟩, True.intro⟩, step42641⟩, step42642⟩, True.intro⟩, step42643⟩, step42644⟩, step42645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42646 : Forces 14 118 11 [3,1,0,0,8,9,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step42647 : Forces 14 118 11 [3,1,10,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2ea92948739c2108)] ?_
  decide +kernel

theorem step42648 : Forces 14 118 11 [3,1,0,10,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6db6cc4a0a92730939441c834618830c2),(555,p 0x36daa52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step81482 : Forces 14 118 12 [3,1,0,0,8,9,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step81483 : Forces 14 118 12 [3,1,11,0,8,9,10,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(909,p 0x1b6d5292814938949868a41852082902),(1364,p 0x6d54c94a02108),(454,p 0x5d54c94a02108)] ?_
  decide +kernel

theorem step81484 : Forces 14 118 12 [3,1,0,11,8,9,10,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step81485 : Forces 14 118 12 [3,1,0,0,8,9,10,6,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step129614 : Forces 14 118 13 [3,1,0,0,8,9,10,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129615 : Forces 14 118 13 [3,1,12,0,8,9,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step129616 : Forces 14 118 13 [3,1,0,12,8,9,10,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(286,p 0x6cd5a8d96940a49c524c2c518828c2),(285,p 0x6cd5a8b94940a49c4a4c2c518820c2),(858,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129617 : Forces 14 118 13 [3,1,0,0,8,9,10,6,12,11,0,5,2] [] Required := by
  refine priced 10000 [(625,p 0x366ad435691ab41134618830c2),(625,p 0xd96b50b1c318818c2),(312,p 0xe18c4)] ?_
  decide +kernel

theorem step129618 : Forces 14 118 13 [3,1,0,0,8,9,10,6,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81486 : Forces 14 118 12 [3,1,0,0,8,9,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step129614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129615⟩, step129616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129617⟩, True.intro⟩, step129618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81487 : Forces 14 118 12 [3,1,0,0,8,9,10,6,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step42649 : Forces 14 118 11 [3,1,0,0,8,9,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81483⟩, step81484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81485⟩, step81486⟩, step81487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42650 : Forces 14 118 11 [3,1,0,0,8,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step81488 : Forces 14 118 12 [3,1,0,0,8,9,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step158950 : Forces 14 118 14 [3,1,11,0,8,9,0,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158951 : Forces 14 118 14 [3,1,11,13,8,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step172791 : Forces 14 118 15 [3,1,11,0,8,9,13,6,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172792 : Forces 14 118 15 [3,1,11,14,8,9,13,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step172793 : Forces 14 118 15 [3,1,11,0,8,9,13,6,14,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step172794 : Forces 14 118 15 [3,1,11,0,8,9,13,6,0,10,14,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step158952 : Forces 14 118 14 [3,1,11,0,8,9,13,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step172791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172793⟩, True.intro⟩, step172794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172795 : Forces 14 118 15 [3,1,11,0,8,9,0,6,13,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step172796 : Forces 14 118 15 [3,1,11,14,8,9,0,6,13,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step172797 : Forces 14 118 15 [3,1,11,0,8,9,14,6,13,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step172798 : Forces 14 118 15 [3,1,11,0,8,9,0,6,13,10,14,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step158953 : Forces 14 118 14 [3,1,11,0,8,9,0,6,13,10,0,5,2] [] Required := by
  refine splitGap ?_ step172795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172796⟩, True.intro⟩, True.intro⟩, step172797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172799 : Forces 14 118 15 [3,1,11,0,8,9,0,6,0,10,13,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step172800 : Forces 14 118 15 [3,1,11,14,8,9,0,6,0,10,13,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c8),(2,p 0x2a52504c839839ca),(2,p 0x1325282239cc)] ?_
  decide +kernel

theorem step172801 : Forces 14 118 15 [3,1,11,0,8,9,14,6,0,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step172802 : Forces 14 118 15 [3,1,11,0,8,9,0,6,14,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step158954 : Forces 14 118 14 [3,1,11,0,8,9,0,6,0,10,13,5,2] [] Required := by
  refine splitGap ?_ step172799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172800⟩, True.intro⟩, True.intro⟩, step172801⟩, True.intro⟩, step172802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129619 : Forces 14 118 13 [3,1,11,0,8,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step158950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158951⟩, True.intro⟩, True.intro⟩, step158952⟩, True.intro⟩, step158953⟩, True.intro⟩, step158954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81489 : Forces 14 118 12 [3,1,11,0,8,9,0,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step129619
  decide +kernel

theorem step81490 : Forces 14 118 12 [3,1,0,11,8,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0x366ad46cd4a0a94730939441c834618830c2),(209,p 0x366ad46cd4a0a92730839441c834618830c2),(833,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step81491 : Forces 14 118 12 [3,1,0,0,8,9,11,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step81492 : Forces 14 118 12 [3,1,0,0,8,9,0,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step129620 : Forces 14 118 13 [3,1,0,0,8,9,0,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step129621 : Forces 14 118 13 [3,1,12,0,8,9,0,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step129622 : Forces 14 118 13 [3,1,0,12,8,9,0,6,0,10,11,5,2] [] Required := by
  refine priced 10006 [(455,p 0x6cd4a0a92730939441c834618830c2),(909,p 0x2a525044839839ca24418818c2)] ?_
  decide +kernel

theorem step129623 : Forces 14 118 13 [3,1,0,0,8,9,12,6,0,10,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step129624 : Forces 14 118 13 [3,1,0,0,8,9,0,6,12,10,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step81493 : Forces 14 118 12 [3,1,0,0,8,9,0,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step129620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129621⟩, step129622⟩, True.intro⟩, True.intro⟩, step129623⟩, True.intro⟩, step129624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42651 : Forces 14 118 11 [3,1,0,0,8,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step81488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81489⟩, step81490⟩, True.intro⟩, True.intro⟩, step81491⟩, True.intro⟩, step81492⟩, True.intro⟩, step81493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42652 : Forces 14 118 11 [3,1,0,0,8,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step22562 : Forces 14 118 10 [3,1,0,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42647⟩, step42648⟩, True.intro⟩, True.intro⟩, step42649⟩, True.intro⟩, step42650⟩, step42651⟩, step42652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42653 : Forces 14 118 11 [3,1,0,0,8,0,9,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step42654 : Forces 14 118 11 [3,1,10,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6db5ca4a0524e4c831468a41852082902),(527,p 0x6db54a4a04a4e44831468a41852082902),(526,p 0x36aa64a503c63142108),(526,p 0x175494a4318c),(1053,p 0xbaa4a52),(526,p 0x2a4a52)] ?_
  decide +kernel

theorem step81494 : Forces 14 118 12 [3,1,0,10,8,0,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step81495 : Forces 14 118 12 [3,1,11,10,8,0,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step81496 : Forces 14 118 12 [3,1,0,10,8,11,9,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xdb6d96940a49c4a4c34518828c2),(257,p 0xdb6a94940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step129625 : Forces 14 118 13 [3,1,0,10,8,0,9,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129626 : Forces 14 118 13 [3,1,12,10,8,0,9,6,11,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step129627 : Forces 14 118 13 [3,1,0,10,8,12,9,6,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step129628 : Forces 14 118 13 [3,1,0,10,8,0,9,6,11,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step129629 : Forces 14 118 13 [3,1,0,10,8,0,9,6,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step81497 : Forces 14 118 12 [3,1,0,10,8,0,9,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step129625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129626⟩, True.intro⟩, True.intro⟩, step129627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129628⟩, step129629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81498 : Forces 14 118 12 [3,1,0,10,8,0,9,6,0,11,0,5,2] [] Required := by
  refine priced 10001 [(625,p 0x366ad46cb4a0524e4c831441882c518828c2),(208,p 0x366ad45ca4a04a4e44831439882c518828c2),(104,p 0x366ad45ca4a04a4e44831439882c518820c2),(209,p 0x366ad45ca4a04a4e44731431882c518820c2)] ?_
  decide +kernel

theorem step81499 : Forces 14 118 12 [3,1,0,10,8,0,9,6,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step42655 : Forces 14 118 11 [3,1,0,10,8,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81495⟩, True.intro⟩, True.intro⟩, step81496⟩, True.intro⟩, True.intro⟩, step81497⟩, step81498⟩, step81499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81500 : Forces 14 118 12 [3,1,0,0,8,10,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step81501 : Forces 14 118 12 [3,1,11,0,8,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step81502 : Forces 14 118 12 [3,1,0,11,8,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step81503 : Forces 14 118 12 [3,1,0,0,8,10,9,6,11,0,0,5,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step129630 : Forces 14 118 13 [3,1,0,0,8,10,9,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129631 : Forces 14 118 13 [3,1,12,0,8,10,9,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8a94940949c68841842082102),(1428,p 0x5ad64c94a02108)] ?_
  decide +kernel

theorem step129632 : Forces 14 118 13 [3,1,0,12,8,10,9,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(286,p 0x6cd5a8d96940a49c524c2c518828c2),(285,p 0x6cd5a8b94940a49c4a4c2c518820c2),(858,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129633 : Forces 14 118 13 [3,1,0,0,8,10,9,6,12,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step129634 : Forces 14 118 13 [3,1,0,0,8,10,9,6,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81504 : Forces 14 118 12 [3,1,0,0,8,10,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step129630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129631⟩, step129632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129633⟩, True.intro⟩, step129634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81505 : Forces 14 118 12 [3,1,0,0,8,10,9,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step42656 : Forces 14 118 11 [3,1,0,0,8,10,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step81500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81501⟩, step81502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81503⟩, step81504⟩, step81505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81506 : Forces 14 118 12 [3,1,0,0,8,0,9,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step81507 : Forces 14 118 12 [3,1,11,0,8,0,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step129635 : Forces 14 118 13 [3,1,0,11,8,0,9,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129636 : Forces 14 118 13 [3,1,12,11,8,0,9,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step129637 : Forces 14 118 13 [3,1,0,11,8,12,9,6,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step129638 : Forces 14 118 13 [3,1,0,11,8,0,9,6,10,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step129639 : Forces 14 118 13 [3,1,0,11,8,0,9,6,10,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step81508 : Forces 14 118 12 [3,1,0,11,8,0,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step129635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129636⟩, True.intro⟩, True.intro⟩, step129637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129638⟩, step129639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81509 : Forces 14 118 12 [3,1,0,0,8,11,9,6,10,0,0,5,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step81510 : Forces 14 118 12 [3,1,0,0,8,0,9,6,10,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81511 : Forces 14 118 12 [3,1,0,0,8,0,9,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step42657 : Forces 14 118 11 [3,1,0,0,8,0,9,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step81506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81507⟩, step81508⟩, True.intro⟩, step81509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81510⟩, step81511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81512 : Forces 14 118 12 [3,1,0,0,8,0,9,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step81513 : Forces 14 118 12 [3,1,11,0,8,0,9,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step81514 : Forces 14 118 12 [3,1,0,11,8,0,9,6,0,10,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2)] ?_
  decide +kernel

theorem step129640 : Forces 14 118 13 [3,1,0,0,8,11,9,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step172803 : Forces 14 118 15 [3,1,12,0,8,11,9,6,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172804 : Forces 14 118 15 [3,1,12,14,8,11,9,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step172805 : Forces 14 118 15 [3,1,12,0,8,11,9,6,14,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step172806 : Forces 14 118 15 [3,1,12,0,8,11,9,6,0,10,14,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step158955 : Forces 14 118 14 [3,1,12,0,8,11,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step172803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172805⟩, True.intro⟩, step172806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129641 : Forces 14 118 13 [3,1,12,0,8,11,9,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step158955
  decide +kernel

theorem step129642 : Forces 14 118 13 [3,1,0,12,8,11,9,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step129643 : Forces 14 118 13 [3,1,0,0,8,11,9,6,12,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step129644 : Forces 14 118 13 [3,1,0,0,8,11,9,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step81515 : Forces 14 118 12 [3,1,0,0,8,11,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step129640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129641⟩, step129642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129643⟩, True.intro⟩, step129644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81516 : Forces 14 118 12 [3,1,0,0,8,0,9,6,11,10,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step129645 : Forces 14 118 13 [3,1,0,0,8,0,9,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step129646 : Forces 14 118 13 [3,1,12,0,8,0,9,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step158956 : Forces 14 118 14 [3,1,0,12,8,0,9,6,0,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step158957 : Forces 14 118 14 [3,1,13,12,8,0,9,6,0,10,11,5,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step158958 : Forces 14 118 14 [3,1,0,12,8,13,9,6,0,10,11,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step158959 : Forces 14 118 14 [3,1,0,12,8,0,9,6,13,10,11,5,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step129647 : Forces 14 118 13 [3,1,0,12,8,0,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step158956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158957⟩, True.intro⟩, True.intro⟩, step158958⟩, True.intro⟩, True.intro⟩, step158959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129648 : Forces 14 118 13 [3,1,0,0,8,12,9,6,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step129649 : Forces 14 118 13 [3,1,0,0,8,0,9,6,12,10,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step81517 : Forces 14 118 12 [3,1,0,0,8,0,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step129645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129646⟩, step129647⟩, True.intro⟩, step129648⟩, True.intro⟩, True.intro⟩, step129649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42658 : Forces 14 118 11 [3,1,0,0,8,0,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step81512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81513⟩, step81514⟩, True.intro⟩, step81515⟩, True.intro⟩, True.intro⟩, step81516⟩, True.intro⟩, step81517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42659 : Forces 14 118 11 [3,1,0,0,8,0,9,6,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step22563 : Forces 14 118 10 [3,1,0,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42654⟩, step42655⟩, True.intro⟩, step42656⟩, True.intro⟩, True.intro⟩, step42657⟩, step42658⟩, step42659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42660 : Forces 14 118 11 [3,1,0,0,8,0,0,6,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step42661 : Forces 14 118 11 [3,1,10,0,8,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step42662 : Forces 14 118 11 [3,1,0,10,8,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 10002 [(426,p 0x6db35491aa4154c9314418834618830c2),(283,p 0x6db354916a4154c831439882c518828c2),(142,p 0x6db2d4914a4134c831431882c518828c2),(355,p 0x1b294a22318c1c318818c2)] ?_
  decide +kernel

theorem step42663 : Forces 14 118 11 [3,1,0,0,8,10,0,6,9,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step81518 : Forces 14 118 12 [3,1,0,0,8,0,10,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step81519 : Forces 14 118 12 [3,1,11,0,8,0,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step129650 : Forces 14 118 13 [3,1,0,11,8,0,10,6,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129651 : Forces 14 118 13 [3,1,12,11,8,0,10,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step129652 : Forces 14 118 13 [3,1,0,11,8,12,10,6,9,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x36d9aa48b520528e34618828c2)] ?_
  decide +kernel

theorem step129653 : Forces 14 118 13 [3,1,0,11,8,0,10,6,9,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step129654 : Forces 14 118 13 [3,1,0,11,8,0,10,6,9,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step81520 : Forces 14 118 12 [3,1,0,11,8,0,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129651⟩, True.intro⟩, True.intro⟩, step129652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129653⟩, step129654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81521 : Forces 14 118 12 [3,1,0,0,8,11,10,6,9,0,0,5,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step81522 : Forces 14 118 12 [3,1,0,0,8,0,10,6,9,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81523 : Forces 14 118 12 [3,1,0,0,8,0,10,6,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step42664 : Forces 14 118 11 [3,1,0,0,8,0,10,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step81518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81519⟩, step81520⟩, True.intro⟩, step81521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81522⟩, step81523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42665 : Forces 14 118 11 [3,1,0,0,8,0,0,6,9,10,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x6cd5a86ad235682aa92628f34618830c2),(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a992628d2c518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step42666 : Forces 14 118 11 [3,1,0,0,8,0,0,6,9,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step22564 : Forces 14 118 10 [3,1,0,0,8,0,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step42660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42661⟩, step42662⟩, True.intro⟩, step42663⟩, step42664⟩, True.intro⟩, True.intro⟩, step42665⟩, step42666⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
