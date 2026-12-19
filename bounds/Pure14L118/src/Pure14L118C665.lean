import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18934 : Forces 14 118 10 [1,4,0,0,0,0,0,3,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb65a5055344f34518828c2),(2,p 0xdaa52504d13cd24418820c2),(2,p 0xaa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step18935 : Forces 14 118 10 [1,4,9,0,0,0,0,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step35740 : Forces 14 118 11 [1,4,0,9,0,0,0,3,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step35741 : Forces 14 118 11 [1,4,10,9,0,0,0,3,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step67923 : Forces 14 118 12 [1,4,0,9,10,0,0,3,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67924 : Forces 14 118 12 [1,4,11,9,10,0,0,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step114421 : Forces 14 118 13 [1,4,0,9,10,11,0,3,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114422 : Forces 14 118 13 [1,4,12,9,10,11,0,3,0,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step114423 : Forces 14 118 13 [1,4,0,9,10,11,12,3,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114424 : Forces 14 118 13 [1,4,0,9,10,11,0,3,12,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114425 : Forces 14 118 13 [1,4,0,9,10,11,0,3,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step67925 : Forces 14 118 12 [1,4,0,9,10,11,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step114421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114423⟩, True.intro⟩, step114424⟩, step114425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114426 : Forces 14 118 13 [1,4,0,9,10,0,11,3,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114427 : Forces 14 118 13 [1,4,12,9,10,0,11,3,0,0,7,6,2] [] Required := by
  refine priced 10000 [(517,p 0x36d96940a49c99062873103186),(62,p 0x1b5ca4a04a4e4483143988),(445,p 0x1b5ca4a04a4e4473143188),(27,p 0x1b5c94a04a4e3c73143188),(10,p 0xca64a503c63143188),(99,p 0x5d325281e318a),(275,p 0x55325281e318a),(89,p 0x55325281a318a),(10,p 0x5494a4318c),(179,p 0x94a4318c)] ?_
  decide +kernel

theorem step183405 : Forces 14 118 17 [1,4,0,9,10,12,11,3,0,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step183406 : Forces 14 118 17 [1,4,16,9,10,12,11,3,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b54a4a04a4e),(1428,p 0xaa64a50)] ?_
  decide +kernel

theorem step183407 : Forces 14 118 17 [1,4,0,9,10,12,11,3,16,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step183408 : Forces 14 118 17 [1,4,0,9,10,12,11,3,0,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step177809 : Forces 14 118 16 [1,4,0,9,10,12,11,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step183405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183407⟩, step183408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168587 : Forces 14 118 15 [1,4,0,9,10,12,11,3,0,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177809
  decide +kernel

theorem step151044 : Forces 14 118 14 [1,4,0,9,10,12,11,3,0,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step168587
  decide +kernel

theorem step114428 : Forces 14 118 13 [1,4,0,9,10,12,11,3,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151044
  decide +kernel

theorem step114429 : Forces 14 118 13 [1,4,0,9,10,0,11,3,12,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114430 : Forces 14 118 13 [1,4,0,9,10,0,11,3,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step67926 : Forces 14 118 12 [1,4,0,9,10,0,11,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step114426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114427⟩, True.intro⟩, True.intro⟩, step114428⟩, True.intro⟩, True.intro⟩, step114429⟩, step114430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114431 : Forces 14 118 13 [1,4,0,9,10,0,0,3,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step114432 : Forces 14 118 13 [1,4,12,9,10,0,0,3,11,0,7,6,2] [] Required := by
  refine priced 10000 [(517,p 0x366a922d482a99062873103186),(62,p 0x1b2d4914a4134483143988),(445,p 0x1b2d4914a4134473143188),(27,p 0xd96a4933c73143188),(10,p 0x18a5113c63143188),(99,p 0xb52889e318a),(275,p 0xa52889e318a),(89,p 0xa52889a318a),(10,p 0x294a22318c),(179,p 0x1e318c)] ?_
  decide +kernel

theorem step114433 : Forces 14 118 13 [1,4,0,9,10,12,0,3,11,0,7,6,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(357,p 0xa52841ce1c318818c2),(358,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step114434 : Forces 14 118 13 [1,4,0,9,10,0,12,3,11,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114435 : Forces 14 118 13 [1,4,0,9,10,0,0,3,11,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step67927 : Forces 14 118 12 [1,4,0,9,10,0,0,3,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step114431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114432⟩, True.intro⟩, True.intro⟩, step114433⟩, step114434⟩, True.intro⟩, True.intro⟩, step114435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114436 : Forces 14 118 13 [1,4,0,9,10,0,0,3,0,11,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step114437 : Forces 14 118 13 [1,4,12,9,10,0,0,3,0,11,7,6,2] [] Required := by
  refine collision 0 4 9 13 26 ?_
  decide +kernel

theorem step168588 : Forces 14 118 15 [1,4,0,9,10,12,0,3,0,11,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step168589 : Forces 14 118 15 [1,4,14,9,10,12,0,3,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step168590 : Forces 14 118 15 [1,4,0,9,10,12,14,3,0,11,7,6,2] [] Required := by
  refine collision 5 7 9 13 26 ?_
  decide +kernel

theorem step168591 : Forces 14 118 15 [1,4,0,9,10,12,0,3,14,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step151045 : Forces 14 118 14 [1,4,0,9,10,12,0,3,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step168588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168590⟩, True.intro⟩, step168591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114438 : Forces 14 118 13 [1,4,0,9,10,12,0,3,0,11,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151045
  decide +kernel

theorem step114439 : Forces 14 118 13 [1,4,0,9,10,0,12,3,0,11,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114440 : Forces 14 118 13 [1,4,0,9,10,0,0,3,12,11,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step67928 : Forces 14 118 12 [1,4,0,9,10,0,0,3,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step114436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114437⟩, True.intro⟩, True.intro⟩, step114438⟩, step114439⟩, True.intro⟩, step114440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35742 : Forces 14 118 11 [1,4,0,9,10,0,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step67923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67924⟩, True.intro⟩, True.intro⟩, step67925⟩, step67926⟩, True.intro⟩, step67927⟩, step67928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67929 : Forces 14 118 12 [1,4,0,9,0,10,0,3,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step67930 : Forces 14 118 12 [1,4,11,9,0,10,0,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step114441 : Forces 14 118 13 [1,4,0,9,11,10,0,3,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114442 : Forces 14 118 13 [1,4,12,9,11,10,0,3,0,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step114443 : Forces 14 118 13 [1,4,0,9,11,10,12,3,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114444 : Forces 14 118 13 [1,4,0,9,11,10,0,3,12,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step168592 : Forces 14 118 15 [1,4,0,9,11,10,0,3,0,12,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step168593 : Forces 14 118 15 [1,4,14,9,11,10,0,3,0,12,7,6,2] [] Required := by
  refine collision 1 4 9 13 27 ?_
  decide +kernel

theorem step168594 : Forces 14 118 15 [1,4,0,9,11,10,14,3,0,12,7,6,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step168595 : Forces 14 118 15 [1,4,0,9,11,10,0,3,14,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step151046 : Forces 14 118 14 [1,4,0,9,11,10,0,3,0,12,7,6,2] [] Required := by
  refine splitGap ?_ step168592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168594⟩, True.intro⟩, step168595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114445 : Forces 14 118 13 [1,4,0,9,11,10,0,3,0,12,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151046
  decide +kernel

theorem step67931 : Forces 14 118 12 [1,4,0,9,11,10,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step114441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114443⟩, True.intro⟩, step114444⟩, step114445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114446 : Forces 14 118 13 [1,4,0,9,0,10,11,3,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step114447 : Forces 14 118 13 [1,4,12,9,0,10,11,3,0,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step114448 : Forces 14 118 13 [1,4,0,9,12,10,11,3,0,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step114449 : Forces 14 118 13 [1,4,0,9,0,10,11,3,12,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114450 : Forces 14 118 13 [1,4,0,9,0,10,11,3,0,12,7,6,2] [] Required := by
  refine priced 10000 [(217,p 0x6cd4a05a4e292626414834518828c2),(1305,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step67932 : Forces 14 118 12 [1,4,0,9,0,10,11,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step114446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114447⟩, True.intro⟩, step114448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114449⟩, step114450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114451 : Forces 14 118 13 [1,4,0,9,0,10,0,3,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114452 : Forces 14 118 13 [1,4,12,9,0,10,0,3,11,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x365a9229482641cc3462902946),(2,p 0x5294447398314a),(2,p 0xa528294a)] ?_
  decide +kernel

theorem step183409 : Forces 14 118 17 [1,4,0,9,12,10,0,3,11,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step183410 : Forces 14 118 17 [1,4,16,9,12,10,0,3,11,0,7,6,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step185747 : Forces 14 118 18 [1,4,0,9,12,10,16,3,11,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185748 : Forces 14 118 18 [1,4,17,9,12,10,16,3,11,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step185749 : Forces 14 118 18 [1,4,0,9,12,10,16,3,11,17,7,6,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step183411 : Forces 14 118 17 [1,4,0,9,12,10,16,3,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step185747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183412 : Forces 14 118 17 [1,4,0,9,12,10,0,3,11,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step177810 : Forces 14 118 16 [1,4,0,9,12,10,0,3,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step183409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183411⟩, True.intro⟩, True.intro⟩, step183412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168596 : Forces 14 118 15 [1,4,0,9,12,10,0,3,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177810
  decide +kernel

theorem step151047 : Forces 14 118 14 [1,4,0,9,12,10,0,3,11,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step168596
  decide +kernel

theorem step114453 : Forces 14 118 13 [1,4,0,9,12,10,0,3,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151047
  decide +kernel

theorem step114454 : Forces 14 118 13 [1,4,0,9,0,10,12,3,11,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114455 : Forces 14 118 13 [1,4,0,9,0,10,0,3,11,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67933 : Forces 14 118 12 [1,4,0,9,0,10,0,3,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step114451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114452⟩, True.intro⟩, step114453⟩, True.intro⟩, step114454⟩, True.intro⟩, True.intro⟩, step114455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67934 : Forces 14 118 12 [1,4,0,9,0,10,0,3,0,11,7,6,2] [] Required := by
  refine priced 50 [(2,p 0xd9a941524e622414834518828c2),(4,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step35743 : Forces 14 118 11 [1,4,0,9,0,10,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step67929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67930⟩, True.intro⟩, step67931⟩, True.intro⟩, step67932⟩, True.intro⟩, step67933⟩, step67934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35744 : Forces 14 118 11 [1,4,0,9,0,0,10,3,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step35745 : Forces 14 118 11 [1,4,0,9,0,0,0,3,10,0,7,6,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step35746 : Forces 14 118 11 [1,4,0,9,0,0,0,3,0,10,7,6,2] [] Required := by
  refine priced 9996 [(370,p 0x1b35282a9a241482c518828c2),(741,p 0x1529282689e314824418820c2),(370,p 0x1529282289a314824418820c2)] ?_
  decide +kernel

theorem step18936 : Forces 14 118 10 [1,4,0,9,0,0,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35741⟩, True.intro⟩, step35742⟩, step35743⟩, step35744⟩, True.intro⟩, step35745⟩, step35746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35747 : Forces 14 118 11 [1,4,0,0,9,0,0,3,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step35748 : Forces 14 118 11 [1,4,10,0,9,0,0,3,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step67935 : Forces 14 118 12 [1,4,0,10,9,0,0,3,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67936 : Forces 14 118 12 [1,4,11,10,9,0,0,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step114456 : Forces 14 118 13 [1,4,0,10,9,11,0,3,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114457 : Forces 14 118 13 [1,4,12,10,9,11,0,3,0,0,7,6,2] [] Required := by
  refine priced 10000 [(517,p 0x1b6cb4a0a92730839439c8),(62,p 0x1b5ca4a0990730839439c8),(445,p 0xdae52504c839839ca),(27,p 0xdae4a504c739839ca),(10,p 0x65325282239cc),(99,p 0x5d325282239cc),(275,p 0x55325282239cc),(89,p 0x154c94a041ce),(10,p 0x5494a441ce),(179,p 0x94a439ce)] ?_
  decide +kernel

theorem step114458 : Forces 14 118 13 [1,4,0,10,9,11,12,3,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114459 : Forces 14 118 13 [1,4,0,10,9,11,0,3,12,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114460 : Forces 14 118 13 [1,4,0,10,9,11,0,3,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step67937 : Forces 14 118 12 [1,4,0,10,9,11,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step114456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114458⟩, True.intro⟩, step114459⟩, step114460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114461 : Forces 14 118 13 [1,4,0,10,9,0,11,3,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114462 : Forces 14 118 13 [1,4,12,10,9,0,11,3,0,0,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b54a4a04a4e4473143188)] ?_
  decide +kernel

theorem step183413 : Forces 14 118 17 [1,4,0,10,9,12,11,3,0,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step183414 : Forces 14 118 17 [1,4,16,10,9,12,11,3,0,0,7,6,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step183415 : Forces 14 118 17 [1,4,0,10,9,12,11,3,16,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step183416 : Forces 14 118 17 [1,4,0,10,9,12,11,3,0,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step177811 : Forces 14 118 16 [1,4,0,10,9,12,11,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step183413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183415⟩, step183416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168597 : Forces 14 118 15 [1,4,0,10,9,12,11,3,0,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177811
  decide +kernel

theorem step151048 : Forces 14 118 14 [1,4,0,10,9,12,11,3,0,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step168597
  decide +kernel

theorem step114463 : Forces 14 118 13 [1,4,0,10,9,12,11,3,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151048
  decide +kernel

theorem step114464 : Forces 14 118 13 [1,4,0,10,9,0,11,3,12,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114465 : Forces 14 118 13 [1,4,0,10,9,0,11,3,0,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step67938 : Forces 14 118 12 [1,4,0,10,9,0,11,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step114461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114462⟩, True.intro⟩, True.intro⟩, step114463⟩, True.intro⟩, True.intro⟩, step114464⟩, step114465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67939 : Forces 14 118 12 [1,4,0,10,9,0,0,3,11,0,7,6,2] [] Required := by
  refine priced 10004 [(222,p 0x1b35491aa4174c9314418834618830c2),(111,p 0x1b35491aa4174c9314418834518828c2),(223,p 0x1b35491aa4154c9314418834518828c2),(111,p 0x1b35491aa4154c831431882c518828c2),(1000,p 0xa52889a318a1c318818c2)] ?_
  decide +kernel

theorem step114466 : Forces 14 118 13 [1,4,0,10,9,0,0,3,0,11,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step114467 : Forces 14 118 13 [1,4,12,10,9,0,0,3,0,11,7,6,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step168598 : Forces 14 118 15 [1,4,0,10,9,12,0,3,0,11,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step168599 : Forces 14 118 15 [1,4,14,10,9,12,0,3,0,11,7,6,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step168600 : Forces 14 118 15 [1,4,0,10,9,12,14,3,0,11,7,6,2] [] Required := by
  refine collision 5 7 9 13 26 ?_
  decide +kernel

theorem step168601 : Forces 14 118 15 [1,4,0,10,9,12,0,3,14,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step151049 : Forces 14 118 14 [1,4,0,10,9,12,0,3,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step168598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168600⟩, True.intro⟩, step168601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114468 : Forces 14 118 13 [1,4,0,10,9,12,0,3,0,11,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151049
  decide +kernel

theorem step114469 : Forces 14 118 13 [1,4,0,10,9,0,12,3,0,11,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114470 : Forces 14 118 13 [1,4,0,10,9,0,0,3,12,11,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step67940 : Forces 14 118 12 [1,4,0,10,9,0,0,3,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step114466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114467⟩, True.intro⟩, True.intro⟩, step114468⟩, step114469⟩, True.intro⟩, step114470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35749 : Forces 14 118 11 [1,4,0,10,9,0,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step67935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67936⟩, True.intro⟩, True.intro⟩, step67937⟩, step67938⟩, True.intro⟩, step67939⟩, step67940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67941 : Forces 14 118 12 [1,4,0,0,9,10,0,3,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step67942 : Forces 14 118 12 [1,4,11,0,9,10,0,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step114471 : Forces 14 118 13 [1,4,0,11,9,10,0,3,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114472 : Forces 14 118 13 [1,4,12,11,9,10,0,3,0,0,7,6,2] [] Required := by
  refine priced 9999 [(593,p 0x1b6cb4a0992730839439c8),(85,p 0xdae5a504c939839ca),(169,p 0xdae52504c939839ca),(170,p 0xdae4a504c839839ca),(593,p 0x5d325282239cc),(85,p 0x4c94a039ce)] ?_
  decide +kernel

theorem step114473 : Forces 14 118 13 [1,4,0,11,9,10,12,3,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114474 : Forces 14 118 13 [1,4,0,11,9,10,0,3,12,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114475 : Forces 14 118 13 [1,4,0,11,9,10,0,3,0,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step67943 : Forces 14 118 12 [1,4,0,11,9,10,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step114471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114473⟩, True.intro⟩, step114474⟩, step114475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67944 : Forces 14 118 12 [1,4,0,0,9,10,11,3,0,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x6d5292812938d24318818c2),(2,p 0x2e992940b1c318818c2),(1,p 0x55325281618c6)] ?_
  decide +kernel

theorem step67945 : Forces 14 118 12 [1,4,0,0,9,10,0,3,11,0,7,6,2] [] Required := by
  refine priced 10004 [(222,p 0x1b35491aa41724e612729134618830c2),(445,p 0x1b35491aa41524e612728f34518828c2),(889,p 0x294a10738b1c318818c2),(222,p 0x529420e71218c6)] ?_
  decide +kernel

theorem step67946 : Forces 14 118 12 [1,4,0,0,9,10,0,3,0,11,7,6,2] [] Required := by
  refine priced 9997 [(526,p 0xd9a941524e610728f34518828c2),(1579,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step35750 : Forces 14 118 11 [1,4,0,0,9,10,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step67941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67942⟩, step67943⟩, True.intro⟩, True.intro⟩, step67944⟩, True.intro⟩, step67945⟩, step67946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35751 : Forces 14 118 11 [1,4,0,0,9,0,10,3,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step35752 : Forces 14 118 11 [1,4,0,0,9,0,0,3,10,0,7,6,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step35753 : Forces 14 118 11 [1,4,0,0,9,0,0,3,0,10,7,6,2] [] Required := by
  refine priced 33 [(1,p 0x1b35282e99262912c518828c2),(2,p 0x1525282288c628b1c318818c2),(6,p 0x1325282268c628b1c318818c2),(2,p 0x63182108)] ?_
  decide +kernel

theorem step18937 : Forces 14 118 10 [1,4,0,0,9,0,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35748⟩, step35749⟩, True.intro⟩, step35750⟩, step35751⟩, True.intro⟩, step35752⟩, step35753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35754 : Forces 14 118 11 [1,4,0,0,0,9,0,3,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step35755 : Forces 14 118 11 [1,4,10,0,0,9,0,3,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step67947 : Forces 14 118 12 [1,4,0,10,0,9,0,3,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step67948 : Forces 14 118 12 [1,4,11,10,0,9,0,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step114476 : Forces 14 118 13 [1,4,0,10,11,9,0,3,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114477 : Forces 14 118 13 [1,4,12,10,11,9,0,3,0,0,7,6,2] [] Required := by
  refine priced 9999 [(593,p 0x1b6cb4a0992730839439c8),(85,p 0xdae5a504c939839ca),(169,p 0xdae52504c939839ca),(170,p 0xdae4a504c839839ca),(593,p 0x5d325282239cc),(85,p 0x4c94a039ce)] ?_
  decide +kernel

theorem step114478 : Forces 14 118 13 [1,4,0,10,11,9,12,3,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114479 : Forces 14 118 13 [1,4,0,10,11,9,0,3,12,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step168602 : Forces 14 118 15 [1,4,0,10,11,9,0,3,0,12,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step168603 : Forces 14 118 15 [1,4,14,10,11,9,0,3,0,12,7,6,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step183417 : Forces 14 118 17 [1,4,0,10,11,9,14,3,0,12,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step183418 : Forces 14 118 17 [1,4,16,10,11,9,14,3,0,12,7,6,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step183419 : Forces 14 118 17 [1,4,0,10,11,9,14,3,16,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step177812 : Forces 14 118 16 [1,4,0,10,11,9,14,3,0,12,7,6,2] [] Required := by
  refine splitGap ?_ step183417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168604 : Forces 14 118 15 [1,4,0,10,11,9,14,3,0,12,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177812
  decide +kernel

theorem step168605 : Forces 14 118 15 [1,4,0,10,11,9,0,3,14,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step151050 : Forces 14 118 14 [1,4,0,10,11,9,0,3,0,12,7,6,2] [] Required := by
  refine splitGap ?_ step168602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168604⟩, True.intro⟩, step168605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114480 : Forces 14 118 13 [1,4,0,10,11,9,0,3,0,12,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151050
  decide +kernel

theorem step67949 : Forces 14 118 12 [1,4,0,10,11,9,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step114476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114478⟩, True.intro⟩, step114479⟩, step114480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67950 : Forces 14 118 12 [1,4,0,10,0,9,11,3,0,0,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1b5cb4a04a4e252622314824418820c2),(1667,p 0x5d325281a29481c318818c2)] ?_
  decide +kernel

theorem step114481 : Forces 14 118 13 [1,4,0,10,0,9,0,3,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114482 : Forces 14 118 13 [1,4,12,10,0,9,0,3,11,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x365a9229482641cc3462902946),(2,p 0x5294447398314a),(2,p 0xa528294a)] ?_
  decide +kernel

theorem step183420 : Forces 14 118 17 [1,4,0,10,12,9,0,3,11,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step183421 : Forces 14 118 17 [1,4,16,10,12,9,0,3,11,0,7,6,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step185750 : Forces 14 118 18 [1,4,0,10,12,9,16,3,11,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185751 : Forces 14 118 18 [1,4,17,10,12,9,16,3,11,0,7,6,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step185752 : Forces 14 118 18 [1,4,0,10,12,9,16,3,11,17,7,6,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step183422 : Forces 14 118 17 [1,4,0,10,12,9,16,3,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step185750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183423 : Forces 14 118 17 [1,4,0,10,12,9,0,3,11,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step177813 : Forces 14 118 16 [1,4,0,10,12,9,0,3,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step183420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183422⟩, True.intro⟩, True.intro⟩, step183423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168606 : Forces 14 118 15 [1,4,0,10,12,9,0,3,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step177813
  decide +kernel

theorem step151051 : Forces 14 118 14 [1,4,0,10,12,9,0,3,11,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step168606
  decide +kernel

theorem step114483 : Forces 14 118 13 [1,4,0,10,12,9,0,3,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step151051
  decide +kernel

theorem step114484 : Forces 14 118 13 [1,4,0,10,0,9,12,3,11,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114485 : Forces 14 118 13 [1,4,0,10,0,9,0,3,11,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step67951 : Forces 14 118 12 [1,4,0,10,0,9,0,3,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step114481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114482⟩, True.intro⟩, step114483⟩, True.intro⟩, step114484⟩, True.intro⟩, True.intro⟩, step114485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67952 : Forces 14 118 12 [1,4,0,10,0,9,0,3,0,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step35756 : Forces 14 118 11 [1,4,0,10,0,9,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step67947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67948⟩, True.intro⟩, step67949⟩, True.intro⟩, step67950⟩, True.intro⟩, step67951⟩, step67952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67953 : Forces 14 118 12 [1,4,0,0,10,9,0,3,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step67954 : Forces 14 118 12 [1,4,11,0,10,9,0,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step114486 : Forces 14 118 13 [1,4,0,11,10,9,0,3,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114487 : Forces 14 118 13 [1,4,12,11,10,9,0,3,0,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x174c94a041ce)] ?_
  decide +kernel

theorem step114488 : Forces 14 118 13 [1,4,0,11,10,9,12,3,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114489 : Forces 14 118 13 [1,4,0,11,10,9,0,3,12,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step114490 : Forces 14 118 13 [1,4,0,11,10,9,0,3,0,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step67955 : Forces 14 118 12 [1,4,0,11,10,9,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step114486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114488⟩, True.intro⟩, step114489⟩, step114490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67956 : Forces 14 118 12 [1,4,0,0,10,9,11,3,0,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x6d5292812938d24318818c2),(2,p 0x2e992940b1c318818c2),(1,p 0x55325281618c6)] ?_
  decide +kernel

theorem step114491 : Forces 14 118 13 [1,4,0,0,10,9,0,3,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step114492 : Forces 14 118 13 [1,4,12,0,10,9,0,3,11,0,7,6,2] [] Required := by
  refine priced 5 [(1,p 0x5a944473982108),(1,p 0x16a50739c2108),(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step114493 : Forces 14 118 13 [1,4,0,12,10,9,0,3,11,0,7,6,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(357,p 0xa52841ce1c318818c2),(358,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step114494 : Forces 14 118 13 [1,4,0,0,10,9,12,3,11,0,7,6,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114495 : Forces 14 118 13 [1,4,0,0,10,9,0,3,11,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step67957 : Forces 14 118 12 [1,4,0,0,10,9,0,3,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step114491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114492⟩, step114493⟩, True.intro⟩, True.intro⟩, step114494⟩, True.intro⟩, True.intro⟩, step114495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67958 : Forces 14 118 12 [1,4,0,0,10,9,0,3,0,11,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a0890730d24318818c2)] ?_
  decide +kernel

theorem step35757 : Forces 14 118 11 [1,4,0,0,10,9,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step67953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67954⟩, step67955⟩, True.intro⟩, True.intro⟩, step67956⟩, True.intro⟩, step67957⟩, step67958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35758 : Forces 14 118 11 [1,4,0,0,0,9,10,3,0,0,7,6,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step35759 : Forces 14 118 11 [1,4,0,0,0,9,0,3,10,0,7,6,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step35760 : Forces 14 118 11 [1,4,0,0,0,9,0,3,0,10,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc34d24318818c2)] ?_
  decide +kernel

theorem step18938 : Forces 14 118 10 [1,4,0,0,0,9,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step35754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35755⟩, step35756⟩, step35757⟩, True.intro⟩, step35758⟩, True.intro⟩, step35759⟩, step35760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18939 : Forces 14 118 10 [1,4,0,0,0,0,9,3,0,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x1525291a59218c6)] ?_
  decide +kernel

theorem step18940 : Forces 14 118 10 [1,4,0,0,0,0,0,3,9,0,7,6,2] [] Required := by
  refine priced 9999 [(714,p 0x6cd5246a905534cf34518828c2),(715,p 0x529444d2c91c318818c2),(714,p 0x79a59218c6),(714,p 0x63182108)] ?_
  decide +kernel

theorem step18941 : Forces 14 118 10 [1,4,0,0,0,0,0,3,0,9,7,6,2] [] Required := by
  refine priced 7 [(1,p 0x2e5a504d144d2c418820c2)] ?_
  decide +kernel

theorem step9780 : Forces 14 118 9 [1,4,0,0,0,0,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step18934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18935⟩, step18936⟩, step18937⟩, step18938⟩, step18939⟩, True.intro⟩, step18940⟩, step18941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4126 : Forces 14 118 8 [1,4,0,0,0,0,0,3,0,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step9780
  decide +kernel

end Pure14L118
