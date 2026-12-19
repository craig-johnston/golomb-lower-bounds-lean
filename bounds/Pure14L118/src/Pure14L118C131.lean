import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25820 : Forces 14 118 11 [1,6,9,0,8,0,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step25821 : Forces 14 118 11 [1,6,9,10,8,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step47782 : Forces 14 118 12 [1,6,9,0,8,10,0,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step47783 : Forces 14 118 12 [1,6,9,11,8,10,0,4,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step47784 : Forces 14 118 12 [1,6,9,0,8,10,11,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step47785 : Forces 14 118 12 [1,6,9,0,8,10,0,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step86118 : Forces 14 118 13 [1,6,9,0,8,10,0,4,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86119 : Forces 14 118 13 [1,6,9,12,8,10,0,4,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step86120 : Forces 14 118 13 [1,6,9,0,8,10,12,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step86121 : Forces 14 118 13 [1,6,9,0,8,10,0,4,12,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86122 : Forces 14 118 13 [1,6,9,0,8,10,0,4,0,11,12,2,3] [] Required := by
  refine priced 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0x992940839c2108),(833,p 0x992940739c2108),(1667,p 0x12948739c2108)] ?_
  decide +kernel

theorem step47786 : Forces 14 118 12 [1,6,9,0,8,10,0,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step86118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86119⟩, True.intro⟩, True.intro⟩, step86120⟩, True.intro⟩, step86121⟩, True.intro⟩, step86122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47787 : Forces 14 118 12 [1,6,9,0,8,10,0,4,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25822 : Forces 14 118 11 [1,6,9,0,8,10,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47783⟩, True.intro⟩, True.intro⟩, step47784⟩, True.intro⟩, step47785⟩, step47786⟩, step47787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47788 : Forces 14 118 12 [1,6,9,0,8,0,10,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step47789 : Forces 14 118 12 [1,6,9,11,8,0,10,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(263,p 0x6db64a4a0524e4c83143988),(790,p 0x36daa5250292722418a),(263,p 0x36daa5250252722398a),(263,p 0x36aa64a50252722318a),(263,p 0xdaa992940949c398c)] ?_
  decide +kernel

theorem step47790 : Forces 14 118 12 [1,6,9,0,8,11,10,4,0,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b6d5292814938949868a41842082102),(1,p 0xdb6a94940949c68a41842082102),(2,p 0x6554c94a02108)] ?_
  decide +kernel

theorem step47791 : Forces 14 118 12 [1,6,9,0,8,0,10,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step86123 : Forces 14 118 13 [1,6,9,0,8,0,10,4,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86124 : Forces 14 118 13 [1,6,9,12,8,0,10,4,0,11,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x366ad464a4a0524e4483143988)] ?_
  decide +kernel

theorem step132610 : Forces 14 118 14 [1,6,9,0,8,12,10,4,0,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132611 : Forces 14 118 14 [1,6,9,13,8,12,10,4,0,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step186430 : Forces 14 118 19 [1,6,9,0,8,12,10,4,13,11,0,2,3] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186431 : Forces 14 118 19 [1,6,9,18,8,12,10,4,13,11,0,2,3] [] Required := by
  refine collision 3 6 6 10 38 ?_
  decide +kernel

theorem step186432 : Forces 14 118 19 [1,6,9,0,8,12,10,4,13,11,18,2,3] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step184898 : Forces 14 118 18 [1,6,9,0,8,12,10,4,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step186430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180682 : Forces 14 118 17 [1,6,9,0,8,12,10,4,13,11,0,2,3] [] Required := by
  refine advance 7 9 ?_ step184898
  decide +kernel

theorem step173662 : Forces 14 118 16 [1,6,9,0,8,12,10,4,13,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step180682
  decide +kernel

theorem step160544 : Forces 14 118 15 [1,6,9,0,8,12,10,4,13,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step173662
  decide +kernel

theorem step132612 : Forces 14 118 14 [1,6,9,0,8,12,10,4,13,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step160544
  decide +kernel

theorem step132613 : Forces 14 118 14 [1,6,9,0,8,12,10,4,0,11,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step86125 : Forces 14 118 13 [1,6,9,0,8,12,10,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step132610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132612⟩, True.intro⟩, step132613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86126 : Forces 14 118 13 [1,6,9,0,8,0,10,4,12,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86127 : Forces 14 118 13 [1,6,9,0,8,0,10,4,0,11,12,2,3] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step47792 : Forces 14 118 12 [1,6,9,0,8,0,10,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step86123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86124⟩, True.intro⟩, step86125⟩, True.intro⟩, True.intro⟩, step86126⟩, True.intro⟩, step86127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47793 : Forces 14 118 12 [1,6,9,0,8,0,10,4,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25823 : Forces 14 118 11 [1,6,9,0,8,0,10,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47789⟩, True.intro⟩, step47790⟩, True.intro⟩, True.intro⟩, step47791⟩, step47792⟩, step47793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47794 : Forces 14 118 12 [1,6,9,0,8,0,0,4,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step47795 : Forces 14 118 12 [1,6,9,11,8,0,0,4,10,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6db294914a4134473143188)] ?_
  decide +kernel

theorem step86128 : Forces 14 118 13 [1,6,9,0,8,11,0,4,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step86129 : Forces 14 118 13 [1,6,9,12,8,11,0,4,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step86130 : Forces 14 118 13 [1,6,9,0,8,11,12,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step86131 : Forces 14 118 13 [1,6,9,0,8,11,0,4,10,12,0,2,3] [] Required := by
  refine priced 9997 [(278,p 0x1b356a1ab48d5a0a94730939488c41862083102),(555,p 0x1b356a1ab48d5a0a92730939478c41852082902)] ?_
  decide +kernel

theorem step86132 : Forces 14 118 13 [1,6,9,0,8,11,0,4,10,0,12,2,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step47796 : Forces 14 118 12 [1,6,9,0,8,11,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step86128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86129⟩, True.intro⟩, True.intro⟩, step86130⟩, True.intro⟩, True.intro⟩, step86131⟩, step86132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47797 : Forces 14 118 12 [1,6,9,0,8,0,11,4,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step47798 : Forces 14 118 12 [1,6,9,0,8,0,0,4,10,11,0,2,3] [] Required := by
  refine priced 10005 [(348,p 0x366ad435691ab41554931488c41862083102),(87,p 0x366ad435691ab41554931478c41852082902),(435,p 0x366ad4356918b4154c831468a41852082902),(260,p 0x4463182108)] ?_
  decide +kernel

theorem step47799 : Forces 14 118 12 [1,6,9,0,8,0,0,4,10,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25824 : Forces 14 118 11 [1,6,9,0,8,0,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47795⟩, True.intro⟩, step47796⟩, step47797⟩, True.intro⟩, True.intro⟩, step47798⟩, step47799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47800 : Forces 14 118 12 [1,6,9,0,8,0,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step47801 : Forces 14 118 12 [1,6,9,11,8,0,0,4,0,10,0,2,3] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step86133 : Forces 14 118 13 [1,6,9,0,8,11,0,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86134 : Forces 14 118 13 [1,6,9,12,8,11,0,4,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step86135 : Forces 14 118 13 [1,6,9,0,8,11,12,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step86136 : Forces 14 118 13 [1,6,9,0,8,11,0,4,12,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86137 : Forces 14 118 13 [1,6,9,0,8,11,0,4,0,10,12,2,3] [] Required := by
  refine priced 9999 [(833,p 0x54a4a0890730739468a41842082102),(1667,p 0x992940839c2108),(833,p 0x992940739c2108),(1667,p 0x12948739c2108)] ?_
  decide +kernel

theorem step47802 : Forces 14 118 12 [1,6,9,0,8,11,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86134⟩, True.intro⟩, True.intro⟩, step86135⟩, True.intro⟩, step86136⟩, True.intro⟩, step86137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47803 : Forces 14 118 12 [1,6,9,0,8,0,11,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step47804 : Forces 14 118 12 [1,6,9,0,8,0,0,4,11,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step47805 : Forces 14 118 12 [1,6,9,0,8,0,0,4,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25825 : Forces 14 118 11 [1,6,9,0,8,0,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47801⟩, True.intro⟩, step47802⟩, step47803⟩, True.intro⟩, step47804⟩, True.intro⟩, step47805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25826 : Forces 14 118 11 [1,6,9,0,8,0,0,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13499 : Forces 14 118 10 [1,6,9,0,8,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25821⟩, True.intro⟩, step25822⟩, step25823⟩, True.intro⟩, step25824⟩, step25825⟩, step25826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25827 : Forces 14 118 11 [1,6,0,9,8,0,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step25828 : Forces 14 118 11 [1,6,10,9,8,0,0,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step25829 : Forces 14 118 11 [1,6,0,9,8,10,0,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(263,p 0x6db54a4a0990730839439c82c418820c2),(264,p 0x36daa52504c839839ca2c418820c2)] ?_
  decide +kernel

theorem step47806 : Forces 14 118 12 [1,6,0,9,8,0,10,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step47807 : Forces 14 118 12 [1,6,11,9,8,0,10,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step47808 : Forces 14 118 12 [1,6,0,9,8,11,10,4,0,0,0,2,3] [] Required := by
  refine priced 9997 [(333,p 0x1b6db31281493894984a4a34518828c2),(667,p 0xdb6a94940949c4a4c2c418820c2),(333,p 0x6db54a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step86138 : Forces 14 118 13 [1,6,0,9,8,0,10,4,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step86139 : Forces 14 118 13 [1,6,12,9,8,0,10,4,11,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca52452904473143188)] ?_
  decide +kernel

theorem step86140 : Forces 14 118 13 [1,6,0,9,8,12,10,4,11,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step86141 : Forces 14 118 13 [1,6,0,9,8,0,10,4,11,12,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step86142 : Forces 14 118 13 [1,6,0,9,8,0,10,4,11,0,12,2,3] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step47809 : Forces 14 118 12 [1,6,0,9,8,0,10,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step86138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86139⟩, True.intro⟩, True.intro⟩, step86140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86141⟩, step86142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47810 : Forces 14 118 12 [1,6,0,9,8,0,10,4,0,11,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x366ad46cc4a0524e4c8314418834518828c2),(1,p 0x366ad454a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step47811 : Forces 14 118 12 [1,6,0,9,8,0,10,4,0,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step25830 : Forces 14 118 11 [1,6,0,9,8,0,10,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47807⟩, True.intro⟩, True.intro⟩, step47808⟩, True.intro⟩, True.intro⟩, step47809⟩, step47810⟩, step47811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25831 : Forces 14 118 11 [1,6,0,9,8,0,0,4,10,0,0,2,3] [] Required := by
  refine priced 10004 [(345,p 0x6db35491aa4154c9314418834618830c2),(345,p 0x6db35491aa4154c9314418834518828c2),(115,p 0x6db294914a41344731431882c518828c2),(344,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step25832 : Forces 14 118 11 [1,6,0,9,8,0,0,4,0,10,0,2,3] [] Required := by
  refine priced 5000 [(345,p 0x6cd5a8d9894154c8314418834518828c2),(172,p 0x6cd5a8a94941344831431882c518828c2)] ?_
  decide +kernel

theorem step47812 : Forces 14 118 12 [1,6,0,9,8,0,0,4,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step47813 : Forces 14 118 12 [1,6,11,9,8,0,0,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step47814 : Forces 14 118 12 [1,6,0,9,8,11,0,4,0,0,10,2,3] [] Required := by
  refine priced 10001 [(526,p 0x1b6cd4a0a92730939441c834618830c2),(527,p 0xdaa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step47815 : Forces 14 118 12 [1,6,0,9,8,0,11,4,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step47816 : Forces 14 118 12 [1,6,0,9,8,0,0,4,11,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step47817 : Forces 14 118 12 [1,6,0,9,8,0,0,4,0,11,10,2,3] [] Required := by
  refine priced 10004 [(488,p 0xd9a94154c8314418834518828c2),(732,p 0xa94941344731431882c418820c2),(243,p 0x39ce)] ?_
  decide +kernel

theorem step25833 : Forces 14 118 11 [1,6,0,9,8,0,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step47812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47813⟩, True.intro⟩, True.intro⟩, step47814⟩, step47815⟩, True.intro⟩, step47816⟩, step47817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13500 : Forces 14 118 10 [1,6,0,9,8,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25828⟩, True.intro⟩, True.intro⟩, step25829⟩, step25830⟩, True.intro⟩, step25831⟩, step25832⟩, step25833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25834 : Forces 14 118 11 [1,6,0,0,8,9,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step25835 : Forces 14 118 11 [1,6,10,0,8,9,0,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step25836 : Forces 14 118 11 [1,6,0,10,8,9,0,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(263,p 0x6db54a4a0990730839439c82c418820c2),(264,p 0x36daa52504c839839ca2c418820c2)] ?_
  decide +kernel

theorem step25837 : Forces 14 118 11 [1,6,0,0,8,9,10,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(208,p 0x6db6cd4a0524e292612929134518828c2),(417,p 0x36daa5250292712930d2c418820c2),(625,p 0x1b6d5292812938d24418820c2),(417,p 0xdaa992940b1c318818c2)] ?_
  decide +kernel

theorem step25838 : Forces 14 118 11 [1,6,0,0,8,9,0,4,10,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step47818 : Forces 14 118 12 [1,6,0,0,8,9,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step47819 : Forces 14 118 12 [1,6,11,0,8,9,0,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step47820 : Forces 14 118 12 [1,6,0,11,8,9,0,4,0,10,0,2,3] [] Required := by
  refine priced 10000 [(182,p 0x366ad46cd4a0a92730939441c834618830c2),(182,p 0x366ad46cd4a0a92730839441c834618830c2),(181,p 0x366ad46cd4a0a92730839441c834518828c2),(546,p 0x1b356a2a52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step47821 : Forces 14 118 12 [1,6,0,0,8,9,11,4,0,10,0,2,3] [] Required := by
  refine priced 9996 [(333,p 0x366ad46cd4a0524e292612929134618830c2),(778,p 0xd9ab515292812938d24418820c2),(222,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step47822 : Forces 14 118 12 [1,6,0,0,8,9,0,4,11,10,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step47823 : Forces 14 118 12 [1,6,0,0,8,9,0,4,0,10,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x54a4a0890730d24318818c2)] ?_
  decide +kernel

theorem step25839 : Forces 14 118 11 [1,6,0,0,8,9,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47819⟩, step47820⟩, True.intro⟩, True.intro⟩, step47821⟩, True.intro⟩, step47822⟩, True.intro⟩, step47823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47824 : Forces 14 118 12 [1,6,0,0,8,9,0,4,0,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step47825 : Forces 14 118 12 [1,6,11,0,8,9,0,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step47826 : Forces 14 118 12 [1,6,0,11,8,9,0,4,0,0,10,2,3] [] Required := by
  refine priced 10001 [(526,p 0x1b6cd4a0a92730939441c834618830c2),(527,p 0xdaa52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step47827 : Forces 14 118 12 [1,6,0,0,8,9,11,4,0,0,10,2,3] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step47828 : Forces 14 118 12 [1,6,0,0,8,9,0,4,11,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step47829 : Forces 14 118 12 [1,6,0,0,8,9,0,4,0,11,10,2,3] [] Required := by
  refine priced 10000 [(476,p 0xd9a941524e610729134518828c2),(476,p 0x5494a0890730d24318818c2),(477,p 0x5494a088e730b24318818c2),(476,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step25840 : Forces 14 118 11 [1,6,0,0,8,9,0,4,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step47824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47825⟩, step47826⟩, True.intro⟩, True.intro⟩, step47827⟩, True.intro⟩, step47828⟩, step47829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13501 : Forces 14 118 10 [1,6,0,0,8,9,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25835⟩, step25836⟩, True.intro⟩, True.intro⟩, step25837⟩, True.intro⟩, step25838⟩, step25839⟩, step25840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25841 : Forces 14 118 11 [1,6,0,0,8,0,9,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step47830 : Forces 14 118 12 [1,6,10,0,8,0,9,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step47831 : Forces 14 118 12 [1,6,10,11,8,0,9,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(263,p 0x6db64a4a0524e4c83143988),(790,p 0x36daa5250292722418a),(263,p 0x36daa5250252722398a),(263,p 0x36aa64a50252722318a),(263,p 0xdaa992940949c398c)] ?_
  decide +kernel

theorem step47832 : Forces 14 118 12 [1,6,10,0,8,11,9,4,0,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b6d5292814938949868a41842082102),(1,p 0xdb6a94940949c68a41842082102),(2,p 0x6554c94a02108)] ?_
  decide +kernel

theorem step86143 : Forces 14 118 13 [1,6,10,0,8,0,9,4,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step86144 : Forces 14 118 13 [1,6,10,12,8,0,9,4,11,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca52452904473143188)] ?_
  decide +kernel

theorem step86145 : Forces 14 118 13 [1,6,10,0,8,12,9,4,11,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52922948162106)] ?_
  decide +kernel

theorem step160545 : Forces 14 118 15 [1,6,10,0,8,0,9,4,11,12,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step160546 : Forces 14 118 15 [1,6,10,14,8,0,9,4,11,12,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step160547 : Forces 14 118 15 [1,6,10,0,8,14,9,4,11,12,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step160548 : Forces 14 118 15 [1,6,10,0,8,0,9,4,11,12,14,2,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step132614 : Forces 14 118 14 [1,6,10,0,8,0,9,4,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step160545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160546⟩, True.intro⟩, step160547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86146 : Forces 14 118 13 [1,6,10,0,8,0,9,4,11,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step132614
  decide +kernel

theorem step86147 : Forces 14 118 13 [1,6,10,0,8,0,9,4,11,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47833 : Forces 14 118 12 [1,6,10,0,8,0,9,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step86143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86144⟩, True.intro⟩, step86145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86146⟩, step86147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86148 : Forces 14 118 13 [1,6,10,0,8,0,9,4,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86149 : Forces 14 118 13 [1,6,10,12,8,0,9,4,0,11,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x366ad464a4a0524e4483143988)] ?_
  decide +kernel

theorem step86150 : Forces 14 118 13 [1,6,10,0,8,12,9,4,0,11,0,2,3] [] Required := by
  refine priced 10000 [(690,p 0xd9ab515292814938949868a41842082102),(689,p 0x6cd5a8a94940949c58a41842082102),(345,p 0x1b316a2a52502527162106)] ?_
  decide +kernel

theorem step86151 : Forces 14 118 13 [1,6,10,0,8,0,9,4,12,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step86152 : Forces 14 118 13 [1,6,10,0,8,0,9,4,0,11,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step47834 : Forces 14 118 12 [1,6,10,0,8,0,9,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step86148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86149⟩, True.intro⟩, step86150⟩, True.intro⟩, True.intro⟩, step86151⟩, True.intro⟩, step86152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47835 : Forces 14 118 12 [1,6,10,0,8,0,9,4,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25842 : Forces 14 118 11 [1,6,10,0,8,0,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47831⟩, True.intro⟩, step47832⟩, True.intro⟩, True.intro⟩, step47833⟩, step47834⟩, step47835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47836 : Forces 14 118 12 [1,6,0,10,8,0,9,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step47837 : Forces 14 118 12 [1,6,11,10,8,0,9,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step47838 : Forces 14 118 12 [1,6,0,10,8,11,9,4,0,0,0,2,3] [] Required := by
  refine priced 9997 [(333,p 0x1b6db31281493894984a4a34518828c2),(667,p 0xdb6a94940949c4a4c2c418820c2),(333,p 0x6db54a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step86153 : Forces 14 118 13 [1,6,0,10,8,0,9,4,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step86154 : Forces 14 118 13 [1,6,12,10,8,0,9,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step86155 : Forces 14 118 13 [1,6,0,10,8,12,9,4,11,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step86156 : Forces 14 118 13 [1,6,0,10,8,0,9,4,11,12,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step86157 : Forces 14 118 13 [1,6,0,10,8,0,9,4,11,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step47839 : Forces 14 118 12 [1,6,0,10,8,0,9,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step86153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86154⟩, True.intro⟩, True.intro⟩, step86155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86156⟩, step86157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47840 : Forces 14 118 12 [1,6,0,10,8,0,9,4,0,11,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad46cc4a0524e4c831441882c518828c2),(176,p 0x366ad454a4a0524e44831431882c518828c2),(351,p 0x366ad454a4a04a4e44831431882c418820c2),(175,p 0x366ad454a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step47841 : Forces 14 118 12 [1,6,0,10,8,0,9,4,0,0,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step25843 : Forces 14 118 11 [1,6,0,10,8,0,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step47836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47837⟩, True.intro⟩, True.intro⟩, step47838⟩, True.intro⟩, True.intro⟩, step47839⟩, step47840⟩, step47841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25844 : Forces 14 118 11 [1,6,0,0,8,10,9,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(208,p 0x6db6cd4a0524e292612929134518828c2),(417,p 0x36daa5250292712930d2c418820c2),(625,p 0x1b6d5292812938d24418820c2),(417,p 0xdaa992940b1c318818c2)] ?_
  decide +kernel

theorem step47842 : Forces 14 118 12 [1,6,0,0,8,0,9,4,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step86158 : Forces 14 118 13 [1,6,11,0,8,0,9,4,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step86159 : Forces 14 118 13 [1,6,11,12,8,0,9,4,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step86160 : Forces 14 118 13 [1,6,11,0,8,12,9,4,10,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52922948162106)] ?_
  decide +kernel

theorem step86161 : Forces 14 118 13 [1,6,11,0,8,0,9,4,10,12,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xd9ab50d5a462d04c931478c41852082902)] ?_
  decide +kernel

theorem step86162 : Forces 14 118 13 [1,6,11,0,8,0,9,4,10,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47843 : Forces 14 118 12 [1,6,11,0,8,0,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step86158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86159⟩, True.intro⟩, step86160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86161⟩, step86162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86163 : Forces 14 118 13 [1,6,0,11,8,0,9,4,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step86164 : Forces 14 118 13 [1,6,12,11,8,0,9,4,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step86165 : Forces 14 118 13 [1,6,0,11,8,12,9,4,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step86166 : Forces 14 118 13 [1,6,0,11,8,0,9,4,10,12,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step86167 : Forces 14 118 13 [1,6,0,11,8,0,9,4,10,0,12,2,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step47844 : Forces 14 118 12 [1,6,0,11,8,0,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step86163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86164⟩, True.intro⟩, True.intro⟩, step86165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86166⟩, step86167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47845 : Forces 14 118 12 [1,6,0,0,8,11,9,4,10,0,0,2,3] [] Required := by
  refine priced 10004 [(255,p 0x1b6cd5246a90314714a31134518828c2),(446,p 0xdb66292294814a38f2c518828c2),(191,p 0xdb65292294814a38d2c418820c2),(573,p 0xd94a50b1c318818c2)] ?_
  decide +kernel

theorem step47846 : Forces 14 118 12 [1,6,0,0,8,0,9,4,10,11,0,2,3] [] Required := by
  refine priced 5001 [(58,p 0x366ad435691ab40c59ca92629134518828c2),(291,p 0x1b356a1ab48d5a0a92629134518828c2),(58,p 0x1b356a1ab48d5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step47847 : Forces 14 118 12 [1,6,0,0,8,0,9,4,10,0,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step25845 : Forces 14 118 11 [1,6,0,0,8,0,9,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step47842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47843⟩, step47844⟩, True.intro⟩, step47845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step47846⟩, step47847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47848 : Forces 14 118 12 [1,6,0,0,8,0,9,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step86168 : Forces 14 118 13 [1,6,11,0,8,0,9,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86169 : Forces 14 118 13 [1,6,11,12,8,0,9,4,0,10,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x366ad464a4a0524e4483143988)] ?_
  decide +kernel

theorem step86170 : Forces 14 118 13 [1,6,11,0,8,12,9,4,0,10,0,2,3] [] Required := by
  refine priced 10000 [(690,p 0xd9ab515292814938949868a41842082102),(689,p 0x6cd5a8a94940949c58a41842082102),(345,p 0x1b316a2a52502527162106)] ?_
  decide +kernel

theorem step86171 : Forces 14 118 13 [1,6,11,0,8,0,9,4,12,10,0,2,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a46ad054931488c41852082902),(1,p 0xd9ab50d5a462d04c831468a41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step86172 : Forces 14 118 13 [1,6,11,0,8,0,9,4,0,10,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step47849 : Forces 14 118 12 [1,6,11,0,8,0,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86169⟩, True.intro⟩, step86170⟩, True.intro⟩, True.intro⟩, step86171⟩, True.intro⟩, step86172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86173 : Forces 14 118 13 [1,6,0,11,8,0,9,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step86174 : Forces 14 118 13 [1,6,12,11,8,0,9,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step86175 : Forces 14 118 13 [1,6,0,11,8,12,9,4,0,10,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step86176 : Forces 14 118 13 [1,6,0,11,8,0,9,4,12,10,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step86177 : Forces 14 118 13 [1,6,0,11,8,0,9,4,0,10,12,2,3] [] Required := by
  refine priced 10004 [(488,p 0x6cd4a0524e4c831441882c518828c2),(732,p 0x54a4a04a4e44831431882c418820c2),(487,p 0x18c6)] ?_
  decide +kernel

theorem step47850 : Forces 14 118 12 [1,6,0,11,8,0,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86174⟩, True.intro⟩, True.intro⟩, step86175⟩, True.intro⟩, True.intro⟩, step86176⟩, True.intro⟩, step86177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47851 : Forces 14 118 12 [1,6,0,0,8,11,9,4,0,10,0,2,3] [] Required := by
  refine priced 9998 [(112,p 0x366ad46cc4a0524e292612929134518828c2),(562,p 0x1b356a2a5250292712930d2c418820c2),(674,p 0xd9ab515292812938d24418820c2),(225,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step47852 : Forces 14 118 12 [1,6,0,0,8,0,9,4,11,10,0,2,3] [] Required := by
  refine priced 5001 [(58,p 0x366ad435691ab40c59ca92629134518828c2),(291,p 0x1b356a1ab48d5a0a92629134518828c2),(58,p 0x1b356a1ab48d5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step47853 : Forces 14 118 12 [1,6,0,0,8,0,9,4,0,10,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step25846 : Forces 14 118 11 [1,6,0,0,8,0,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step47848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47849⟩, step47850⟩, True.intro⟩, step47851⟩, True.intro⟩, True.intro⟩, step47852⟩, True.intro⟩, step47853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25847 : Forces 14 118 11 [1,6,0,0,8,0,9,4,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a5218c61218c6)] ?_
  decide +kernel

theorem step13502 : Forces 14 118 10 [1,6,0,0,8,0,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25842⟩, step25843⟩, True.intro⟩, step25844⟩, True.intro⟩, True.intro⟩, step25845⟩, step25846⟩, step25847⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
