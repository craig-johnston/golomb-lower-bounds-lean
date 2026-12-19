import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16423 : Forces 14 118 10 [1,3,0,0,0,0,0,0,5,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xd9aa49755344f34518828c2),(2,p 0xd94a4954d13cd24418820c2),(2,p 0x14a51344f3491c318818c2)] ?_
  decide +kernel

theorem step16424 : Forces 14 118 10 [1,3,9,0,0,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step30373 : Forces 14 118 11 [1,3,0,9,0,0,0,0,5,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step30374 : Forces 14 118 11 [1,3,10,9,0,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step56133 : Forces 14 118 12 [1,3,0,9,10,0,0,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step56134 : Forces 14 118 12 [1,3,11,9,10,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step96475 : Forces 14 118 13 [1,3,0,9,10,11,0,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step96476 : Forces 14 118 13 [1,3,12,9,10,11,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164128 : Forces 14 118 15 [1,3,0,9,10,11,12,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164129 : Forces 14 118 15 [1,3,14,9,10,11,12,0,5,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step164130 : Forces 14 118 15 [1,3,0,9,10,11,12,14,5,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step164131 : Forces 14 118 15 [1,3,0,9,10,11,12,0,5,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step138290 : Forces 14 118 14 [1,3,0,9,10,11,12,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164130⟩, True.intro⟩, step164131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96477 : Forces 14 118 13 [1,3,0,9,10,11,12,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138290
  decide +kernel

theorem step164132 : Forces 14 118 15 [1,3,0,9,10,11,0,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164133 : Forces 14 118 15 [1,3,14,9,10,11,0,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181576 : Forces 14 118 17 [1,3,0,9,10,11,14,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181577 : Forces 14 118 17 [1,3,16,9,10,11,14,12,5,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step181578 : Forces 14 118 17 [1,3,0,9,10,11,14,12,5,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step175001 : Forces 14 118 16 [1,3,0,9,10,11,14,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164134 : Forces 14 118 15 [1,3,0,9,10,11,14,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175001
  decide +kernel

theorem step164135 : Forces 14 118 15 [1,3,0,9,10,11,0,12,5,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step138291 : Forces 14 118 14 [1,3,0,9,10,11,0,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164134⟩, True.intro⟩, True.intro⟩, step164135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96478 : Forces 14 118 13 [1,3,0,9,10,11,0,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138291
  decide +kernel

theorem step96479 : Forces 14 118 13 [1,3,0,9,10,11,0,0,5,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step56135 : Forces 14 118 12 [1,3,0,9,10,11,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96477⟩, step96478⟩, True.intro⟩, step96479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96480 : Forces 14 118 13 [1,3,0,9,10,0,11,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96481 : Forces 14 118 13 [1,3,12,9,10,0,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164136 : Forces 14 118 15 [1,3,0,9,10,12,11,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164137 : Forces 14 118 15 [1,3,14,9,10,12,11,0,5,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step164138 : Forces 14 118 15 [1,3,0,9,10,12,11,14,5,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step164139 : Forces 14 118 15 [1,3,0,9,10,12,11,0,5,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step138292 : Forces 14 118 14 [1,3,0,9,10,12,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164138⟩, True.intro⟩, step164139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96482 : Forces 14 118 13 [1,3,0,9,10,12,11,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138292
  decide +kernel

theorem step164140 : Forces 14 118 15 [1,3,0,9,10,0,11,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164141 : Forces 14 118 15 [1,3,14,9,10,0,11,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181579 : Forces 14 118 17 [1,3,0,9,10,14,11,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181580 : Forces 14 118 17 [1,3,16,9,10,14,11,12,5,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step181581 : Forces 14 118 17 [1,3,0,9,10,14,11,12,5,16,7,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step175002 : Forces 14 118 16 [1,3,0,9,10,14,11,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164142 : Forces 14 118 15 [1,3,0,9,10,14,11,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175002
  decide +kernel

theorem step164143 : Forces 14 118 15 [1,3,0,9,10,0,11,12,5,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step138293 : Forces 14 118 14 [1,3,0,9,10,0,11,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164141⟩, True.intro⟩, True.intro⟩, step164142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96483 : Forces 14 118 13 [1,3,0,9,10,0,11,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138293
  decide +kernel

theorem step96484 : Forces 14 118 13 [1,3,0,9,10,0,11,0,5,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step56136 : Forces 14 118 12 [1,3,0,9,10,0,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96481⟩, True.intro⟩, True.intro⟩, step96482⟩, True.intro⟩, step96483⟩, True.intro⟩, step96484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96485 : Forces 14 118 13 [1,3,0,9,10,0,0,11,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step96486 : Forces 14 118 13 [1,3,12,9,10,0,0,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164144 : Forces 14 118 15 [1,3,0,9,10,12,0,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164145 : Forces 14 118 15 [1,3,14,9,10,12,0,11,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9aa48a520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step185225 : Forces 14 118 18 [1,3,0,9,10,12,14,11,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185226 : Forces 14 118 18 [1,3,17,9,10,12,14,11,5,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step185227 : Forces 14 118 18 [1,3,0,9,10,12,14,11,5,17,7,6,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step181582 : Forces 14 118 17 [1,3,0,9,10,12,14,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175003 : Forces 14 118 16 [1,3,0,9,10,12,14,11,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181582
  decide +kernel

theorem step164146 : Forces 14 118 15 [1,3,0,9,10,12,14,11,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175003
  decide +kernel

theorem step164147 : Forces 14 118 15 [1,3,0,9,10,12,0,11,5,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step138294 : Forces 14 118 14 [1,3,0,9,10,12,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164146⟩, True.intro⟩, True.intro⟩, step164147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96487 : Forces 14 118 13 [1,3,0,9,10,12,0,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138294
  decide +kernel

theorem step164148 : Forces 14 118 15 [1,3,0,9,10,0,12,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164149 : Forces 14 118 15 [1,3,14,9,10,0,12,11,5,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step185228 : Forces 14 118 18 [1,3,0,9,10,14,12,11,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185229 : Forces 14 118 18 [1,3,17,9,10,14,12,11,5,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step185230 : Forces 14 118 18 [1,3,0,9,10,14,12,11,5,17,7,6,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step181583 : Forces 14 118 17 [1,3,0,9,10,14,12,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175004 : Forces 14 118 16 [1,3,0,9,10,14,12,11,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181583
  decide +kernel

theorem step164150 : Forces 14 118 15 [1,3,0,9,10,14,12,11,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175004
  decide +kernel

theorem step164151 : Forces 14 118 15 [1,3,0,9,10,0,12,11,5,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step138295 : Forces 14 118 14 [1,3,0,9,10,0,12,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164149⟩, True.intro⟩, True.intro⟩, step164150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96488 : Forces 14 118 13 [1,3,0,9,10,0,12,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138295
  decide +kernel

theorem step96489 : Forces 14 118 13 [1,3,0,9,10,0,0,11,5,12,7,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step56137 : Forces 14 118 12 [1,3,0,9,10,0,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96486⟩, True.intro⟩, True.intro⟩, step96487⟩, step96488⟩, True.intro⟩, True.intro⟩, step96489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56138 : Forces 14 118 12 [1,3,0,9,10,0,0,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d54c8314398834518828c2),(2,p 0x553447314318824418820c2),(2,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step30375 : Forces 14 118 11 [1,3,0,9,10,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step56133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56134⟩, True.intro⟩, True.intro⟩, step56135⟩, step56136⟩, step56137⟩, True.intro⟩, step56138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56139 : Forces 14 118 12 [1,3,0,9,0,10,0,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step56140 : Forces 14 118 12 [1,3,11,9,0,10,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step96490 : Forces 14 118 13 [1,3,0,9,11,10,0,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step96491 : Forces 14 118 13 [1,3,12,9,11,10,0,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164152 : Forces 14 118 15 [1,3,0,9,11,10,12,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164153 : Forces 14 118 15 [1,3,14,9,11,10,12,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step181584 : Forces 14 118 17 [1,3,0,9,11,10,12,14,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181585 : Forces 14 118 17 [1,3,16,9,11,10,12,14,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181586 : Forces 14 118 17 [1,3,0,9,11,10,12,14,5,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step175005 : Forces 14 118 16 [1,3,0,9,11,10,12,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164154 : Forces 14 118 15 [1,3,0,9,11,10,12,14,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175005
  decide +kernel

theorem step164155 : Forces 14 118 15 [1,3,0,9,11,10,12,0,5,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step138296 : Forces 14 118 14 [1,3,0,9,11,10,12,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164154⟩, True.intro⟩, step164155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96492 : Forces 14 118 13 [1,3,0,9,11,10,12,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138296
  decide +kernel

theorem step164156 : Forces 14 118 15 [1,3,0,9,11,10,0,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164157 : Forces 14 118 15 [1,3,14,9,11,10,0,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181587 : Forces 14 118 17 [1,3,0,9,11,10,14,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181588 : Forces 14 118 17 [1,3,16,9,11,10,14,12,5,0,7,6,2] [] Required := by
  refine collision 2 5 5 8 36 ?_
  decide +kernel

theorem step181589 : Forces 14 118 17 [1,3,0,9,11,10,14,12,5,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step175006 : Forces 14 118 16 [1,3,0,9,11,10,14,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164158 : Forces 14 118 15 [1,3,0,9,11,10,14,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175006
  decide +kernel

theorem step164159 : Forces 14 118 15 [1,3,0,9,11,10,0,12,5,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step138297 : Forces 14 118 14 [1,3,0,9,11,10,0,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164158⟩, True.intro⟩, True.intro⟩, step164159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96493 : Forces 14 118 13 [1,3,0,9,11,10,0,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138297
  decide +kernel

theorem step96494 : Forces 14 118 13 [1,3,0,9,11,10,0,0,5,12,7,6,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step56141 : Forces 14 118 12 [1,3,0,9,11,10,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96492⟩, step96493⟩, True.intro⟩, step96494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96495 : Forces 14 118 13 [1,3,0,9,0,10,11,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96496 : Forces 14 118 13 [1,3,12,9,0,10,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step96497 : Forces 14 118 13 [1,3,0,9,12,10,11,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step164160 : Forces 14 118 15 [1,3,0,9,0,10,11,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164161 : Forces 14 118 15 [1,3,14,9,0,10,11,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step164162 : Forces 14 118 15 [1,3,0,9,14,10,11,12,5,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step164163 : Forces 14 118 15 [1,3,0,9,0,10,11,12,5,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step138298 : Forces 14 118 14 [1,3,0,9,0,10,11,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164161⟩, True.intro⟩, step164162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96498 : Forces 14 118 13 [1,3,0,9,0,10,11,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138298
  decide +kernel

theorem step96499 : Forces 14 118 13 [1,3,0,9,0,10,11,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step56142 : Forces 14 118 12 [1,3,0,9,0,10,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96496⟩, True.intro⟩, step96497⟩, True.intro⟩, True.intro⟩, step96498⟩, True.intro⟩, step96499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96500 : Forces 14 118 13 [1,3,0,9,0,10,0,11,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step96501 : Forces 14 118 13 [1,3,12,9,0,10,0,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164164 : Forces 14 118 15 [1,3,0,9,12,10,0,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164165 : Forces 14 118 15 [1,3,14,9,12,10,0,11,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step185231 : Forces 14 118 18 [1,3,0,9,12,10,14,11,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185232 : Forces 14 118 18 [1,3,17,9,12,10,14,11,5,0,7,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step185233 : Forces 14 118 18 [1,3,0,9,12,10,14,11,5,17,7,6,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step181590 : Forces 14 118 17 [1,3,0,9,12,10,14,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step185231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175007 : Forces 14 118 16 [1,3,0,9,12,10,14,11,5,0,7,6,2] [] Required := by
  refine advance 7 9 ?_ step181590
  decide +kernel

theorem step164166 : Forces 14 118 15 [1,3,0,9,12,10,14,11,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175007
  decide +kernel

theorem step164167 : Forces 14 118 15 [1,3,0,9,12,10,0,11,5,14,7,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step138299 : Forces 14 118 14 [1,3,0,9,12,10,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164166⟩, True.intro⟩, True.intro⟩, step164167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96502 : Forces 14 118 13 [1,3,0,9,12,10,0,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138299
  decide +kernel

theorem step164168 : Forces 14 118 15 [1,3,0,9,0,10,12,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164169 : Forces 14 118 15 [1,3,14,9,0,10,12,11,5,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step164170 : Forces 14 118 15 [1,3,0,9,14,10,12,11,5,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step164171 : Forces 14 118 15 [1,3,0,9,0,10,12,11,5,14,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step138300 : Forces 14 118 14 [1,3,0,9,0,10,12,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164169⟩, True.intro⟩, step164170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96503 : Forces 14 118 13 [1,3,0,9,0,10,12,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138300
  decide +kernel

theorem step96504 : Forces 14 118 13 [1,3,0,9,0,10,0,11,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step56143 : Forces 14 118 12 [1,3,0,9,0,10,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96501⟩, True.intro⟩, step96502⟩, True.intro⟩, step96503⟩, True.intro⟩, True.intro⟩, step96504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56144 : Forces 14 118 12 [1,3,0,9,0,10,0,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step30376 : Forces 14 118 11 [1,3,0,9,0,10,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step56139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56140⟩, True.intro⟩, step56141⟩, True.intro⟩, step56142⟩, step56143⟩, True.intro⟩, step56144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56145 : Forces 14 118 12 [1,3,0,9,0,0,10,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step56146 : Forces 14 118 12 [1,3,11,9,0,0,10,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step96505 : Forces 14 118 13 [1,3,0,9,11,0,10,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96506 : Forces 14 118 13 [1,3,12,9,11,0,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164172 : Forces 14 118 15 [1,3,0,9,11,12,10,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step164173 : Forces 14 118 15 [1,3,14,9,11,12,10,0,5,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step181591 : Forces 14 118 17 [1,3,0,9,11,12,10,14,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181592 : Forces 14 118 17 [1,3,16,9,11,12,10,14,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181593 : Forces 14 118 17 [1,3,0,9,11,12,10,14,5,16,7,6,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step175008 : Forces 14 118 16 [1,3,0,9,11,12,10,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164174 : Forces 14 118 15 [1,3,0,9,11,12,10,14,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175008
  decide +kernel

theorem step164175 : Forces 14 118 15 [1,3,0,9,11,12,10,0,5,14,7,6,2] [] Required := by
  refine collision 3 6 8 12 32 ?_
  decide +kernel

theorem step138301 : Forces 14 118 14 [1,3,0,9,11,12,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164174⟩, True.intro⟩, step164175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96507 : Forces 14 118 13 [1,3,0,9,11,12,10,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138301
  decide +kernel

theorem step164176 : Forces 14 118 15 [1,3,0,9,11,0,10,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164177 : Forces 14 118 15 [1,3,14,9,11,0,10,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181594 : Forces 14 118 17 [1,3,0,9,11,14,10,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181595 : Forces 14 118 17 [1,3,16,9,11,14,10,12,5,0,7,6,2] [] Required := by
  refine collision 2 5 5 8 36 ?_
  decide +kernel

theorem step181596 : Forces 14 118 17 [1,3,0,9,11,14,10,12,5,16,7,6,2] [] Required := by
  refine collision 5 8 8 13 36 ?_
  decide +kernel

theorem step175009 : Forces 14 118 16 [1,3,0,9,11,14,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164178 : Forces 14 118 15 [1,3,0,9,11,14,10,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175009
  decide +kernel

theorem step164179 : Forces 14 118 15 [1,3,0,9,11,0,10,12,5,14,7,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step138302 : Forces 14 118 14 [1,3,0,9,11,0,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164177⟩, True.intro⟩, True.intro⟩, step164178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96508 : Forces 14 118 13 [1,3,0,9,11,0,10,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138302
  decide +kernel

theorem step96509 : Forces 14 118 13 [1,3,0,9,11,0,10,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step56147 : Forces 14 118 12 [1,3,0,9,11,0,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96506⟩, True.intro⟩, True.intro⟩, step96507⟩, True.intro⟩, step96508⟩, True.intro⟩, step96509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96510 : Forces 14 118 13 [1,3,0,9,0,11,10,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96511 : Forces 14 118 13 [1,3,12,9,0,11,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step96512 : Forces 14 118 13 [1,3,0,9,12,11,10,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step164180 : Forces 14 118 15 [1,3,0,9,0,11,10,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164181 : Forces 14 118 15 [1,3,14,9,0,11,10,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181597 : Forces 14 118 17 [1,3,0,9,14,11,10,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181598 : Forces 14 118 17 [1,3,16,9,14,11,10,12,5,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step181599 : Forces 14 118 17 [1,3,0,9,14,11,10,12,5,16,7,6,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step175010 : Forces 14 118 16 [1,3,0,9,14,11,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step181597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164182 : Forces 14 118 15 [1,3,0,9,14,11,10,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step175010
  decide +kernel

theorem step164183 : Forces 14 118 15 [1,3,0,9,0,11,10,12,5,14,7,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step138303 : Forces 14 118 14 [1,3,0,9,0,11,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164181⟩, True.intro⟩, step164182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96513 : Forces 14 118 13 [1,3,0,9,0,11,10,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138303
  decide +kernel

theorem step96514 : Forces 14 118 13 [1,3,0,9,0,11,10,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step56148 : Forces 14 118 12 [1,3,0,9,0,11,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96511⟩, True.intro⟩, step96512⟩, True.intro⟩, True.intro⟩, step96513⟩, True.intro⟩, step96514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96515 : Forces 14 118 13 [1,3,0,9,0,0,10,11,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step96516 : Forces 14 118 13 [1,3,12,9,0,0,10,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step96517 : Forces 14 118 13 [1,3,0,9,12,0,10,11,5,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step164184 : Forces 14 118 15 [1,3,0,9,0,12,10,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164185 : Forces 14 118 15 [1,3,14,9,0,12,10,11,5,0,7,6,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step164186 : Forces 14 118 15 [1,3,0,9,14,12,10,11,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step164187 : Forces 14 118 15 [1,3,0,9,0,12,10,11,5,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step138304 : Forces 14 118 14 [1,3,0,9,0,12,10,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step164184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164185⟩, True.intro⟩, step164186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96518 : Forces 14 118 13 [1,3,0,9,0,12,10,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step138304
  decide +kernel

theorem step96519 : Forces 14 118 13 [1,3,0,9,0,0,10,11,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step56149 : Forces 14 118 12 [1,3,0,9,0,0,10,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step96515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96516⟩, True.intro⟩, step96517⟩, step96518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56150 : Forces 14 118 12 [1,3,0,9,0,0,10,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30377 : Forces 14 118 11 [1,3,0,9,0,0,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step56145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56146⟩, True.intro⟩, step56147⟩, step56148⟩, True.intro⟩, step56149⟩, True.intro⟩, step56150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30378 : Forces 14 118 11 [1,3,0,9,0,0,0,10,5,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step30379 : Forces 14 118 11 [1,3,0,9,0,0,0,0,5,10,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step16425 : Forces 14 118 10 [1,3,0,9,0,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step30373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30374⟩, True.intro⟩, step30375⟩, step30376⟩, step30377⟩, step30378⟩, True.intro⟩, step30379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
