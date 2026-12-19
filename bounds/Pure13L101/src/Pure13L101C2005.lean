import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96927 : Forces 13 101 10 [3,1,0,0,6,0,0,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step96928 : Forces 13 101 10 [3,1,9,0,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32629255344731468a41852082902),(1,p 0x14a5113c63182108),(2,p 0xa52889e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step162168 : Forces 13 101 11 [3,1,0,9,6,0,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step162169 : Forces 13 101 11 [3,1,10,9,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step247625 : Forces 13 101 12 [3,1,0,9,6,10,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step247626 : Forces 13 101 12 [3,1,11,9,6,10,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step344136 : Forces 13 101 13 [3,1,0,9,6,10,11,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344137 : Forces 13 101 13 [3,1,12,9,6,10,11,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step401581 : Forces 13 101 14 [3,1,0,9,6,10,11,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401582 : Forces 13 101 14 [3,1,13,9,6,10,11,12,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step401583 : Forces 13 101 14 [3,1,0,9,6,10,11,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step344138 : Forces 13 101 13 [3,1,0,9,6,10,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step401581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344139 : Forces 13 101 13 [3,1,0,9,6,10,11,0,8,12,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step247627 : Forces 13 101 12 [3,1,0,9,6,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step344136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344138⟩, True.intro⟩, step344139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344140 : Forces 13 101 13 [3,1,0,9,6,10,0,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344141 : Forces 13 101 13 [3,1,12,9,6,10,0,11,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step401584 : Forces 13 101 14 [3,1,0,9,6,10,12,11,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401585 : Forces 13 101 14 [3,1,13,9,6,10,12,11,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step401586 : Forces 13 101 14 [3,1,0,9,6,10,12,11,8,13,5,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step344142 : Forces 13 101 13 [3,1,0,9,6,10,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step401584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344143 : Forces 13 101 13 [3,1,0,9,6,10,0,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247628 : Forces 13 101 12 [3,1,0,9,6,10,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step344140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344142⟩, True.intro⟩, True.intro⟩, step344143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247629 : Forces 13 101 12 [3,1,0,9,6,10,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162170 : Forces 13 101 11 [3,1,0,9,6,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step247625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247627⟩, step247628⟩, True.intro⟩, step247629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247630 : Forces 13 101 12 [3,1,0,9,6,0,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step247631 : Forces 13 101 12 [3,1,11,9,6,0,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step344144 : Forces 13 101 13 [3,1,0,9,6,11,10,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344145 : Forces 13 101 13 [3,1,12,9,6,11,10,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step401587 : Forces 13 101 14 [3,1,0,9,6,11,10,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401588 : Forces 13 101 14 [3,1,13,9,6,11,10,12,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step401589 : Forces 13 101 14 [3,1,0,9,6,11,10,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step344146 : Forces 13 101 13 [3,1,0,9,6,11,10,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step401587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344147 : Forces 13 101 13 [3,1,0,9,6,11,10,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step247632 : Forces 13 101 12 [3,1,0,9,6,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step344144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344146⟩, True.intro⟩, step344147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344148 : Forces 13 101 13 [3,1,0,9,6,0,10,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step344149 : Forces 13 101 13 [3,1,12,9,6,0,10,11,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step401590 : Forces 13 101 14 [3,1,0,9,6,12,10,11,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401591 : Forces 13 101 14 [3,1,13,9,6,12,10,11,8,0,5,2] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step401592 : Forces 13 101 14 [3,1,0,9,6,12,10,11,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step344150 : Forces 13 101 13 [3,1,0,9,6,12,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step401590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344151 : Forces 13 101 13 [3,1,0,9,6,0,10,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247633 : Forces 13 101 12 [3,1,0,9,6,0,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step344148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344149⟩, True.intro⟩, True.intro⟩, step344150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344152 : Forces 13 101 13 [3,1,0,9,6,0,10,0,8,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step344153 : Forces 13 101 13 [3,1,12,9,6,0,10,0,8,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344154 : Forces 13 101 13 [3,1,0,9,6,12,10,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step401593 : Forces 13 101 14 [3,1,0,9,6,0,10,12,8,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401594 : Forces 13 101 14 [3,1,13,9,6,0,10,12,8,11,5,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step401595 : Forces 13 101 14 [3,1,0,9,6,13,10,12,8,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step344155 : Forces 13 101 13 [3,1,0,9,6,0,10,12,8,11,5,2] [] Required := by
  refine splitGap ?_ step401593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401594⟩, True.intro⟩, True.intro⟩, step401595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247634 : Forces 13 101 12 [3,1,0,9,6,0,10,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step344152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344153⟩, True.intro⟩, True.intro⟩, step344154⟩, True.intro⟩, step344155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162171 : Forces 13 101 11 [3,1,0,9,6,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step247630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247631⟩, True.intro⟩, True.intro⟩, step247632⟩, True.intro⟩, step247633⟩, True.intro⟩, step247634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247635 : Forces 13 101 12 [3,1,0,9,6,0,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step247636 : Forces 13 101 12 [3,1,11,9,6,0,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step344156 : Forces 13 101 13 [3,1,0,9,6,11,0,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344157 : Forces 13 101 13 [3,1,12,9,6,11,0,10,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step401596 : Forces 13 101 14 [3,1,0,9,6,11,12,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401597 : Forces 13 101 14 [3,1,13,9,6,11,12,10,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step401598 : Forces 13 101 14 [3,1,0,9,6,11,12,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step344158 : Forces 13 101 13 [3,1,0,9,6,11,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step401596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344159 : Forces 13 101 13 [3,1,0,9,6,11,0,10,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step247637 : Forces 13 101 12 [3,1,0,9,6,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step344156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344158⟩, True.intro⟩, True.intro⟩, step344159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344160 : Forces 13 101 13 [3,1,0,9,6,0,11,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step344161 : Forces 13 101 13 [3,1,12,9,6,0,11,10,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step344162 : Forces 13 101 13 [3,1,0,9,6,12,11,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step401599 : Forces 13 101 14 [3,1,0,9,6,0,11,10,8,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step401600 : Forces 13 101 14 [3,1,13,9,6,0,11,10,8,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step401601 : Forces 13 101 14 [3,1,0,9,6,13,11,10,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step344163 : Forces 13 101 13 [3,1,0,9,6,0,11,10,8,12,5,2] [] Required := by
  refine splitGap ?_ step401599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401600⟩, True.intro⟩, True.intro⟩, step401601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247638 : Forces 13 101 12 [3,1,0,9,6,0,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step344160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344161⟩, True.intro⟩, True.intro⟩, step344162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247639 : Forces 13 101 12 [3,1,0,9,6,0,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162172 : Forces 13 101 11 [3,1,0,9,6,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step247635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247636⟩, True.intro⟩, True.intro⟩, step247637⟩, step247638⟩, True.intro⟩, True.intro⟩, step247639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162173 : Forces 13 101 11 [3,1,0,9,6,0,0,0,8,10,5,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step96929 : Forces 13 101 10 [3,1,0,9,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step162168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162169⟩, True.intro⟩, True.intro⟩, step162170⟩, step162171⟩, step162172⟩, True.intro⟩, step162173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162174 : Forces 13 101 11 [3,1,0,0,6,9,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step162175 : Forces 13 101 11 [3,1,10,0,6,9,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step247640 : Forces 13 101 12 [3,1,0,10,6,9,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step247641 : Forces 13 101 12 [3,1,11,10,6,9,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step344164 : Forces 13 101 13 [3,1,0,10,6,9,11,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344165 : Forces 13 101 13 [3,1,12,10,6,9,11,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step344166 : Forces 13 101 13 [3,1,0,10,6,9,11,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step344167 : Forces 13 101 13 [3,1,0,10,6,9,11,0,8,12,5,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step247642 : Forces 13 101 12 [3,1,0,10,6,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step344164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344166⟩, True.intro⟩, step344167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344168 : Forces 13 101 13 [3,1,0,10,6,9,0,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344169 : Forces 13 101 13 [3,1,12,10,6,9,0,11,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step401602 : Forces 13 101 14 [3,1,0,10,6,9,12,11,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401603 : Forces 13 101 14 [3,1,13,10,6,9,12,11,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step401604 : Forces 13 101 14 [3,1,0,10,6,9,12,11,8,13,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step344170 : Forces 13 101 13 [3,1,0,10,6,9,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step401602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344171 : Forces 13 101 13 [3,1,0,10,6,9,0,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247643 : Forces 13 101 12 [3,1,0,10,6,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step344168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344170⟩, True.intro⟩, True.intro⟩, step344171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247644 : Forces 13 101 12 [3,1,0,10,6,9,0,0,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162176 : Forces 13 101 11 [3,1,0,10,6,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step247640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247642⟩, step247643⟩, True.intro⟩, step247644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247645 : Forces 13 101 12 [3,1,0,0,6,9,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step247646 : Forces 13 101 12 [3,1,11,0,6,9,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step344172 : Forces 13 101 13 [3,1,0,11,6,9,10,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344173 : Forces 13 101 13 [3,1,12,11,6,9,10,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step401605 : Forces 13 101 14 [3,1,0,11,6,9,10,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401606 : Forces 13 101 14 [3,1,13,11,6,9,10,12,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step401607 : Forces 13 101 14 [3,1,0,11,6,9,10,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step344174 : Forces 13 101 13 [3,1,0,11,6,9,10,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step401605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344175 : Forces 13 101 13 [3,1,0,11,6,9,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247647 : Forces 13 101 12 [3,1,0,11,6,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step344172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344174⟩, True.intro⟩, step344175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247648 : Forces 13 101 12 [3,1,0,0,6,9,10,11,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step247649 : Forces 13 101 12 [3,1,0,0,6,9,10,0,8,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step162177 : Forces 13 101 11 [3,1,0,0,6,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step247645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247646⟩, step247647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247648⟩, True.intro⟩, step247649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247650 : Forces 13 101 12 [3,1,0,0,6,9,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step247651 : Forces 13 101 12 [3,1,11,0,6,9,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step344176 : Forces 13 101 13 [3,1,0,11,6,9,0,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344177 : Forces 13 101 13 [3,1,12,11,6,9,0,10,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step401608 : Forces 13 101 14 [3,1,0,11,6,9,12,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401609 : Forces 13 101 14 [3,1,13,11,6,9,12,10,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step401610 : Forces 13 101 14 [3,1,0,11,6,9,12,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step344178 : Forces 13 101 13 [3,1,0,11,6,9,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step401608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344179 : Forces 13 101 13 [3,1,0,11,6,9,0,10,8,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step247652 : Forces 13 101 12 [3,1,0,11,6,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step344176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344178⟩, True.intro⟩, True.intro⟩, step344179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344180 : Forces 13 101 13 [3,1,0,0,6,9,11,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431088 : Forces 13 101 15 [3,1,12,0,6,9,11,10,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431089 : Forces 13 101 15 [3,1,12,14,6,9,11,10,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step431090 : Forces 13 101 15 [3,1,12,0,6,9,11,10,8,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step401611 : Forces 13 101 14 [3,1,12,0,6,9,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step431088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344181 : Forces 13 101 13 [3,1,12,0,6,9,11,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step401611
  decide +kernel

theorem step344182 : Forces 13 101 13 [3,1,0,12,6,9,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step344183 : Forces 13 101 13 [3,1,0,0,6,9,11,10,8,12,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step247653 : Forces 13 101 12 [3,1,0,0,6,9,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step344180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344181⟩, step344182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247654 : Forces 13 101 12 [3,1,0,0,6,9,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162178 : Forces 13 101 11 [3,1,0,0,6,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step247650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247651⟩, step247652⟩, True.intro⟩, True.intro⟩, step247653⟩, True.intro⟩, True.intro⟩, step247654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162179 : Forces 13 101 11 [3,1,0,0,6,9,0,0,8,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step96930 : Forces 13 101 10 [3,1,0,0,6,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step162174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162175⟩, step162176⟩, True.intro⟩, True.intro⟩, step162177⟩, step162178⟩, True.intro⟩, step162179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162180 : Forces 13 101 11 [3,1,0,0,6,0,9,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step344184 : Forces 13 101 13 [3,1,10,0,6,0,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step344185 : Forces 13 101 13 [3,1,10,12,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step401612 : Forces 13 101 14 [3,1,10,0,6,12,9,0,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step401613 : Forces 13 101 14 [3,1,10,13,6,12,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step401614 : Forces 13 101 14 [3,1,10,0,6,12,9,13,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step401615 : Forces 13 101 14 [3,1,10,0,6,12,9,0,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step344186 : Forces 13 101 13 [3,1,10,0,6,12,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step401612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401614⟩, True.intro⟩, step401615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401616 : Forces 13 101 14 [3,1,10,0,6,0,9,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step401617 : Forces 13 101 14 [3,1,10,13,6,0,9,12,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step444040 : Forces 13 101 16 [3,1,10,0,6,13,9,12,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444041 : Forces 13 101 16 [3,1,10,15,6,13,9,12,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step444042 : Forces 13 101 16 [3,1,10,0,6,13,9,12,8,15,5,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step431091 : Forces 13 101 15 [3,1,10,0,6,13,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step444040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401618 : Forces 13 101 14 [3,1,10,0,6,13,9,12,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431091
  decide +kernel

theorem step401619 : Forces 13 101 14 [3,1,10,0,6,0,9,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step344187 : Forces 13 101 13 [3,1,10,0,6,0,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step401616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401617⟩, True.intro⟩, step401618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401620 : Forces 13 101 14 [3,1,10,0,6,0,9,0,8,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step401621 : Forces 13 101 14 [3,1,10,13,6,0,9,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step401622 : Forces 13 101 14 [3,1,10,0,6,13,9,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step444043 : Forces 13 101 16 [3,1,10,0,6,0,9,13,8,12,5,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444044 : Forces 13 101 16 [3,1,10,15,6,0,9,13,8,12,5,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step444045 : Forces 13 101 16 [3,1,10,0,6,15,9,13,8,12,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step431092 : Forces 13 101 15 [3,1,10,0,6,0,9,13,8,12,5,2] [] Required := by
  refine splitGap ?_ step444043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444044⟩, True.intro⟩, step444045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401623 : Forces 13 101 14 [3,1,10,0,6,0,9,13,8,12,5,2] [] Required := by
  refine advance 0 3 ?_ step431092
  decide +kernel

theorem step344188 : Forces 13 101 13 [3,1,10,0,6,0,9,0,8,12,5,2] [] Required := by
  refine splitGap ?_ step401620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401621⟩, True.intro⟩, step401622⟩, True.intro⟩, step401623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247655 : Forces 13 101 12 [3,1,10,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step344184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step344185⟩, True.intro⟩, step344186⟩, True.intro⟩, step344187⟩, True.intro⟩, step344188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162181 : Forces 13 101 11 [3,1,10,0,6,0,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step247655
  decide +kernel

theorem step247656 : Forces 13 101 12 [3,1,0,10,6,0,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step247657 : Forces 13 101 12 [3,1,11,10,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step344189 : Forces 13 101 13 [3,1,0,10,6,11,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344190 : Forces 13 101 13 [3,1,12,10,6,11,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step344191 : Forces 13 101 13 [3,1,0,10,6,11,9,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step344192 : Forces 13 101 13 [3,1,0,10,6,11,9,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step247658 : Forces 13 101 12 [3,1,0,10,6,11,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step344189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344191⟩, True.intro⟩, step344192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344193 : Forces 13 101 13 [3,1,0,10,6,0,9,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step344194 : Forces 13 101 13 [3,1,12,10,6,0,9,11,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step344195 : Forces 13 101 13 [3,1,0,10,6,12,9,11,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344196 : Forces 13 101 13 [3,1,0,10,6,0,9,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step247659 : Forces 13 101 12 [3,1,0,10,6,0,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step344193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344194⟩, True.intro⟩, True.intro⟩, step344195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247660 : Forces 13 101 12 [3,1,0,10,6,0,9,0,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162182 : Forces 13 101 11 [3,1,0,10,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step247656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247657⟩, True.intro⟩, True.intro⟩, step247658⟩, True.intro⟩, step247659⟩, True.intro⟩, step247660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247661 : Forces 13 101 12 [3,1,0,0,6,10,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step401624 : Forces 13 101 14 [3,1,11,0,6,10,9,0,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step401625 : Forces 13 101 14 [3,1,11,13,6,10,9,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step431093 : Forces 13 101 15 [3,1,11,0,6,10,9,13,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431094 : Forces 13 101 15 [3,1,11,14,6,10,9,13,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step431095 : Forces 13 101 15 [3,1,11,0,6,10,9,13,8,14,5,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step401626 : Forces 13 101 14 [3,1,11,0,6,10,9,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step431093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431096 : Forces 13 101 15 [3,1,11,0,6,10,9,0,8,13,5,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step431097 : Forces 13 101 15 [3,1,11,14,6,10,9,0,8,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step450482 : Forces 13 101 18 [3,1,11,0,6,10,9,14,8,13,5,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450483 : Forces 13 101 18 [3,1,11,17,6,10,9,14,8,13,5,2] [] Required := by
  refine collision 2 4 8 12 28 ?_
  decide +kernel

theorem step449087 : Forces 13 101 17 [3,1,11,0,6,10,9,14,8,13,5,2] [] Required := by
  refine splitGap ?_ step450482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444046 : Forces 13 101 16 [3,1,11,0,6,10,9,14,8,13,5,2] [] Required := by
  refine advance 4 6 ?_ step449087
  decide +kernel

theorem step431098 : Forces 13 101 15 [3,1,11,0,6,10,9,14,8,13,5,2] [] Required := by
  refine advance 0 3 ?_ step444046
  decide +kernel

theorem step401627 : Forces 13 101 14 [3,1,11,0,6,10,9,0,8,13,5,2] [] Required := by
  refine splitGap ?_ step431096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344197 : Forces 13 101 13 [3,1,11,0,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step401624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401626⟩, True.intro⟩, step401627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247662 : Forces 13 101 12 [3,1,11,0,6,10,9,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344197
  decide +kernel

theorem step344198 : Forces 13 101 13 [3,1,0,11,6,10,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344199 : Forces 13 101 13 [3,1,12,11,6,10,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step401628 : Forces 13 101 14 [3,1,0,11,6,10,9,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401629 : Forces 13 101 14 [3,1,13,11,6,10,9,12,8,0,5,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step401630 : Forces 13 101 14 [3,1,0,11,6,10,9,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step344200 : Forces 13 101 13 [3,1,0,11,6,10,9,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step401628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344201 : Forces 13 101 13 [3,1,0,11,6,10,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step247663 : Forces 13 101 12 [3,1,0,11,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step344198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344200⟩, True.intro⟩, step344201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247664 : Forces 13 101 12 [3,1,0,0,6,10,9,11,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step247665 : Forces 13 101 12 [3,1,0,0,6,10,9,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162183 : Forces 13 101 11 [3,1,0,0,6,10,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step247661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247662⟩, step247663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247664⟩, True.intro⟩, step247665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247666 : Forces 13 101 12 [3,1,0,0,6,0,9,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step401631 : Forces 13 101 14 [3,1,11,0,6,0,9,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step401632 : Forces 13 101 14 [3,1,11,13,6,0,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step401633 : Forces 13 101 14 [3,1,11,0,6,13,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step401634 : Forces 13 101 14 [3,1,11,0,6,0,9,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step344202 : Forces 13 101 13 [3,1,11,0,6,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step401631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401632⟩, True.intro⟩, step401633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247667 : Forces 13 101 12 [3,1,11,0,6,0,9,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344202
  decide +kernel

theorem step344203 : Forces 13 101 13 [3,1,0,11,6,0,9,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step344204 : Forces 13 101 13 [3,1,12,11,6,0,9,10,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step344205 : Forces 13 101 13 [3,1,0,11,6,12,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step344206 : Forces 13 101 13 [3,1,0,11,6,0,9,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247668 : Forces 13 101 12 [3,1,0,11,6,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step344203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344204⟩, True.intro⟩, True.intro⟩, step344205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344207 : Forces 13 101 13 [3,1,0,0,6,11,9,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431099 : Forces 13 101 15 [3,1,12,0,6,11,9,10,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431100 : Forces 13 101 15 [3,1,12,14,6,11,9,10,8,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step431101 : Forces 13 101 15 [3,1,12,0,6,11,9,10,8,14,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step401635 : Forces 13 101 14 [3,1,12,0,6,11,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step431099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344208 : Forces 13 101 13 [3,1,12,0,6,11,9,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step401635
  decide +kernel

theorem step344209 : Forces 13 101 13 [3,1,0,12,6,11,9,10,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step344210 : Forces 13 101 13 [3,1,0,0,6,11,9,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step247669 : Forces 13 101 12 [3,1,0,0,6,11,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step344207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344208⟩, step344209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247670 : Forces 13 101 12 [3,1,0,0,6,0,9,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162184 : Forces 13 101 11 [3,1,0,0,6,0,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step247666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247667⟩, step247668⟩, True.intro⟩, step247669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247671 : Forces 13 101 12 [3,1,0,0,6,0,9,0,8,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step247672 : Forces 13 101 12 [3,1,11,0,6,0,9,0,8,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step247673 : Forces 13 101 12 [3,1,0,11,6,0,9,0,8,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step247674 : Forces 13 101 12 [3,1,0,0,6,11,9,0,8,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step344211 : Forces 13 101 13 [3,1,0,0,6,0,9,11,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step344212 : Forces 13 101 13 [3,1,12,0,6,0,9,11,8,10,5,2] [] Required := by
  refine priced 10001 [(1429,p 0x3c631458841842082102),(1428,p 0x3c63142908)] ?_
  decide +kernel

theorem step344213 : Forces 13 101 13 [3,1,0,12,6,0,9,11,8,10,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step344214 : Forces 13 101 13 [3,1,0,0,6,12,9,11,8,10,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step247675 : Forces 13 101 12 [3,1,0,0,6,0,9,11,8,10,5,2] [] Required := by
  refine splitGap ?_ step344211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344212⟩, step344213⟩, True.intro⟩, step344214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162185 : Forces 13 101 11 [3,1,0,0,6,0,9,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step247671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247672⟩, step247673⟩, True.intro⟩, step247674⟩, True.intro⟩, step247675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96931 : Forces 13 101 10 [3,1,0,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step162180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162181⟩, step162182⟩, True.intro⟩, step162183⟩, True.intro⟩, step162184⟩, True.intro⟩, step162185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162186 : Forces 13 101 11 [3,1,0,0,6,0,0,9,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step344215 : Forces 13 101 13 [3,1,10,0,6,0,0,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step344216 : Forces 13 101 13 [3,1,10,12,6,0,0,9,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step401636 : Forces 13 101 14 [3,1,10,0,6,12,0,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step401637 : Forces 13 101 14 [3,1,10,13,6,12,0,9,8,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c52452904c739839ca),(2857,p 0x39ce)] ?_
  decide +kernel

theorem step444047 : Forces 13 101 16 [3,1,10,0,6,12,13,9,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444048 : Forces 13 101 16 [3,1,10,15,6,12,13,9,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step444049 : Forces 13 101 16 [3,1,10,0,6,12,13,9,8,15,5,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step431102 : Forces 13 101 15 [3,1,10,0,6,12,13,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step444047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401638 : Forces 13 101 14 [3,1,10,0,6,12,13,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431102
  decide +kernel

theorem step401639 : Forces 13 101 14 [3,1,10,0,6,12,0,9,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step344217 : Forces 13 101 13 [3,1,10,0,6,12,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step401636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401637⟩, True.intro⟩, True.intro⟩, step401638⟩, True.intro⟩, True.intro⟩, step401639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401640 : Forces 13 101 14 [3,1,10,0,6,0,12,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step401641 : Forces 13 101 14 [3,1,10,13,6,0,12,9,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step444050 : Forces 13 101 16 [3,1,10,0,6,13,12,9,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444051 : Forces 13 101 16 [3,1,10,15,6,13,12,9,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step449088 : Forces 13 101 17 [3,1,10,0,6,13,12,9,8,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449089 : Forces 13 101 17 [3,1,10,16,6,13,12,9,8,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step444052 : Forces 13 101 16 [3,1,10,0,6,13,12,9,8,15,5,2] [] Required := by
  refine splitGap ?_ step449088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431103 : Forces 13 101 15 [3,1,10,0,6,13,12,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step444050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401642 : Forces 13 101 14 [3,1,10,0,6,13,12,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431103
  decide +kernel

theorem step401643 : Forces 13 101 14 [3,1,10,0,6,0,12,9,8,13,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step344218 : Forces 13 101 13 [3,1,10,0,6,0,12,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step401640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401641⟩, True.intro⟩, step401642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344219 : Forces 13 101 13 [3,1,10,0,6,0,0,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step247676 : Forces 13 101 12 [3,1,10,0,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step344215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step344216⟩, True.intro⟩, step344217⟩, step344218⟩, True.intro⟩, True.intro⟩, step344219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162187 : Forces 13 101 11 [3,1,10,0,6,0,0,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step247676
  decide +kernel

theorem step247677 : Forces 13 101 12 [3,1,0,10,6,0,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step247678 : Forces 13 101 12 [3,1,11,10,6,0,0,9,8,0,5,2] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step247679 : Forces 13 101 12 [3,1,0,10,6,11,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step344220 : Forces 13 101 13 [3,1,0,10,6,0,11,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step344221 : Forces 13 101 13 [3,1,12,10,6,0,11,9,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step344222 : Forces 13 101 13 [3,1,0,10,6,12,11,9,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344223 : Forces 13 101 13 [3,1,0,10,6,0,11,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step247680 : Forces 13 101 12 [3,1,0,10,6,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step344220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344221⟩, True.intro⟩, True.intro⟩, step344222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247681 : Forces 13 101 12 [3,1,0,10,6,0,0,9,8,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step162188 : Forces 13 101 11 [3,1,0,10,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step247677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247678⟩, True.intro⟩, True.intro⟩, step247679⟩, step247680⟩, True.intro⟩, True.intro⟩, step247681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247682 : Forces 13 101 12 [3,1,0,0,6,10,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step401644 : Forces 13 101 14 [3,1,11,0,6,10,0,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step431104 : Forces 13 101 15 [3,1,11,13,6,10,0,9,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431105 : Forces 13 101 15 [3,1,11,13,6,10,14,9,8,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step431106 : Forces 13 101 15 [3,1,11,13,6,10,0,9,8,14,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step401645 : Forces 13 101 14 [3,1,11,13,6,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step431104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431105⟩, True.intro⟩, True.intro⟩, step431106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431107 : Forces 13 101 15 [3,1,11,0,6,10,13,9,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431108 : Forces 13 101 15 [3,1,11,14,6,10,13,9,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step431109 : Forces 13 101 15 [3,1,11,0,6,10,13,9,8,14,5,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step401646 : Forces 13 101 14 [3,1,11,0,6,10,13,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step431107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401647 : Forces 13 101 14 [3,1,11,0,6,10,0,9,8,13,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x839c2908),(3334,p 0x739c2108)] ?_
  decide +kernel

theorem step344224 : Forces 13 101 13 [3,1,11,0,6,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step401644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401645⟩, True.intro⟩, True.intro⟩, step401646⟩, True.intro⟩, True.intro⟩, step401647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247683 : Forces 13 101 12 [3,1,11,0,6,10,0,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344224
  decide +kernel

theorem step247684 : Forces 13 101 12 [3,1,0,11,6,10,0,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step344225 : Forces 13 101 13 [3,1,0,0,6,10,11,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344226 : Forces 13 101 13 [3,1,12,0,6,10,11,9,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step344227 : Forces 13 101 13 [3,1,0,12,6,10,11,9,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344228 : Forces 13 101 13 [3,1,0,0,6,10,11,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step247685 : Forces 13 101 12 [3,1,0,0,6,10,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step344225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344226⟩, step344227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247686 : Forces 13 101 12 [3,1,0,0,6,10,0,9,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162189 : Forces 13 101 11 [3,1,0,0,6,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step247682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247683⟩, step247684⟩, True.intro⟩, True.intro⟩, step247685⟩, True.intro⟩, True.intro⟩, step247686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247687 : Forces 13 101 12 [3,1,0,0,6,0,10,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step401648 : Forces 13 101 14 [3,1,11,0,6,0,10,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step401649 : Forces 13 101 14 [3,1,11,13,6,0,10,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step401650 : Forces 13 101 14 [3,1,11,0,6,13,10,9,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step431110 : Forces 13 101 15 [3,1,11,0,6,0,10,9,8,13,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step431111 : Forces 13 101 15 [3,1,11,14,6,0,10,9,8,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step431112 : Forces 13 101 15 [3,1,11,0,6,14,10,9,8,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step401651 : Forces 13 101 14 [3,1,11,0,6,0,10,9,8,13,5,2] [] Required := by
  refine splitGap ?_ step431110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431111⟩, True.intro⟩, step431112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344229 : Forces 13 101 13 [3,1,11,0,6,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step401648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401649⟩, True.intro⟩, step401650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247688 : Forces 13 101 12 [3,1,11,0,6,0,10,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344229
  decide +kernel

theorem step247689 : Forces 13 101 12 [3,1,0,11,6,0,10,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step247690 : Forces 13 101 12 [3,1,0,0,6,11,10,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step247691 : Forces 13 101 12 [3,1,0,0,6,0,10,9,8,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162190 : Forces 13 101 11 [3,1,0,0,6,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step247687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step247688⟩, step247689⟩, True.intro⟩, step247690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step247691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162191 : Forces 13 101 11 [3,1,0,0,6,0,0,9,8,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step96932 : Forces 13 101 10 [3,1,0,0,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step162186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162187⟩, step162188⟩, True.intro⟩, step162189⟩, step162190⟩, True.intro⟩, True.intro⟩, step162191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162192 : Forces 13 101 11 [3,1,0,0,6,0,0,0,8,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step162193 : Forces 13 101 11 [3,1,10,0,6,0,0,0,8,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step162194 : Forces 13 101 11 [3,1,0,10,6,0,0,0,8,9,5,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step162195 : Forces 13 101 11 [3,1,0,0,6,10,0,0,8,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step162196 : Forces 13 101 11 [3,1,0,0,6,0,10,0,8,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step162197 : Forces 13 101 11 [3,1,0,0,6,0,0,10,8,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step96933 : Forces 13 101 10 [3,1,0,0,6,0,0,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step162192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162193⟩, step162194⟩, True.intro⟩, step162195⟩, step162196⟩, step162197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47205 : Forces 13 101 9 [3,1,0,0,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step96927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96928⟩, step96929⟩, True.intro⟩, step96930⟩, step96931⟩, step96932⟩, True.intro⟩, step96933⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
