import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23376 : Forces 13 101 9 [1,2,0,0,5,0,0,0,7,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step23377 : Forces 13 101 9 [1,2,8,0,5,0,0,0,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step52266 : Forces 13 101 10 [1,2,0,8,5,0,0,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step52267 : Forces 13 101 10 [1,2,9,8,5,0,0,0,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step169149 : Forces 13 101 12 [1,2,0,8,5,9,0,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step169150 : Forces 13 101 12 [1,2,11,8,5,9,0,0,7,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step256650 : Forces 13 101 13 [1,2,0,8,5,9,11,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256651 : Forces 13 101 13 [1,2,12,8,5,9,11,0,7,0,6,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step256652 : Forces 13 101 13 [1,2,0,8,5,9,11,12,7,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step256653 : Forces 13 101 13 [1,2,0,8,5,9,11,0,7,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step169151 : Forces 13 101 12 [1,2,0,8,5,9,11,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step256650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256652⟩, True.intro⟩, step256653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169152 : Forces 13 101 12 [1,2,0,8,5,9,0,11,7,0,6,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step256654 : Forces 13 101 13 [1,2,0,8,5,9,0,0,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step256655 : Forces 13 101 13 [1,2,12,8,5,9,0,0,7,11,6,4] [] Required := by
  refine collision 0 5 8 12 28 ?_
  decide +kernel

theorem step256656 : Forces 13 101 13 [1,2,0,8,5,9,12,0,7,11,6,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step256657 : Forces 13 101 13 [1,2,0,8,5,9,0,12,7,11,6,4] [] Required := by
  refine priced 9997 [(833,p 0xa92730839439c834618830c2),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step169153 : Forces 13 101 12 [1,2,0,8,5,9,0,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step256654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256656⟩, step256657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103232 : Forces 13 101 11 [1,2,0,8,5,9,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step169149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169151⟩, step169152⟩, True.intro⟩, step169153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52268 : Forces 13 101 10 [1,2,0,8,5,9,0,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103232
  decide +kernel

theorem step169154 : Forces 13 101 12 [1,2,0,8,5,0,9,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step169155 : Forces 13 101 12 [1,2,11,8,5,0,9,0,7,0,6,4] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step256658 : Forces 13 101 13 [1,2,0,8,5,11,9,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256659 : Forces 13 101 13 [1,2,12,8,5,11,9,0,7,0,6,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step256660 : Forces 13 101 13 [1,2,0,8,5,11,9,12,7,0,6,4] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step256661 : Forces 13 101 13 [1,2,0,8,5,11,9,0,7,12,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step169156 : Forces 13 101 12 [1,2,0,8,5,11,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step256658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256660⟩, True.intro⟩, step256661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169157 : Forces 13 101 12 [1,2,0,8,5,0,9,11,7,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step256662 : Forces 13 101 13 [1,2,0,8,5,0,9,0,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256663 : Forces 13 101 13 [1,2,12,8,5,0,9,0,7,11,6,4] [] Required := by
  refine collision 0 5 8 12 28 ?_
  decide +kernel

theorem step256664 : Forces 13 101 13 [1,2,0,8,5,12,9,0,7,11,6,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step256665 : Forces 13 101 13 [1,2,0,8,5,0,9,12,7,11,6,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step169158 : Forces 13 101 12 [1,2,0,8,5,0,9,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step256662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256663⟩, True.intro⟩, True.intro⟩, step256664⟩, True.intro⟩, step256665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103233 : Forces 13 101 11 [1,2,0,8,5,0,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step169154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169155⟩, True.intro⟩, True.intro⟩, step169156⟩, True.intro⟩, step169157⟩, True.intro⟩, step169158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52269 : Forces 13 101 10 [1,2,0,8,5,0,9,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103233
  decide +kernel

theorem step52270 : Forces 13 101 10 [1,2,0,8,5,0,0,9,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step169159 : Forces 13 101 12 [1,2,0,8,5,0,0,0,7,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step169160 : Forces 13 101 12 [1,2,11,8,5,0,0,0,7,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step169161 : Forces 13 101 12 [1,2,0,8,5,11,0,0,7,9,6,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step256666 : Forces 13 101 13 [1,2,0,8,5,0,11,0,7,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256667 : Forces 13 101 13 [1,2,12,8,5,0,11,0,7,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step404576 : Forces 13 101 15 [1,2,0,8,5,12,11,0,7,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step404577 : Forces 13 101 15 [1,2,14,8,5,12,11,0,7,9,6,4] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step404578 : Forces 13 101 15 [1,2,0,8,5,12,11,14,7,9,6,4] [] Required := by
  refine collision 3 7 7 11 36 ?_
  decide +kernel

theorem step350407 : Forces 13 101 14 [1,2,0,8,5,12,11,0,7,9,6,4] [] Required := by
  refine splitGap ?_ step404576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256668 : Forces 13 101 13 [1,2,0,8,5,12,11,0,7,9,6,4] [] Required := by
  refine advance 3 5 ?_ step350407
  decide +kernel

theorem step256669 : Forces 13 101 13 [1,2,0,8,5,0,11,12,7,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step169162 : Forces 13 101 12 [1,2,0,8,5,0,11,0,7,9,6,4] [] Required := by
  refine splitGap ?_ step256666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256667⟩, True.intro⟩, True.intro⟩, step256668⟩, True.intro⟩, step256669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169163 : Forces 13 101 12 [1,2,0,8,5,0,0,11,7,9,6,4] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2)] ?_
  decide +kernel

theorem step103234 : Forces 13 101 11 [1,2,0,8,5,0,0,0,7,9,6,4] [] Required := by
  refine splitGap ?_ step169159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169160⟩, True.intro⟩, True.intro⟩, step169161⟩, step169162⟩, step169163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52271 : Forces 13 101 10 [1,2,0,8,5,0,0,0,7,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103234
  decide +kernel

theorem step23378 : Forces 13 101 9 [1,2,0,8,5,0,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step52266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52267⟩, True.intro⟩, True.intro⟩, step52268⟩, step52269⟩, step52270⟩, True.intro⟩, step52271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52272 : Forces 13 101 10 [1,2,0,0,5,8,0,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step52273 : Forces 13 101 10 [1,2,9,0,5,8,0,0,7,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step169164 : Forces 13 101 12 [1,2,0,9,5,8,0,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step169165 : Forces 13 101 12 [1,2,11,9,5,8,0,0,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step256670 : Forces 13 101 13 [1,2,0,9,5,8,11,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256671 : Forces 13 101 13 [1,2,12,9,5,8,11,0,7,0,6,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step256672 : Forces 13 101 13 [1,2,0,9,5,8,11,12,7,0,6,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step256673 : Forces 13 101 13 [1,2,0,9,5,8,11,0,7,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step169166 : Forces 13 101 12 [1,2,0,9,5,8,11,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step256670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256672⟩, True.intro⟩, step256673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169167 : Forces 13 101 12 [1,2,0,9,5,8,0,11,7,0,6,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step256674 : Forces 13 101 13 [1,2,0,9,5,8,0,0,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step256675 : Forces 13 101 13 [1,2,12,9,5,8,0,0,7,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step432475 : Forces 13 101 16 [1,2,0,9,5,8,12,0,7,11,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step432476 : Forces 13 101 16 [1,2,15,9,5,8,12,0,7,11,6,4] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step432477 : Forces 13 101 16 [1,2,0,9,5,8,12,15,7,11,6,4] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step404579 : Forces 13 101 15 [1,2,0,9,5,8,12,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step432475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350408 : Forces 13 101 14 [1,2,0,9,5,8,12,0,7,11,6,4] [] Required := by
  refine advance 3 5 ?_ step404579
  decide +kernel

theorem step256676 : Forces 13 101 13 [1,2,0,9,5,8,12,0,7,11,6,4] [] Required := by
  refine advance 4 6 ?_ step350408
  decide +kernel

theorem step432478 : Forces 13 101 16 [1,2,0,9,5,8,0,12,7,11,6,4] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step432479 : Forces 13 101 16 [1,2,15,9,5,8,0,12,7,11,6,4] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step432480 : Forces 13 101 16 [1,2,0,9,5,8,15,12,7,11,6,4] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step404580 : Forces 13 101 15 [1,2,0,9,5,8,0,12,7,11,6,4] [] Required := by
  refine splitGap ?_ step432478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350409 : Forces 13 101 14 [1,2,0,9,5,8,0,12,7,11,6,4] [] Required := by
  refine advance 3 5 ?_ step404580
  decide +kernel

theorem step256677 : Forces 13 101 13 [1,2,0,9,5,8,0,12,7,11,6,4] [] Required := by
  refine advance 4 6 ?_ step350409
  decide +kernel

theorem step169168 : Forces 13 101 12 [1,2,0,9,5,8,0,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step256674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256676⟩, step256677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103235 : Forces 13 101 11 [1,2,0,9,5,8,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step169164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169166⟩, step169167⟩, True.intro⟩, step169168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52274 : Forces 13 101 10 [1,2,0,9,5,8,0,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103235
  decide +kernel

theorem step169169 : Forces 13 101 12 [1,2,0,0,5,8,9,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169170 : Forces 13 101 12 [1,2,11,0,5,8,9,0,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step256678 : Forces 13 101 13 [1,2,0,11,5,8,9,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256679 : Forces 13 101 13 [1,2,12,11,5,8,9,0,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step256680 : Forces 13 101 13 [1,2,0,11,5,8,9,12,7,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step256681 : Forces 13 101 13 [1,2,0,11,5,8,9,0,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169171 : Forces 13 101 12 [1,2,0,11,5,8,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step256678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256680⟩, True.intro⟩, step256681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256682 : Forces 13 101 13 [1,2,0,0,5,8,9,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444593 : Forces 13 101 17 [1,2,12,0,5,8,9,11,7,0,6,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444594 : Forces 13 101 17 [1,2,12,16,5,8,9,11,7,0,6,4] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step444595 : Forces 13 101 17 [1,2,12,0,5,8,9,11,7,16,6,4] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step432481 : Forces 13 101 16 [1,2,12,0,5,8,9,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step444593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404581 : Forces 13 101 15 [1,2,12,0,5,8,9,11,7,0,6,4] [] Required := by
  refine advance 0 3 ?_ step432481
  decide +kernel

theorem step350410 : Forces 13 101 14 [1,2,12,0,5,8,9,11,7,0,6,4] [] Required := by
  refine advance 1 3 ?_ step404581
  decide +kernel

theorem step256683 : Forces 13 101 13 [1,2,12,0,5,8,9,11,7,0,6,4] [] Required := by
  refine advance 4 6 ?_ step350410
  decide +kernel

theorem step256684 : Forces 13 101 13 [1,2,0,12,5,8,9,11,7,0,6,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step256685 : Forces 13 101 13 [1,2,0,0,5,8,9,11,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169172 : Forces 13 101 12 [1,2,0,0,5,8,9,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step256682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256683⟩, step256684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169173 : Forces 13 101 12 [1,2,0,0,5,8,9,0,7,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step103236 : Forces 13 101 11 [1,2,0,0,5,8,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step169169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169170⟩, step169171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169172⟩, True.intro⟩, step169173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52275 : Forces 13 101 10 [1,2,0,0,5,8,9,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103236
  decide +kernel

theorem step169174 : Forces 13 101 12 [1,2,0,0,5,8,0,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step169175 : Forces 13 101 12 [1,2,11,0,5,8,0,9,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step169176 : Forces 13 101 12 [1,2,0,11,5,8,0,9,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step256686 : Forces 13 101 13 [1,2,0,0,5,8,11,9,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step449285 : Forces 13 101 18 [1,2,12,0,5,8,11,9,7,0,6,4] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449286 : Forces 13 101 18 [1,2,12,17,5,8,11,9,7,0,6,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e)] ?_
  decide +kernel

theorem step449287 : Forces 13 101 18 [1,2,12,0,5,8,11,9,7,17,6,4] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step444596 : Forces 13 101 17 [1,2,12,0,5,8,11,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step449285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432482 : Forces 13 101 16 [1,2,12,0,5,8,11,9,7,0,6,4] [] Required := by
  refine advance 7 9 ?_ step444596
  decide +kernel

theorem step404582 : Forces 13 101 15 [1,2,12,0,5,8,11,9,7,0,6,4] [] Required := by
  refine advance 0 3 ?_ step432482
  decide +kernel

theorem step350411 : Forces 13 101 14 [1,2,12,0,5,8,11,9,7,0,6,4] [] Required := by
  refine advance 1 3 ?_ step404582
  decide +kernel

theorem step256687 : Forces 13 101 13 [1,2,12,0,5,8,11,9,7,0,6,4] [] Required := by
  refine advance 4 6 ?_ step350411
  decide +kernel

theorem step256688 : Forces 13 101 13 [1,2,0,12,5,8,11,9,7,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step256689 : Forces 13 101 13 [1,2,0,0,5,8,11,9,7,12,6,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step169177 : Forces 13 101 12 [1,2,0,0,5,8,11,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step256686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256687⟩, step256688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256690 : Forces 13 101 13 [1,2,0,0,5,8,0,9,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step256691 : Forces 13 101 13 [1,2,12,0,5,8,0,9,7,11,6,4] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step256692 : Forces 13 101 13 [1,2,0,12,5,8,0,9,7,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step256693 : Forces 13 101 13 [1,2,0,0,5,8,12,9,7,11,6,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step169178 : Forces 13 101 12 [1,2,0,0,5,8,0,9,7,11,6,4] [] Required := by
  refine splitGap ?_ step256690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256691⟩, step256692⟩, True.intro⟩, True.intro⟩, step256693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103237 : Forces 13 101 11 [1,2,0,0,5,8,0,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step169174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169175⟩, step169176⟩, True.intro⟩, True.intro⟩, step169177⟩, True.intro⟩, True.intro⟩, step169178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52276 : Forces 13 101 10 [1,2,0,0,5,8,0,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103237
  decide +kernel

theorem step52277 : Forces 13 101 10 [1,2,0,0,5,8,0,0,7,9,6,4] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step23379 : Forces 13 101 9 [1,2,0,0,5,8,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step52272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52273⟩, step52274⟩, True.intro⟩, True.intro⟩, step52275⟩, step52276⟩, True.intro⟩, step52277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52278 : Forces 13 101 10 [1,2,0,0,5,0,8,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step52279 : Forces 13 101 10 [1,2,9,0,5,0,8,0,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x1931492a4a0e44731468a41852082902),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step169179 : Forces 13 101 12 [1,2,0,9,5,0,8,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step169180 : Forces 13 101 12 [1,2,11,9,5,0,8,0,7,0,6,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step256694 : Forces 13 101 13 [1,2,0,9,5,11,8,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256695 : Forces 13 101 13 [1,2,12,9,5,11,8,0,7,0,6,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step256696 : Forces 13 101 13 [1,2,0,9,5,11,8,12,7,0,6,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step256697 : Forces 13 101 13 [1,2,0,9,5,11,8,0,7,12,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step169181 : Forces 13 101 12 [1,2,0,9,5,11,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step256694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256696⟩, True.intro⟩, step256697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169182 : Forces 13 101 12 [1,2,0,9,5,0,8,11,7,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step256698 : Forces 13 101 13 [1,2,0,9,5,0,8,0,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256699 : Forces 13 101 13 [1,2,12,9,5,0,8,0,7,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step256700 : Forces 13 101 13 [1,2,0,9,5,12,8,0,7,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step256701 : Forces 13 101 13 [1,2,0,9,5,0,8,12,7,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step169183 : Forces 13 101 12 [1,2,0,9,5,0,8,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step256698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256699⟩, True.intro⟩, True.intro⟩, step256700⟩, True.intro⟩, step256701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103238 : Forces 13 101 11 [1,2,0,9,5,0,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step169179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169180⟩, True.intro⟩, True.intro⟩, step169181⟩, True.intro⟩, step169182⟩, True.intro⟩, step169183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52280 : Forces 13 101 10 [1,2,0,9,5,0,8,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103238
  decide +kernel

theorem step169184 : Forces 13 101 12 [1,2,0,0,5,9,8,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step169185 : Forces 13 101 12 [1,2,11,0,5,9,8,0,7,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step256702 : Forces 13 101 13 [1,2,0,11,5,9,8,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256703 : Forces 13 101 13 [1,2,12,11,5,9,8,0,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step256704 : Forces 13 101 13 [1,2,0,11,5,9,8,12,7,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step256705 : Forces 13 101 13 [1,2,0,11,5,9,8,0,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169186 : Forces 13 101 12 [1,2,0,11,5,9,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step256702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256704⟩, True.intro⟩, step256705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256706 : Forces 13 101 13 [1,2,0,0,5,9,8,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step256707 : Forces 13 101 13 [1,2,12,0,5,9,8,11,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step256708 : Forces 13 101 13 [1,2,0,12,5,9,8,11,7,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step256709 : Forces 13 101 13 [1,2,0,0,5,9,8,11,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step169187 : Forces 13 101 12 [1,2,0,0,5,9,8,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step256706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256707⟩, step256708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169188 : Forces 13 101 12 [1,2,0,0,5,9,8,0,7,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step103239 : Forces 13 101 11 [1,2,0,0,5,9,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step169184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169185⟩, step169186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169187⟩, True.intro⟩, step169188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52281 : Forces 13 101 10 [1,2,0,0,5,9,8,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103239
  decide +kernel

theorem step169189 : Forces 13 101 12 [1,2,0,0,5,0,8,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step256710 : Forces 13 101 13 [1,2,11,0,5,0,8,9,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step256711 : Forces 13 101 13 [1,2,11,12,5,0,8,9,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step256712 : Forces 13 101 13 [1,2,11,0,5,12,8,9,7,0,6,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step256713 : Forces 13 101 13 [1,2,11,0,5,0,8,9,7,12,6,4] [] Required := by
  refine priced 11 [(1,p 0x4c831468a41852082902),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step169190 : Forces 13 101 12 [1,2,11,0,5,0,8,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step256710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step256711⟩, True.intro⟩, step256712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169191 : Forces 13 101 12 [1,2,0,11,5,0,8,9,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step169192 : Forces 13 101 12 [1,2,0,0,5,11,8,9,7,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step169193 : Forces 13 101 12 [1,2,0,0,5,0,8,9,7,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step103240 : Forces 13 101 11 [1,2,0,0,5,0,8,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step169189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169190⟩, step169191⟩, True.intro⟩, step169192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52282 : Forces 13 101 10 [1,2,0,0,5,0,8,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103240
  decide +kernel

theorem step169194 : Forces 13 101 12 [1,2,0,0,5,0,8,0,7,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step169195 : Forces 13 101 12 [1,2,11,0,5,0,8,0,7,9,6,4] [] Required := by
  refine priced 10001 [(435,p 0x2a4a0e3c731458a41852082902),(435,p 0x26420e3c731458841842082102),(2173,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step169196 : Forces 13 101 12 [1,2,0,11,5,0,8,0,7,9,6,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step169197 : Forces 13 101 12 [1,2,0,0,5,11,8,0,7,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step169198 : Forces 13 101 12 [1,2,0,0,5,0,8,11,7,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step103241 : Forces 13 101 11 [1,2,0,0,5,0,8,0,7,9,6,4] [] Required := by
  refine splitGap ?_ step169194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169195⟩, step169196⟩, True.intro⟩, step169197⟩, True.intro⟩, step169198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52283 : Forces 13 101 10 [1,2,0,0,5,0,8,0,7,9,6,4] [] Required := by
  refine advance 10 12 ?_ step103241
  decide +kernel

theorem step23380 : Forces 13 101 9 [1,2,0,0,5,0,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step52278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52279⟩, step52280⟩, True.intro⟩, step52281⟩, True.intro⟩, step52282⟩, True.intro⟩, step52283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52284 : Forces 13 101 10 [1,2,0,0,5,0,0,8,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step52285 : Forces 13 101 10 [1,2,9,0,5,0,0,8,7,0,6,4] [] Required := by
  refine priced 10001 [(455,p 0x19314918a4154c831468a41852082902),(454,p 0x19314916a41344731468a41852082902),(1364,p 0x14a5113463142108),(454,p 0x14a50f3463142108)] ?_
  decide +kernel

theorem step52286 : Forces 13 101 10 [1,2,0,9,5,0,0,8,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step169199 : Forces 13 101 12 [1,2,0,0,5,9,0,8,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step169200 : Forces 13 101 12 [1,2,11,0,5,9,0,8,7,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step256714 : Forces 13 101 13 [1,2,0,11,5,9,0,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step256715 : Forces 13 101 13 [1,2,12,11,5,9,0,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256716 : Forces 13 101 13 [1,2,0,11,5,9,12,8,7,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step256717 : Forces 13 101 13 [1,2,0,11,5,9,0,8,7,12,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step169201 : Forces 13 101 12 [1,2,0,11,5,9,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step256714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256716⟩, True.intro⟩, True.intro⟩, step256717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256718 : Forces 13 101 13 [1,2,0,0,5,9,11,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step256719 : Forces 13 101 13 [1,2,12,0,5,9,11,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256720 : Forces 13 101 13 [1,2,0,12,5,9,11,8,7,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step256721 : Forces 13 101 13 [1,2,0,0,5,9,11,8,7,12,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step169202 : Forces 13 101 12 [1,2,0,0,5,9,11,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step256718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256719⟩, step256720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256722 : Forces 13 101 13 [1,2,0,0,5,9,0,8,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step256723 : Forces 13 101 13 [1,2,12,0,5,9,0,8,7,11,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256724 : Forces 13 101 13 [1,2,0,12,5,9,0,8,7,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step256725 : Forces 13 101 13 [1,2,0,0,5,9,12,8,7,11,6,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step169203 : Forces 13 101 12 [1,2,0,0,5,9,0,8,7,11,6,4] [] Required := by
  refine splitGap ?_ step256722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256723⟩, step256724⟩, True.intro⟩, True.intro⟩, step256725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103242 : Forces 13 101 11 [1,2,0,0,5,9,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step169199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169200⟩, step169201⟩, True.intro⟩, True.intro⟩, step169202⟩, True.intro⟩, True.intro⟩, step169203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52287 : Forces 13 101 10 [1,2,0,0,5,9,0,8,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103242
  decide +kernel

theorem step169204 : Forces 13 101 12 [1,2,0,0,5,0,9,8,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step256726 : Forces 13 101 13 [1,2,11,0,5,0,9,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step256727 : Forces 13 101 13 [1,2,11,12,5,0,9,8,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step256728 : Forces 13 101 13 [1,2,11,0,5,12,9,8,7,0,6,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step256729 : Forces 13 101 13 [1,2,11,0,5,0,9,8,7,12,6,4] [] Required := by
  refine priced 11 [(1,p 0x4c831468a41852082902),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step169205 : Forces 13 101 12 [1,2,11,0,5,0,9,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step256726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step256727⟩, True.intro⟩, step256728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169206 : Forces 13 101 12 [1,2,0,11,5,0,9,8,7,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step256730 : Forces 13 101 13 [1,2,0,0,5,11,9,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step256731 : Forces 13 101 13 [1,2,12,0,5,11,9,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256732 : Forces 13 101 13 [1,2,0,12,5,11,9,8,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step256733 : Forces 13 101 13 [1,2,0,0,5,11,9,8,7,12,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step169207 : Forces 13 101 12 [1,2,0,0,5,11,9,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step256730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256731⟩, step256732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169208 : Forces 13 101 12 [1,2,0,0,5,0,9,8,7,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step103243 : Forces 13 101 11 [1,2,0,0,5,0,9,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step169204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169205⟩, step169206⟩, True.intro⟩, step169207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52288 : Forces 13 101 10 [1,2,0,0,5,0,9,8,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step103243
  decide +kernel

theorem step52289 : Forces 13 101 10 [1,2,0,0,5,0,0,8,7,9,6,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23381 : Forces 13 101 9 [1,2,0,0,5,0,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step52284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52285⟩, step52286⟩, True.intro⟩, step52287⟩, step52288⟩, True.intro⟩, True.intro⟩, step52289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52290 : Forces 13 101 10 [1,2,0,0,5,0,0,0,7,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step52291 : Forces 13 101 10 [1,2,9,0,5,0,0,0,7,8,6,4] [] Required := by
  refine priced 9999 [(476,p 0x5513c631468a41852082902),(2381,p 0x4d13c63142908),(476,p 0x4cf3463142908)] ?_
  decide +kernel

theorem step52292 : Forces 13 101 10 [1,2,0,9,5,0,0,0,7,8,6,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step52293 : Forces 13 101 10 [1,2,0,0,5,9,0,0,7,8,6,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step169209 : Forces 13 101 12 [1,2,0,0,5,0,9,0,7,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step169210 : Forces 13 101 12 [1,2,11,0,5,0,9,0,7,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step256734 : Forces 13 101 13 [1,2,0,11,5,0,9,0,7,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256735 : Forces 13 101 13 [1,2,12,11,5,0,9,0,7,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step256736 : Forces 13 101 13 [1,2,0,11,5,12,9,0,7,8,6,4] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step256737 : Forces 13 101 13 [1,2,0,11,5,0,9,12,7,8,6,4] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step169211 : Forces 13 101 12 [1,2,0,11,5,0,9,0,7,8,6,4] [] Required := by
  refine splitGap ?_ step256734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256735⟩, True.intro⟩, True.intro⟩, step256736⟩, True.intro⟩, step256737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169212 : Forces 13 101 12 [1,2,0,0,5,11,9,0,7,8,6,4] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step169213 : Forces 13 101 12 [1,2,0,0,5,0,9,11,7,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step103244 : Forces 13 101 11 [1,2,0,0,5,0,9,0,7,8,6,4] [] Required := by
  refine splitGap ?_ step169209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169210⟩, step169211⟩, True.intro⟩, step169212⟩, True.intro⟩, step169213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52294 : Forces 13 101 10 [1,2,0,0,5,0,9,0,7,8,6,4] [] Required := by
  refine advance 10 12 ?_ step103244
  decide +kernel

theorem step52295 : Forces 13 101 10 [1,2,0,0,5,0,0,9,7,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step23382 : Forces 13 101 9 [1,2,0,0,5,0,0,0,7,8,6,4] [] Required := by
  refine splitGap ?_ step52290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52291⟩, step52292⟩, True.intro⟩, step52293⟩, step52294⟩, step52295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10771 : Forces 13 101 8 [1,2,0,0,5,0,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step23376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23377⟩, step23378⟩, True.intro⟩, step23379⟩, step23380⟩, step23381⟩, True.intro⟩, step23382⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
