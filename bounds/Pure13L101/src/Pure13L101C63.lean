import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22851 : Forces 13 101 9 [1,2,0,0,7,6,0,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step22852 : Forces 13 101 9 [1,2,8,0,7,6,0,0,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x55344739c2108)] ?_
  decide +kernel

theorem step101690 : Forces 13 101 11 [1,2,0,8,7,6,0,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step101691 : Forces 13 101 11 [1,2,10,8,7,6,0,0,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step167149 : Forces 13 101 12 [1,2,0,8,7,6,10,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step167150 : Forces 13 101 12 [1,2,11,8,7,6,10,0,0,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step167151 : Forces 13 101 12 [1,2,0,8,7,6,10,11,0,0,4,5] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step254309 : Forces 13 101 13 [1,2,0,8,7,6,10,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254310 : Forces 13 101 13 [1,2,12,8,7,6,10,0,11,0,4,5] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step254311 : Forces 13 101 13 [1,2,0,8,7,6,10,12,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step254312 : Forces 13 101 13 [1,2,0,8,7,6,10,0,11,12,4,5] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step167152 : Forces 13 101 12 [1,2,0,8,7,6,10,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step254309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254311⟩, True.intro⟩, step254312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167153 : Forces 13 101 12 [1,2,0,8,7,6,10,0,0,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step101692 : Forces 13 101 11 [1,2,0,8,7,6,10,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step167149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167151⟩, step167152⟩, step167153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101693 : Forces 13 101 11 [1,2,0,8,7,6,0,10,0,0,4,5] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step167154 : Forces 13 101 12 [1,2,0,8,7,6,0,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step167155 : Forces 13 101 12 [1,2,11,8,7,6,0,0,10,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step254313 : Forces 13 101 13 [1,2,0,8,7,6,11,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254314 : Forces 13 101 13 [1,2,12,8,7,6,11,0,10,0,4,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step254315 : Forces 13 101 13 [1,2,0,8,7,6,11,12,10,0,4,5] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c5205a8e34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step254316 : Forces 13 101 13 [1,2,0,8,7,6,11,0,10,12,4,5] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step167156 : Forces 13 101 12 [1,2,0,8,7,6,11,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step254313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254315⟩, True.intro⟩, step254316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167157 : Forces 13 101 12 [1,2,0,8,7,6,0,11,10,0,4,5] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step167158 : Forces 13 101 12 [1,2,0,8,7,6,0,0,10,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step101694 : Forces 13 101 11 [1,2,0,8,7,6,0,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step167154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167156⟩, step167157⟩, True.intro⟩, step167158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101695 : Forces 13 101 11 [1,2,0,8,7,6,0,0,0,10,4,5] [] Required := by
  refine priced 10002 [(556,p 0xcb2992730839439c834618830c2),(555,p 0x5d344839839ca24418820c2),(2222,p 0x9a239ce)] ?_
  decide +kernel

theorem step51280 : Forces 13 101 10 [1,2,0,8,7,6,0,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101692⟩, step101693⟩, step101694⟩, step101695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22853 : Forces 13 101 9 [1,2,0,8,7,6,0,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51280
  decide +kernel

theorem step101696 : Forces 13 101 11 [1,2,0,0,7,6,8,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step101697 : Forces 13 101 11 [1,2,10,0,7,6,8,0,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step167159 : Forces 13 101 12 [1,2,0,10,7,6,8,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step167160 : Forces 13 101 12 [1,2,11,10,7,6,8,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step254317 : Forces 13 101 13 [1,2,0,10,7,6,8,11,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254318 : Forces 13 101 13 [1,2,12,10,7,6,8,11,0,0,4,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step254319 : Forces 13 101 13 [1,2,0,10,7,6,8,11,12,0,4,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step254320 : Forces 13 101 13 [1,2,0,10,7,6,8,11,0,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step167161 : Forces 13 101 12 [1,2,0,10,7,6,8,11,0,0,4,5] [] Required := by
  refine splitGap ?_ step254317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254319⟩, step254320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254321 : Forces 13 101 13 [1,2,0,10,7,6,8,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254322 : Forces 13 101 13 [1,2,12,10,7,6,8,0,11,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step254323 : Forces 13 101 13 [1,2,0,10,7,6,8,12,11,0,4,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step254324 : Forces 13 101 13 [1,2,0,10,7,6,8,0,11,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step167162 : Forces 13 101 12 [1,2,0,10,7,6,8,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step254321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254323⟩, True.intro⟩, step254324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167163 : Forces 13 101 12 [1,2,0,10,7,6,8,0,0,11,4,5] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step101698 : Forces 13 101 11 [1,2,0,10,7,6,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step167159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167161⟩, step167162⟩, step167163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167164 : Forces 13 101 12 [1,2,0,0,7,6,8,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167165 : Forces 13 101 12 [1,2,11,0,7,6,8,10,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step167166 : Forces 13 101 12 [1,2,0,11,7,6,8,10,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step167167 : Forces 13 101 12 [1,2,0,0,7,6,8,10,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step167168 : Forces 13 101 12 [1,2,0,0,7,6,8,10,0,11,4,5] [] Required := by
  refine priced 10000 [(1111,p 0xb92940b1c318818c2),(2222,p 0x12948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step101699 : Forces 13 101 11 [1,2,0,0,7,6,8,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step167164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167165⟩, step167166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167167⟩, step167168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167169 : Forces 13 101 12 [1,2,0,0,7,6,8,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step167170 : Forces 13 101 12 [1,2,11,0,7,6,8,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step254325 : Forces 13 101 13 [1,2,0,11,7,6,8,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254326 : Forces 13 101 13 [1,2,12,11,7,6,8,0,10,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step432314 : Forces 13 101 16 [1,2,0,11,7,6,8,12,10,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432315 : Forces 13 101 16 [1,2,15,11,7,6,8,12,10,0,4,5] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step432316 : Forces 13 101 16 [1,2,0,11,7,6,8,12,10,15,4,5] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step404230 : Forces 13 101 15 [1,2,0,11,7,6,8,12,10,0,4,5] [] Required := by
  refine splitGap ?_ step432314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349698 : Forces 13 101 14 [1,2,0,11,7,6,8,12,10,0,4,5] [] Required := by
  refine advance 5 7 ?_ step404230
  decide +kernel

theorem step254327 : Forces 13 101 13 [1,2,0,11,7,6,8,12,10,0,4,5] [] Required := by
  refine advance 4 6 ?_ step349698
  decide +kernel

theorem step254328 : Forces 13 101 13 [1,2,0,11,7,6,8,0,10,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step167171 : Forces 13 101 12 [1,2,0,11,7,6,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step254325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254327⟩, True.intro⟩, step254328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167172 : Forces 13 101 12 [1,2,0,0,7,6,8,11,10,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step167173 : Forces 13 101 12 [1,2,0,0,7,6,8,0,10,11,4,5] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step101700 : Forces 13 101 11 [1,2,0,0,7,6,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step167169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167170⟩, step167171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167172⟩, True.intro⟩, step167173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101701 : Forces 13 101 11 [1,2,0,0,7,6,8,0,0,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step51281 : Forces 13 101 10 [1,2,0,0,7,6,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101697⟩, step101698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101699⟩, step101700⟩, step101701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22854 : Forces 13 101 9 [1,2,0,0,7,6,8,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51281
  decide +kernel

theorem step101702 : Forces 13 101 11 [1,2,0,0,7,6,0,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101703 : Forces 13 101 11 [1,2,10,0,7,6,0,8,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step167174 : Forces 13 101 12 [1,2,0,10,7,6,0,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step167175 : Forces 13 101 12 [1,2,11,10,7,6,0,8,0,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step167176 : Forces 13 101 12 [1,2,0,10,7,6,11,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step254329 : Forces 13 101 13 [1,2,0,10,7,6,0,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step254330 : Forces 13 101 13 [1,2,12,10,7,6,0,8,11,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step254331 : Forces 13 101 13 [1,2,0,10,7,6,12,8,11,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step254332 : Forces 13 101 13 [1,2,0,10,7,6,0,8,11,12,4,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step167177 : Forces 13 101 12 [1,2,0,10,7,6,0,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step254329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254331⟩, True.intro⟩, True.intro⟩, step254332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254333 : Forces 13 101 13 [1,2,0,10,7,6,0,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step254334 : Forces 13 101 13 [1,2,12,10,7,6,0,8,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254335 : Forces 13 101 13 [1,2,0,10,7,6,12,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step254336 : Forces 13 101 13 [1,2,0,10,7,6,0,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step167178 : Forces 13 101 12 [1,2,0,10,7,6,0,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step254333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254335⟩, True.intro⟩, step254336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101704 : Forces 13 101 11 [1,2,0,10,7,6,0,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step167174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167176⟩, True.intro⟩, step167177⟩, step167178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167179 : Forces 13 101 12 [1,2,0,0,7,6,10,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167180 : Forces 13 101 12 [1,2,11,0,7,6,10,8,0,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step167181 : Forces 13 101 12 [1,2,0,11,7,6,10,8,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254337 : Forces 13 101 13 [1,2,0,0,7,6,10,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254338 : Forces 13 101 13 [1,2,12,0,7,6,10,8,11,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step254339 : Forces 13 101 13 [1,2,0,12,7,6,10,8,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step254340 : Forces 13 101 13 [1,2,0,0,7,6,10,8,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167182 : Forces 13 101 12 [1,2,0,0,7,6,10,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step254337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254338⟩, step254339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167183 : Forces 13 101 12 [1,2,0,0,7,6,10,8,0,11,4,5] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step101705 : Forces 13 101 11 [1,2,0,0,7,6,10,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step167179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167180⟩, step167181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167182⟩, step167183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167184 : Forces 13 101 12 [1,2,0,0,7,6,0,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step167185 : Forces 13 101 12 [1,2,11,0,7,6,0,8,10,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step167186 : Forces 13 101 12 [1,2,0,11,7,6,0,8,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step254341 : Forces 13 101 13 [1,2,0,0,7,6,11,8,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254342 : Forces 13 101 13 [1,2,12,0,7,6,11,8,10,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step254343 : Forces 13 101 13 [1,2,0,12,7,6,11,8,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step404231 : Forces 13 101 15 [1,2,0,0,7,6,11,8,10,12,4,5] [14] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step404232 : Forces 13 101 15 [1,2,14,0,7,6,11,8,10,12,4,5] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step404233 : Forces 13 101 15 [1,2,0,14,7,6,11,8,10,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step349699 : Forces 13 101 14 [1,2,0,0,7,6,11,8,10,12,4,5] [] Required := by
  refine splitGap ?_ step404231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404232⟩, step404233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254344 : Forces 13 101 13 [1,2,0,0,7,6,11,8,10,12,4,5] [] Required := by
  refine advance 4 6 ?_ step349699
  decide +kernel

theorem step167187 : Forces 13 101 12 [1,2,0,0,7,6,11,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step254341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254342⟩, step254343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254345 : Forces 13 101 13 [1,2,0,0,7,6,0,8,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step254346 : Forces 13 101 13 [1,2,12,0,7,6,0,8,10,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254347 : Forces 13 101 13 [1,2,0,12,7,6,0,8,10,11,4,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step254348 : Forces 13 101 13 [1,2,0,0,7,6,12,8,10,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step167188 : Forces 13 101 12 [1,2,0,0,7,6,0,8,10,11,4,5] [] Required := by
  refine splitGap ?_ step254345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254346⟩, step254347⟩, True.intro⟩, True.intro⟩, step254348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101706 : Forces 13 101 11 [1,2,0,0,7,6,0,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step167184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167185⟩, step167186⟩, True.intro⟩, True.intro⟩, step167187⟩, True.intro⟩, True.intro⟩, step167188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167189 : Forces 13 101 12 [1,2,0,0,7,6,0,8,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step167190 : Forces 13 101 12 [1,2,11,0,7,6,0,8,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step254349 : Forces 13 101 13 [1,2,0,11,7,6,0,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step254350 : Forces 13 101 13 [1,2,12,11,7,6,0,8,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step254351 : Forces 13 101 13 [1,2,0,11,7,6,12,8,0,10,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step432317 : Forces 13 101 16 [1,2,0,11,7,6,0,8,12,10,4,5] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step432318 : Forces 13 101 16 [1,2,15,11,7,6,0,8,12,10,4,5] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step432319 : Forces 13 101 16 [1,2,0,11,7,6,15,8,12,10,4,5] [] Required := by
  refine collision 3 7 7 12 39 ?_
  decide +kernel

theorem step404234 : Forces 13 101 15 [1,2,0,11,7,6,0,8,12,10,4,5] [] Required := by
  refine splitGap ?_ step432317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349700 : Forces 13 101 14 [1,2,0,11,7,6,0,8,12,10,4,5] [] Required := by
  refine advance 9 11 ?_ step404234
  decide +kernel

theorem step254352 : Forces 13 101 13 [1,2,0,11,7,6,0,8,12,10,4,5] [] Required := by
  refine advance 4 6 ?_ step349700
  decide +kernel

theorem step167191 : Forces 13 101 12 [1,2,0,11,7,6,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step254349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254351⟩, True.intro⟩, step254352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167192 : Forces 13 101 12 [1,2,0,0,7,6,11,8,0,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step167193 : Forces 13 101 12 [1,2,0,0,7,6,0,8,11,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101707 : Forces 13 101 11 [1,2,0,0,7,6,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step167189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167190⟩, step167191⟩, True.intro⟩, True.intro⟩, step167192⟩, True.intro⟩, step167193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51282 : Forces 13 101 10 [1,2,0,0,7,6,0,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step101702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101703⟩, step101704⟩, True.intro⟩, True.intro⟩, step101705⟩, True.intro⟩, step101706⟩, step101707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22855 : Forces 13 101 9 [1,2,0,0,7,6,0,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51282
  decide +kernel

theorem step101708 : Forces 13 101 11 [1,2,0,0,7,6,0,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step101709 : Forces 13 101 11 [1,2,10,0,7,6,0,0,8,0,4,5] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step167194 : Forces 13 101 12 [1,2,0,10,7,6,0,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step167195 : Forces 13 101 12 [1,2,11,10,7,6,0,0,8,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step167196 : Forces 13 101 12 [1,2,0,10,7,6,11,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step254353 : Forces 13 101 13 [1,2,0,10,7,6,0,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step254354 : Forces 13 101 13 [1,2,12,10,7,6,0,11,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step254355 : Forces 13 101 13 [1,2,0,10,7,6,12,11,8,0,4,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step404235 : Forces 13 101 15 [1,2,0,10,7,6,0,11,8,12,4,5] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step404236 : Forces 13 101 15 [1,2,14,10,7,6,0,11,8,12,4,5] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step404237 : Forces 13 101 15 [1,2,0,10,7,6,14,11,8,12,4,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step349701 : Forces 13 101 14 [1,2,0,10,7,6,0,11,8,12,4,5] [] Required := by
  refine splitGap ?_ step404235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254356 : Forces 13 101 13 [1,2,0,10,7,6,0,11,8,12,4,5] [] Required := by
  refine advance 4 6 ?_ step349701
  decide +kernel

theorem step167197 : Forces 13 101 12 [1,2,0,10,7,6,0,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step254353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254355⟩, True.intro⟩, True.intro⟩, step254356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167198 : Forces 13 101 12 [1,2,0,10,7,6,0,0,8,11,4,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step101710 : Forces 13 101 11 [1,2,0,10,7,6,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step167194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167196⟩, step167197⟩, True.intro⟩, step167198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167199 : Forces 13 101 12 [1,2,0,0,7,6,10,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step167200 : Forces 13 101 12 [1,2,11,0,7,6,10,0,8,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step254357 : Forces 13 101 13 [1,2,0,11,7,6,10,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254358 : Forces 13 101 13 [1,2,12,11,7,6,10,0,8,0,4,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step404238 : Forces 13 101 15 [1,2,0,11,7,6,10,12,8,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404239 : Forces 13 101 15 [1,2,14,11,7,6,10,12,8,0,4,5] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step404240 : Forces 13 101 15 [1,2,0,11,7,6,10,12,8,14,4,5] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step349702 : Forces 13 101 14 [1,2,0,11,7,6,10,12,8,0,4,5] [] Required := by
  refine splitGap ?_ step404238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254359 : Forces 13 101 13 [1,2,0,11,7,6,10,12,8,0,4,5] [] Required := by
  refine advance 4 6 ?_ step349702
  decide +kernel

theorem step254360 : Forces 13 101 13 [1,2,0,11,7,6,10,0,8,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167201 : Forces 13 101 12 [1,2,0,11,7,6,10,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step254357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254359⟩, True.intro⟩, step254360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254361 : Forces 13 101 13 [1,2,0,0,7,6,10,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254362 : Forces 13 101 13 [1,2,12,0,7,6,10,11,8,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step254363 : Forces 13 101 13 [1,2,0,12,7,6,10,11,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step254364 : Forces 13 101 13 [1,2,0,0,7,6,10,11,8,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step167202 : Forces 13 101 12 [1,2,0,0,7,6,10,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step254361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254362⟩, step254363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167203 : Forces 13 101 12 [1,2,0,0,7,6,10,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step101711 : Forces 13 101 11 [1,2,0,0,7,6,10,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step167199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167200⟩, step167201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167202⟩, True.intro⟩, step167203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167204 : Forces 13 101 12 [1,2,0,0,7,6,0,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step167205 : Forces 13 101 12 [1,2,11,0,7,6,0,10,8,0,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step167206 : Forces 13 101 12 [1,2,0,11,7,6,0,10,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step254365 : Forces 13 101 13 [1,2,0,0,7,6,11,10,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254366 : Forces 13 101 13 [1,2,12,0,7,6,11,10,8,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step254367 : Forces 13 101 13 [1,2,0,12,7,6,11,10,8,0,4,5] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step254368 : Forces 13 101 13 [1,2,0,0,7,6,11,10,8,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step167207 : Forces 13 101 12 [1,2,0,0,7,6,11,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step254365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254366⟩, step254367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254369 : Forces 13 101 13 [1,2,0,0,7,6,0,10,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step254370 : Forces 13 101 13 [1,2,12,0,7,6,0,10,8,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254371 : Forces 13 101 13 [1,2,0,12,7,6,0,10,8,11,4,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step254372 : Forces 13 101 13 [1,2,0,0,7,6,12,10,8,11,4,5] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step167208 : Forces 13 101 12 [1,2,0,0,7,6,0,10,8,11,4,5] [] Required := by
  refine splitGap ?_ step254369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254370⟩, step254371⟩, True.intro⟩, True.intro⟩, step254372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101712 : Forces 13 101 11 [1,2,0,0,7,6,0,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step167204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167205⟩, step167206⟩, True.intro⟩, True.intro⟩, step167207⟩, True.intro⟩, True.intro⟩, step167208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167209 : Forces 13 101 12 [1,2,0,0,7,6,0,0,8,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step167210 : Forces 13 101 12 [1,2,11,0,7,6,0,0,8,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step167211 : Forces 13 101 12 [1,2,0,11,7,6,0,0,8,10,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step167212 : Forces 13 101 12 [1,2,0,0,7,6,11,0,8,10,4,5] [] Required := by
  refine priced 10000 [(1111,p 0x990838d1c318818c2),(1667,p 0x990838b1c318818c2),(555,p 0x10840b1c318818c2),(1111,p 0x84202908)] ?_
  decide +kernel

theorem step167213 : Forces 13 101 12 [1,2,0,0,7,6,0,11,8,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101713 : Forces 13 101 11 [1,2,0,0,7,6,0,0,8,10,4,5] [] Required := by
  refine splitGap ?_ step167209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167210⟩, step167211⟩, True.intro⟩, True.intro⟩, step167212⟩, step167213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51283 : Forces 13 101 10 [1,2,0,0,7,6,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step101708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101709⟩, step101710⟩, True.intro⟩, True.intro⟩, step101711⟩, step101712⟩, True.intro⟩, step101713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22856 : Forces 13 101 9 [1,2,0,0,7,6,0,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51283
  decide +kernel

theorem step101714 : Forces 13 101 11 [1,2,0,0,7,6,0,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step101715 : Forces 13 101 11 [1,2,10,0,7,6,0,0,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step101716 : Forces 13 101 11 [1,2,0,10,7,6,0,0,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step101717 : Forces 13 101 11 [1,2,0,0,7,6,10,0,0,8,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x2e990838d1c318818c2),(1666,p 0x2a890838b1c318818c2),(1667,p 0x84202108)] ?_
  decide +kernel

theorem step167214 : Forces 13 101 12 [1,2,0,0,7,6,0,10,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step167215 : Forces 13 101 12 [1,2,11,0,7,6,0,10,0,8,4,5] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step404241 : Forces 13 101 15 [1,2,0,11,7,6,0,10,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step404242 : Forces 13 101 15 [1,2,14,11,7,6,0,10,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404243 : Forces 13 101 15 [1,2,0,11,7,6,14,10,0,8,4,5] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step404244 : Forces 13 101 15 [1,2,0,11,7,6,0,10,14,8,4,5] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step349703 : Forces 13 101 14 [1,2,0,11,7,6,0,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step404241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404243⟩, True.intro⟩, step404244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254373 : Forces 13 101 13 [1,2,0,11,7,6,0,10,0,8,4,5] [] Required := by
  refine advance 4 6 ?_ step349703
  decide +kernel

theorem step167216 : Forces 13 101 12 [1,2,0,11,7,6,0,10,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step254373
  decide +kernel

theorem step167217 : Forces 13 101 12 [1,2,0,0,7,6,11,10,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step167218 : Forces 13 101 12 [1,2,0,0,7,6,0,10,11,8,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step101718 : Forces 13 101 11 [1,2,0,0,7,6,0,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step167214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167215⟩, step167216⟩, True.intro⟩, True.intro⟩, step167217⟩, True.intro⟩, step167218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101719 : Forces 13 101 11 [1,2,0,0,7,6,0,0,10,8,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x2688e730d1c318818c2),(1666,p 0x2678e730b1c318818c2),(1667,p 0x44739c2108)] ?_
  decide +kernel

theorem step51284 : Forces 13 101 10 [1,2,0,0,7,6,0,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step101714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101715⟩, step101716⟩, True.intro⟩, True.intro⟩, step101717⟩, step101718⟩, step101719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22857 : Forces 13 101 9 [1,2,0,0,7,6,0,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51284
  decide +kernel

theorem step10640 : Forces 13 101 8 [1,2,0,0,7,6,0,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step22851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22852⟩, step22853⟩, True.intro⟩, True.intro⟩, step22854⟩, step22855⟩, step22856⟩, step22857⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
