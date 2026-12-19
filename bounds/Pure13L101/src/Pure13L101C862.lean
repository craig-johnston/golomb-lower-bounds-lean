import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32435 : Forces 13 101 9 [1,3,0,0,7,5,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step32436 : Forces 13 101 9 [1,3,8,0,7,5,0,0,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step69250 : Forces 13 101 10 [1,3,0,8,7,5,0,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step69251 : Forces 13 101 10 [1,3,9,8,7,5,0,0,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step126146 : Forces 13 101 11 [1,3,0,8,7,5,9,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step126147 : Forces 13 101 11 [1,3,10,8,7,5,9,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step126148 : Forces 13 101 11 [1,3,0,8,7,5,9,10,0,6,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step200134 : Forces 13 101 12 [1,3,0,8,7,5,9,0,10,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step200135 : Forces 13 101 12 [1,3,11,8,7,5,9,0,10,6,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step200136 : Forces 13 101 12 [1,3,0,8,7,5,9,11,10,6,0,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step200137 : Forces 13 101 12 [1,3,0,8,7,5,9,0,10,6,11,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step126149 : Forces 13 101 11 [1,3,0,8,7,5,9,0,10,6,0,2] [] Required := by
  refine splitGap ?_ step200134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200136⟩, True.intro⟩, True.intro⟩, step200137⟩, True.intro⟩
  decide +kernel

theorem step126150 : Forces 13 101 11 [1,3,0,8,7,5,9,0,0,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step69252 : Forces 13 101 10 [1,3,0,8,7,5,9,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step126146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126148⟩, step126149⟩, True.intro⟩, step126150⟩, True.intro⟩
  decide +kernel

theorem step126151 : Forces 13 101 11 [1,3,0,8,7,5,0,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126152 : Forces 13 101 11 [1,3,10,8,7,5,0,9,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step126153 : Forces 13 101 11 [1,3,0,8,7,5,10,9,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step126154 : Forces 13 101 11 [1,3,0,8,7,5,0,9,10,6,0,2] [] Required := by
  refine priced 12 [(1,p 0x19316a18b48c5a0a94730939439c834618830c2)] ?_
  decide +kernel

theorem step126155 : Forces 13 101 11 [1,3,0,8,7,5,0,9,0,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step69253 : Forces 13 101 10 [1,3,0,8,7,5,0,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step126151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126153⟩, True.intro⟩, step126154⟩, True.intro⟩, step126155⟩, True.intro⟩
  decide +kernel

theorem step69254 : Forces 13 101 10 [1,3,0,8,7,5,0,0,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step69255 : Forces 13 101 10 [1,3,0,8,7,5,0,0,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step32437 : Forces 13 101 9 [1,3,0,8,7,5,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step69250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69252⟩, step69253⟩, step69254⟩, True.intro⟩, step69255⟩, True.intro⟩
  decide +kernel

theorem step69256 : Forces 13 101 10 [1,3,0,0,7,5,8,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step69257 : Forces 13 101 10 [1,3,9,0,7,5,8,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step126156 : Forces 13 101 11 [1,3,0,9,7,5,8,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step126157 : Forces 13 101 11 [1,3,10,9,7,5,8,0,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step126158 : Forces 13 101 11 [1,3,0,9,7,5,8,10,0,6,0,2] [] Required := by
  refine priced 10006 [(556,p 0xc98b519312818938a498524a3c718838c2),(555,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step126159 : Forces 13 101 11 [1,3,0,9,7,5,8,0,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step126160 : Forces 13 101 11 [1,3,0,9,7,5,8,0,0,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step69258 : Forces 13 101 10 [1,3,0,9,7,5,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step126156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126158⟩, step126159⟩, True.intro⟩, step126160⟩, True.intro⟩
  decide +kernel

theorem step69259 : Forces 13 101 10 [1,3,0,0,7,5,8,9,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step126161 : Forces 13 101 11 [1,3,0,0,7,5,8,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step126162 : Forces 13 101 11 [1,3,10,0,7,5,8,0,9,6,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step200138 : Forces 13 101 12 [1,3,0,10,7,5,8,0,9,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step200139 : Forces 13 101 12 [1,3,11,10,7,5,8,0,9,6,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step200140 : Forces 13 101 12 [1,3,0,10,7,5,8,11,9,6,0,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step200141 : Forces 13 101 12 [1,3,0,10,7,5,8,0,9,6,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step126163 : Forces 13 101 11 [1,3,0,10,7,5,8,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step200138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200140⟩, True.intro⟩, True.intro⟩, step200141⟩, True.intro⟩
  decide +kernel

theorem step126164 : Forces 13 101 11 [1,3,0,0,7,5,8,10,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step126165 : Forces 13 101 11 [1,3,0,0,7,5,8,0,9,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step69260 : Forces 13 101 10 [1,3,0,0,7,5,8,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step126161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126162⟩, step126163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126164⟩, True.intro⟩, True.intro⟩, step126165⟩, True.intro⟩
  decide +kernel

theorem step69261 : Forces 13 101 10 [1,3,0,0,7,5,8,0,0,6,9,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step32438 : Forces 13 101 9 [1,3,0,0,7,5,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step69256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69257⟩, step69258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69259⟩, step69260⟩, True.intro⟩, step69261⟩, True.intro⟩
  decide +kernel

theorem step69262 : Forces 13 101 10 [1,3,0,0,7,5,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step69263 : Forces 13 101 10 [1,3,9,0,7,5,0,8,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step126166 : Forces 13 101 11 [1,3,0,9,7,5,0,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126167 : Forces 13 101 11 [1,3,10,9,7,5,0,8,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step126168 : Forces 13 101 11 [1,3,0,9,7,5,10,8,0,6,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step126169 : Forces 13 101 11 [1,3,0,9,7,5,0,8,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step126170 : Forces 13 101 11 [1,3,0,9,7,5,0,8,0,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step69264 : Forces 13 101 10 [1,3,0,9,7,5,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step126166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126168⟩, True.intro⟩, step126169⟩, True.intro⟩, step126170⟩, True.intro⟩
  decide +kernel

theorem step69265 : Forces 13 101 10 [1,3,0,0,7,5,9,8,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step126171 : Forces 13 101 11 [1,3,0,0,7,5,0,8,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step126172 : Forces 13 101 11 [1,3,10,0,7,5,0,8,9,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step126173 : Forces 13 101 11 [1,3,0,10,7,5,0,8,9,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step126174 : Forces 13 101 11 [1,3,0,0,7,5,10,8,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step126175 : Forces 13 101 11 [1,3,0,0,7,5,0,8,9,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step69266 : Forces 13 101 10 [1,3,0,0,7,5,0,8,9,6,0,2] [] Required := by
  refine splitGap ?_ step126171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126172⟩, step126173⟩, True.intro⟩, True.intro⟩, step126174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126175⟩, True.intro⟩
  decide +kernel

theorem step126176 : Forces 13 101 11 [1,3,0,0,7,5,0,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step126177 : Forces 13 101 11 [1,3,10,0,7,5,0,8,0,6,9,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step126178 : Forces 13 101 11 [1,3,0,10,7,5,0,8,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step126179 : Forces 13 101 11 [1,3,0,0,7,5,10,8,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step369575 : Forces 13 101 14 [1,3,0,0,7,5,0,8,10,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369576 : Forces 13 101 14 [1,3,13,0,7,5,0,8,10,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369577 : Forces 13 101 14 [1,3,0,13,7,5,0,8,10,6,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step369578 : Forces 13 101 14 [1,3,0,0,7,5,13,8,10,6,9,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step290360 : Forces 13 101 13 [1,3,0,0,7,5,0,8,10,6,9,2] [] Required := by
  refine splitGap ?_ step369575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369576⟩, step369577⟩, True.intro⟩, True.intro⟩, step369578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200142 : Forces 13 101 12 [1,3,0,0,7,5,0,8,10,6,9,2] [] Required := by
  refine advance 4 6 ?_ step290360
  decide +kernel

theorem step126180 : Forces 13 101 11 [1,3,0,0,7,5,0,8,10,6,9,2] [] Required := by
  refine advance 10 12 ?_ step200142
  decide +kernel

theorem step69267 : Forces 13 101 10 [1,3,0,0,7,5,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step126176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126177⟩, step126178⟩, True.intro⟩, True.intro⟩, step126179⟩, True.intro⟩, step126180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32439 : Forces 13 101 9 [1,3,0,0,7,5,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step69262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69263⟩, step69264⟩, True.intro⟩, True.intro⟩, step69265⟩, True.intro⟩, step69266⟩, True.intro⟩, step69267⟩, True.intro⟩
  decide +kernel

theorem step69268 : Forces 13 101 10 [1,3,0,0,7,5,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step69269 : Forces 13 101 10 [1,3,9,0,7,5,0,0,8,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step126181 : Forces 13 101 11 [1,3,0,9,7,5,0,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step126182 : Forces 13 101 11 [1,3,10,9,7,5,0,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step200143 : Forces 13 101 12 [1,3,0,9,7,5,10,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step200144 : Forces 13 101 12 [1,3,11,9,7,5,10,0,8,6,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step200145 : Forces 13 101 12 [1,3,0,9,7,5,10,11,8,6,0,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step450607 : Forces 13 101 19 [1,3,0,9,7,5,10,0,8,6,11,2] [18] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step450608 : Forces 13 101 19 [1,3,18,9,7,5,10,0,8,6,11,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step450995 : Forces 13 101 21 [1,3,0,9,7,5,10,18,8,6,11,2] [20] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450996 : Forces 13 101 21 [1,3,20,9,7,5,10,18,8,6,11,2] [] Required := by
  refine collision 0 6 7 12 45 ?_
  decide +kernel

theorem step450912 : Forces 13 101 20 [1,3,0,9,7,5,10,18,8,6,11,2] [] Required := by
  refine splitGap ?_ step450995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450609 : Forces 13 101 19 [1,3,0,9,7,5,10,18,8,6,11,2] [] Required := by
  refine advance 9 12 ?_ step450912
  decide +kernel

theorem step449643 : Forces 13 101 18 [1,3,0,9,7,5,10,0,8,6,11,2] [] Required := by
  refine splitGap ?_ step450607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445969 : Forces 13 101 17 [1,3,0,9,7,5,10,0,8,6,11,2] [] Required := by
  refine advance 9 11 ?_ step449643
  decide +kernel

theorem step436527 : Forces 13 101 16 [1,3,0,9,7,5,10,0,8,6,11,2] [] Required := by
  refine advance 3 5 ?_ step445969
  decide +kernel

theorem step414425 : Forces 13 101 15 [1,3,0,9,7,5,10,0,8,6,11,2] [] Required := by
  refine advance 5 7 ?_ step436527
  decide +kernel

theorem step369579 : Forces 13 101 14 [1,3,0,9,7,5,10,0,8,6,11,2] [] Required := by
  refine advance 8 10 ?_ step414425
  decide +kernel

theorem step290361 : Forces 13 101 13 [1,3,0,9,7,5,10,0,8,6,11,2] [] Required := by
  refine advance 10 12 ?_ step369579
  decide +kernel

theorem step200146 : Forces 13 101 12 [1,3,0,9,7,5,10,0,8,6,11,2] [] Required := by
  refine advance 4 6 ?_ step290361
  decide +kernel

theorem step126183 : Forces 13 101 11 [1,3,0,9,7,5,10,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step200143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200145⟩, True.intro⟩, True.intro⟩, step200146⟩, True.intro⟩
  decide +kernel

theorem step126184 : Forces 13 101 11 [1,3,0,9,7,5,0,10,8,6,0,2] [] Required := by
  refine priced 12 [(1,p 0x19316a18b48c5a0a94730939439c834618830c2)] ?_
  decide +kernel

theorem step126185 : Forces 13 101 11 [1,3,0,9,7,5,0,0,8,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step69270 : Forces 13 101 10 [1,3,0,9,7,5,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step126181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126183⟩, step126184⟩, True.intro⟩, True.intro⟩, step126185⟩, True.intro⟩
  decide +kernel

theorem step69271 : Forces 13 101 10 [1,3,0,0,7,5,9,0,8,6,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step126186 : Forces 13 101 11 [1,3,0,0,7,5,0,9,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step126187 : Forces 13 101 11 [1,3,10,0,7,5,0,9,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step126188 : Forces 13 101 11 [1,3,0,10,7,5,0,9,8,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step126189 : Forces 13 101 11 [1,3,0,0,7,5,10,9,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step126190 : Forces 13 101 11 [1,3,0,0,7,5,0,9,8,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step69272 : Forces 13 101 10 [1,3,0,0,7,5,0,9,8,6,0,2] [] Required := by
  refine splitGap ?_ step126186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126187⟩, step126188⟩, True.intro⟩, True.intro⟩, step126189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126190⟩, True.intro⟩
  decide +kernel

theorem step69273 : Forces 13 101 10 [1,3,0,0,7,5,0,0,8,6,9,2] [] Required := by
  refine priced 10000 [(769,p 0x5511ce60e728d24318818c2),(769,p 0x5511ce60e728d1c318818c2),(770,p 0x54f1ce60e728d1c318818c2),(769,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step32440 : Forces 13 101 9 [1,3,0,0,7,5,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step69268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69269⟩, step69270⟩, True.intro⟩, True.intro⟩, step69271⟩, step69272⟩, True.intro⟩, True.intro⟩, step69273⟩, True.intro⟩
  decide +kernel

theorem step69274 : Forces 13 101 10 [1,3,0,0,7,5,0,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step69275 : Forces 13 101 10 [1,3,9,0,7,5,0,0,0,6,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step69276 : Forces 13 101 10 [1,3,0,9,7,5,0,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step69277 : Forces 13 101 10 [1,3,0,0,7,5,9,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step200147 : Forces 13 101 12 [1,3,0,0,7,5,0,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step200148 : Forces 13 101 12 [1,3,11,0,7,5,0,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step369580 : Forces 13 101 14 [1,3,0,11,7,5,0,9,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step369581 : Forces 13 101 14 [1,3,13,11,7,5,0,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step369582 : Forces 13 101 14 [1,3,0,11,7,5,13,9,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step436528 : Forces 13 101 16 [1,3,0,11,7,5,0,9,13,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436529 : Forces 13 101 16 [1,3,15,11,7,5,0,9,13,6,8,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step436530 : Forces 13 101 16 [1,3,0,11,7,5,15,9,13,6,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step414426 : Forces 13 101 15 [1,3,0,11,7,5,0,9,13,6,8,2] [] Required := by
  refine splitGap ?_ step436528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369583 : Forces 13 101 14 [1,3,0,11,7,5,0,9,13,6,8,2] [] Required := by
  refine advance 9 11 ?_ step414426
  decide +kernel

theorem step290362 : Forces 13 101 13 [1,3,0,11,7,5,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step369580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369582⟩, True.intro⟩, step369583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200149 : Forces 13 101 12 [1,3,0,11,7,5,0,9,0,6,8,2] [] Required := by
  refine advance 4 6 ?_ step290362
  decide +kernel

theorem step200150 : Forces 13 101 12 [1,3,0,0,7,5,11,9,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step369584 : Forces 13 101 14 [1,3,0,0,7,5,0,9,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step369585 : Forces 13 101 14 [1,3,13,0,7,5,0,9,11,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step369586 : Forces 13 101 14 [1,3,0,13,7,5,0,9,11,6,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step369587 : Forces 13 101 14 [1,3,0,0,7,5,13,9,11,6,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step290363 : Forces 13 101 13 [1,3,0,0,7,5,0,9,11,6,8,2] [] Required := by
  refine splitGap ?_ step369584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369585⟩, step369586⟩, True.intro⟩, True.intro⟩, step369587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200151 : Forces 13 101 12 [1,3,0,0,7,5,0,9,11,6,8,2] [] Required := by
  refine advance 4 6 ?_ step290363
  decide +kernel

theorem step126191 : Forces 13 101 11 [1,3,0,0,7,5,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step200147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200148⟩, step200149⟩, True.intro⟩, True.intro⟩, step200150⟩, True.intro⟩, step200151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69278 : Forces 13 101 10 [1,3,0,0,7,5,0,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step126191
  decide +kernel

theorem step69279 : Forces 13 101 10 [1,3,0,0,7,5,0,0,9,6,8,2] [] Required := by
  refine priced 10000 [(769,p 0x5511ce60e728d24318818c2),(769,p 0x5511ce60e728d1c318818c2),(770,p 0x54f1ce60e728d1c318818c2),(769,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step32441 : Forces 13 101 9 [1,3,0,0,7,5,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step69274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69275⟩, step69276⟩, True.intro⟩, True.intro⟩, step69277⟩, step69278⟩, step69279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14494 : Forces 13 101 8 [1,3,0,0,7,5,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step32435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32436⟩, step32437⟩, True.intro⟩, True.intro⟩, step32438⟩, step32439⟩, step32440⟩, True.intro⟩, step32441⟩, True.intro⟩
  decide +kernel

theorem step32442 : Forces 13 101 9 [1,3,0,0,0,5,7,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step32443 : Forces 13 101 9 [1,3,8,0,0,5,7,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step69280 : Forces 13 101 10 [1,3,0,8,0,5,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step69281 : Forces 13 101 10 [1,3,9,8,0,5,7,0,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step126192 : Forces 13 101 11 [1,3,0,8,9,5,7,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step126193 : Forces 13 101 11 [1,3,10,8,9,5,7,0,0,6,0,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step126194 : Forces 13 101 11 [1,3,0,8,9,5,7,10,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step200152 : Forces 13 101 12 [1,3,0,8,9,5,7,0,10,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step200153 : Forces 13 101 12 [1,3,11,8,9,5,7,0,10,6,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step200154 : Forces 13 101 12 [1,3,0,8,9,5,7,11,10,6,0,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step200155 : Forces 13 101 12 [1,3,0,8,9,5,7,0,10,6,11,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step126195 : Forces 13 101 11 [1,3,0,8,9,5,7,0,10,6,0,2] [] Required := by
  refine splitGap ?_ step200152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200154⟩, True.intro⟩, True.intro⟩, step200155⟩, True.intro⟩
  decide +kernel

theorem step126196 : Forces 13 101 11 [1,3,0,8,9,5,7,0,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69282 : Forces 13 101 10 [1,3,0,8,9,5,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step126192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126194⟩, step126195⟩, True.intro⟩, step126196⟩, True.intro⟩
  decide +kernel

theorem step126197 : Forces 13 101 11 [1,3,0,8,0,5,7,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126198 : Forces 13 101 11 [1,3,10,8,0,5,7,9,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step200156 : Forces 13 101 12 [1,3,0,8,10,5,7,9,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step200157 : Forces 13 101 12 [1,3,11,8,10,5,7,9,0,6,0,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step200158 : Forces 13 101 12 [1,3,0,8,10,5,7,9,11,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step414427 : Forces 13 101 15 [1,3,0,8,10,5,7,9,0,6,11,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414428 : Forces 13 101 15 [1,3,14,8,10,5,7,9,0,6,11,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414429 : Forces 13 101 15 [1,3,0,8,10,5,7,9,14,6,11,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step369588 : Forces 13 101 14 [1,3,0,8,10,5,7,9,0,6,11,2] [] Required := by
  refine splitGap ?_ step414427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290364 : Forces 13 101 13 [1,3,0,8,10,5,7,9,0,6,11,2] [] Required := by
  refine advance 10 12 ?_ step369588
  decide +kernel

theorem step200159 : Forces 13 101 12 [1,3,0,8,10,5,7,9,0,6,11,2] [] Required := by
  refine advance 5 7 ?_ step290364
  decide +kernel

theorem step126199 : Forces 13 101 11 [1,3,0,8,10,5,7,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step200156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200158⟩, True.intro⟩, step200159⟩, True.intro⟩
  decide +kernel

theorem step126200 : Forces 13 101 11 [1,3,0,8,0,5,7,9,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step126201 : Forces 13 101 11 [1,3,0,8,0,5,7,9,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69283 : Forces 13 101 10 [1,3,0,8,0,5,7,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step126197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126198⟩, True.intro⟩, step126199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126200⟩, True.intro⟩, step126201⟩, True.intro⟩
  decide +kernel

theorem step69284 : Forces 13 101 10 [1,3,0,8,0,5,7,0,9,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step126202 : Forces 13 101 11 [1,3,0,8,0,5,7,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step126203 : Forces 13 101 11 [1,3,10,8,0,5,7,0,0,6,9,2] [] Required := by
  refine priced 5 [(1,p 0xaa6420e21061e3148),(1,p 0x264210)] ?_
  decide +kernel

theorem step126204 : Forces 13 101 11 [1,3,0,8,10,5,7,0,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step126205 : Forces 13 101 11 [1,3,0,8,0,5,7,10,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step369589 : Forces 13 101 14 [1,3,0,8,0,5,7,0,10,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369590 : Forces 13 101 14 [1,3,13,8,0,5,7,0,10,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369591 : Forces 13 101 14 [1,3,0,8,13,5,7,0,10,6,9,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step369592 : Forces 13 101 14 [1,3,0,8,0,5,7,13,10,6,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step290365 : Forces 13 101 13 [1,3,0,8,0,5,7,0,10,6,9,2] [] Required := by
  refine splitGap ?_ step369589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369590⟩, True.intro⟩, step369591⟩, True.intro⟩, True.intro⟩, step369592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200160 : Forces 13 101 12 [1,3,0,8,0,5,7,0,10,6,9,2] [] Required := by
  refine advance 5 7 ?_ step290365
  decide +kernel

theorem step126206 : Forces 13 101 11 [1,3,0,8,0,5,7,0,10,6,9,2] [] Required := by
  refine advance 10 12 ?_ step200160
  decide +kernel

theorem step69285 : Forces 13 101 10 [1,3,0,8,0,5,7,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step126202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126203⟩, True.intro⟩, step126204⟩, True.intro⟩, True.intro⟩, step126205⟩, step126206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32444 : Forces 13 101 9 [1,3,0,8,0,5,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step69280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69281⟩, True.intro⟩, step69282⟩, True.intro⟩, True.intro⟩, step69283⟩, step69284⟩, True.intro⟩, step69285⟩, True.intro⟩
  decide +kernel

theorem step69286 : Forces 13 101 10 [1,3,0,0,8,5,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step69287 : Forces 13 101 10 [1,3,9,0,8,5,7,0,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step126207 : Forces 13 101 11 [1,3,0,9,8,5,7,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step126208 : Forces 13 101 11 [1,3,10,9,8,5,7,0,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step126209 : Forces 13 101 11 [1,3,0,9,8,5,7,10,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step200161 : Forces 13 101 12 [1,3,0,9,8,5,7,0,10,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step200162 : Forces 13 101 12 [1,3,11,9,8,5,7,0,10,6,0,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step200163 : Forces 13 101 12 [1,3,0,9,8,5,7,11,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step200164 : Forces 13 101 12 [1,3,0,9,8,5,7,0,10,6,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step126210 : Forces 13 101 11 [1,3,0,9,8,5,7,0,10,6,0,2] [] Required := by
  refine splitGap ?_ step200161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200163⟩, True.intro⟩, True.intro⟩, step200164⟩, True.intro⟩
  decide +kernel

theorem step126211 : Forces 13 101 11 [1,3,0,9,8,5,7,0,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69288 : Forces 13 101 10 [1,3,0,9,8,5,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step126207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126209⟩, step126210⟩, True.intro⟩, step126211⟩, True.intro⟩
  decide +kernel

theorem step69289 : Forces 13 101 10 [1,3,0,0,8,5,7,9,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step126212 : Forces 13 101 11 [1,3,0,0,8,5,7,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step126213 : Forces 13 101 11 [1,3,10,0,8,5,7,0,9,6,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step200165 : Forces 13 101 12 [1,3,0,10,8,5,7,0,9,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step200166 : Forces 13 101 12 [1,3,11,10,8,5,7,0,9,6,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step200167 : Forces 13 101 12 [1,3,0,10,8,5,7,11,9,6,0,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step200168 : Forces 13 101 12 [1,3,0,10,8,5,7,0,9,6,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step126214 : Forces 13 101 11 [1,3,0,10,8,5,7,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step200165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200167⟩, True.intro⟩, True.intro⟩, step200168⟩, True.intro⟩
  decide +kernel

theorem step126215 : Forces 13 101 11 [1,3,0,0,8,5,7,10,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step126216 : Forces 13 101 11 [1,3,0,0,8,5,7,0,9,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69290 : Forces 13 101 10 [1,3,0,0,8,5,7,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step126212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126213⟩, step126214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126215⟩, True.intro⟩, True.intro⟩, step126216⟩, True.intro⟩
  decide +kernel

theorem step69291 : Forces 13 101 10 [1,3,0,0,8,5,7,0,0,6,9,2] [] Required := by
  refine priced 10000 [(1667,p 0x551210710830d1c318818c2),(1666,p 0x2a890838b1c318818c2),(1667,p 0x5484202108)] ?_
  decide +kernel

theorem step32445 : Forces 13 101 9 [1,3,0,0,8,5,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step69286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69287⟩, step69288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69289⟩, step69290⟩, True.intro⟩, step69291⟩, True.intro⟩
  decide +kernel

theorem step69292 : Forces 13 101 10 [1,3,0,0,0,5,7,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step69293 : Forces 13 101 10 [1,3,9,0,0,5,7,8,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step126217 : Forces 13 101 11 [1,3,0,9,0,5,7,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126218 : Forces 13 101 11 [1,3,10,9,0,5,7,8,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a32625029271493111ca40c51862883142),(714,p 0x19316a2a525025271a2948),(1072,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step126219 : Forces 13 101 11 [1,3,0,9,10,5,7,8,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step126220 : Forces 13 101 11 [1,3,0,9,0,5,7,8,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step126221 : Forces 13 101 11 [1,3,0,9,0,5,7,8,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step69294 : Forces 13 101 10 [1,3,0,9,0,5,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step126217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126218⟩, True.intro⟩, step126219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126220⟩, True.intro⟩, step126221⟩, True.intro⟩
  decide +kernel

theorem step69295 : Forces 13 101 10 [1,3,0,0,9,5,7,8,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step69296 : Forces 13 101 10 [1,3,0,0,0,5,7,8,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step69297 : Forces 13 101 10 [1,3,0,0,0,5,7,8,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step32446 : Forces 13 101 9 [1,3,0,0,0,5,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step69292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69293⟩, step69294⟩, step69295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69296⟩, True.intro⟩, step69297⟩, True.intro⟩
  decide +kernel

theorem step69298 : Forces 13 101 10 [1,3,0,0,0,5,7,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step69299 : Forces 13 101 10 [1,3,9,0,0,5,7,0,8,6,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step69300 : Forces 13 101 10 [1,3,0,9,0,5,7,0,8,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step69301 : Forces 13 101 10 [1,3,0,0,9,5,7,0,8,6,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step69302 : Forces 13 101 10 [1,3,0,0,0,5,7,9,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step126222 : Forces 13 101 11 [1,3,0,0,0,5,7,0,8,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step126223 : Forces 13 101 11 [1,3,10,0,0,5,7,0,8,6,9,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step369593 : Forces 13 101 14 [1,3,0,10,0,5,7,0,8,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369594 : Forces 13 101 14 [1,3,13,10,0,5,7,0,8,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369595 : Forces 13 101 14 [1,3,0,10,13,5,7,0,8,6,9,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step369596 : Forces 13 101 14 [1,3,0,10,0,5,7,13,8,6,9,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step290366 : Forces 13 101 13 [1,3,0,10,0,5,7,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step369593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369594⟩, True.intro⟩, step369595⟩, True.intro⟩, True.intro⟩, step369596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200169 : Forces 13 101 12 [1,3,0,10,0,5,7,0,8,6,9,2] [] Required := by
  refine advance 5 7 ?_ step290366
  decide +kernel

theorem step126224 : Forces 13 101 11 [1,3,0,10,0,5,7,0,8,6,9,2] [] Required := by
  refine advance 10 12 ?_ step200169
  decide +kernel

theorem step126225 : Forces 13 101 11 [1,3,0,0,10,5,7,0,8,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step126226 : Forces 13 101 11 [1,3,0,0,0,5,7,10,8,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step69303 : Forces 13 101 10 [1,3,0,0,0,5,7,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step126222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126223⟩, step126224⟩, step126225⟩, True.intro⟩, True.intro⟩, step126226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32447 : Forces 13 101 9 [1,3,0,0,0,5,7,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step69298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69299⟩, step69300⟩, step69301⟩, True.intro⟩, True.intro⟩, step69302⟩, True.intro⟩, True.intro⟩, step69303⟩, True.intro⟩
  decide +kernel

theorem step69304 : Forces 13 101 10 [1,3,0,0,0,5,7,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step69305 : Forces 13 101 10 [1,3,9,0,0,5,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step200170 : Forces 13 101 12 [1,3,0,9,0,5,7,0,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step200171 : Forces 13 101 12 [1,3,11,9,0,5,7,0,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step200172 : Forces 13 101 12 [1,3,0,9,11,5,7,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step369597 : Forces 13 101 14 [1,3,0,9,0,5,7,11,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step369598 : Forces 13 101 14 [1,3,13,9,0,5,7,11,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step369599 : Forces 13 101 14 [1,3,0,9,13,5,7,11,0,6,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step436531 : Forces 13 101 16 [1,3,0,9,0,5,7,11,13,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436532 : Forces 13 101 16 [1,3,15,9,0,5,7,11,13,6,8,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step436533 : Forces 13 101 16 [1,3,0,9,15,5,7,11,13,6,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step414430 : Forces 13 101 15 [1,3,0,9,0,5,7,11,13,6,8,2] [] Required := by
  refine splitGap ?_ step436531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436532⟩, True.intro⟩, step436533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369600 : Forces 13 101 14 [1,3,0,9,0,5,7,11,13,6,8,2] [] Required := by
  refine advance 9 11 ?_ step414430
  decide +kernel

theorem step290367 : Forces 13 101 13 [1,3,0,9,0,5,7,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step369597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369598⟩, True.intro⟩, step369599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200173 : Forces 13 101 12 [1,3,0,9,0,5,7,11,0,6,8,2] [] Required := by
  refine advance 5 7 ?_ step290367
  decide +kernel

theorem step369601 : Forces 13 101 14 [1,3,0,9,0,5,7,0,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369602 : Forces 13 101 14 [1,3,13,9,0,5,7,0,11,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step369603 : Forces 13 101 14 [1,3,0,9,13,5,7,0,11,6,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step369604 : Forces 13 101 14 [1,3,0,9,0,5,7,13,11,6,8,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step290368 : Forces 13 101 13 [1,3,0,9,0,5,7,0,11,6,8,2] [] Required := by
  refine splitGap ?_ step369601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369602⟩, True.intro⟩, step369603⟩, True.intro⟩, True.intro⟩, step369604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200174 : Forces 13 101 12 [1,3,0,9,0,5,7,0,11,6,8,2] [] Required := by
  refine advance 5 7 ?_ step290368
  decide +kernel

theorem step126227 : Forces 13 101 11 [1,3,0,9,0,5,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step200170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200171⟩, True.intro⟩, step200172⟩, True.intro⟩, True.intro⟩, step200173⟩, step200174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69306 : Forces 13 101 10 [1,3,0,9,0,5,7,0,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step126227
  decide +kernel

theorem step69307 : Forces 13 101 10 [1,3,0,0,9,5,7,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step69308 : Forces 13 101 10 [1,3,0,0,0,5,7,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step200175 : Forces 13 101 12 [1,3,0,0,0,5,7,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step200176 : Forces 13 101 12 [1,3,11,0,0,5,7,0,9,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step369605 : Forces 13 101 14 [1,3,0,11,0,5,7,0,9,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369606 : Forces 13 101 14 [1,3,13,11,0,5,7,0,9,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step369607 : Forces 13 101 14 [1,3,0,11,13,5,7,0,9,6,8,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step369608 : Forces 13 101 14 [1,3,0,11,0,5,7,13,9,6,8,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step290369 : Forces 13 101 13 [1,3,0,11,0,5,7,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step369605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369606⟩, True.intro⟩, step369607⟩, True.intro⟩, True.intro⟩, step369608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200177 : Forces 13 101 12 [1,3,0,11,0,5,7,0,9,6,8,2] [] Required := by
  refine advance 5 7 ?_ step290369
  decide +kernel

theorem step200178 : Forces 13 101 12 [1,3,0,0,11,5,7,0,9,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step200179 : Forces 13 101 12 [1,3,0,0,0,5,7,11,9,6,8,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step126228 : Forces 13 101 11 [1,3,0,0,0,5,7,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step200175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200176⟩, step200177⟩, step200178⟩, True.intro⟩, True.intro⟩, step200179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69309 : Forces 13 101 10 [1,3,0,0,0,5,7,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step126228
  decide +kernel

theorem step32448 : Forces 13 101 9 [1,3,0,0,0,5,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step69304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69305⟩, step69306⟩, step69307⟩, True.intro⟩, True.intro⟩, step69308⟩, step69309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14495 : Forces 13 101 8 [1,3,0,0,0,5,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step32442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32443⟩, step32444⟩, step32445⟩, True.intro⟩, True.intro⟩, step32446⟩, step32447⟩, True.intro⟩, step32448⟩, True.intro⟩
  decide +kernel

end Pure13L101
