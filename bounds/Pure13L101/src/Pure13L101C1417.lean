import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39985 : Forces 13 101 9 [1,4,0,0,7,6,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step39986 : Forces 13 101 9 [1,4,8,0,7,6,0,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step83313 : Forces 13 101 10 [1,4,0,8,7,6,0,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step83314 : Forces 13 101 10 [1,4,9,8,7,6,0,0,3,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step83315 : Forces 13 101 10 [1,4,0,8,7,6,9,0,3,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step83316 : Forces 13 101 10 [1,4,0,8,7,6,0,9,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step144172 : Forces 13 101 11 [1,4,0,8,7,6,0,0,3,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step144173 : Forces 13 101 11 [1,4,10,8,7,6,0,0,3,9,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step144174 : Forces 13 101 11 [1,4,0,8,7,6,10,0,3,9,0,2] [] Required := by
  refine priced 10001 [(526,p 0xc98b50c5a4c94838a4184a0a34618830c2),(527,p 0x64c5a862d254941c420c2c418820c2),(1315,p 0x62d6)] ?_
  decide +kernel

theorem step144175 : Forces 13 101 11 [1,4,0,8,7,6,0,10,3,9,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144176 : Forces 13 101 11 [1,4,0,8,7,6,0,0,3,9,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step83317 : Forces 13 101 10 [1,4,0,8,7,6,0,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step144172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144174⟩, step144175⟩, True.intro⟩, True.intro⟩, step144176⟩, True.intro⟩
  decide +kernel

theorem step144177 : Forces 13 101 11 [1,4,0,8,7,6,0,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step144178 : Forces 13 101 11 [1,4,10,8,7,6,0,0,3,0,9,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step315590 : Forces 13 101 13 [1,4,0,8,7,6,10,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315591 : Forces 13 101 13 [1,4,12,8,7,6,10,0,3,0,9,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315592 : Forces 13 101 13 [1,4,0,8,7,6,10,12,3,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step315593 : Forces 13 101 13 [1,4,0,8,7,6,10,0,3,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step222293 : Forces 13 101 12 [1,4,0,8,7,6,10,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315592⟩, True.intro⟩, step315593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144179 : Forces 13 101 11 [1,4,0,8,7,6,10,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222293
  decide +kernel

theorem step144180 : Forces 13 101 11 [1,4,0,8,7,6,0,10,3,0,9,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144181 : Forces 13 101 11 [1,4,0,8,7,6,0,0,3,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step83318 : Forces 13 101 10 [1,4,0,8,7,6,0,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144179⟩, step144180⟩, True.intro⟩, step144181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39987 : Forces 13 101 9 [1,4,0,8,7,6,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83315⟩, step83316⟩, True.intro⟩, step83317⟩, step83318⟩, True.intro⟩
  decide +kernel

theorem step83319 : Forces 13 101 10 [1,4,0,0,7,6,8,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step83320 : Forces 13 101 10 [1,4,9,0,7,6,8,0,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step144182 : Forces 13 101 11 [1,4,0,9,7,6,8,0,3,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step144183 : Forces 13 101 11 [1,4,10,9,7,6,8,0,3,0,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step144184 : Forces 13 101 11 [1,4,0,9,7,6,8,10,3,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144185 : Forces 13 101 11 [1,4,0,9,7,6,8,0,3,10,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step222294 : Forces 13 101 12 [1,4,0,9,7,6,8,0,3,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step222295 : Forces 13 101 12 [1,4,11,9,7,6,8,0,3,0,10,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step222296 : Forces 13 101 12 [1,4,0,9,7,6,8,11,3,0,10,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step222297 : Forces 13 101 12 [1,4,0,9,7,6,8,0,3,11,10,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step144186 : Forces 13 101 11 [1,4,0,9,7,6,8,0,3,0,10,2] [] Required := by
  refine splitGap ?_ step222294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222296⟩, True.intro⟩, step222297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83321 : Forces 13 101 10 [1,4,0,9,7,6,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step144182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144184⟩, True.intro⟩, step144185⟩, step144186⟩, True.intro⟩
  decide +kernel

theorem step83322 : Forces 13 101 10 [1,4,0,0,7,6,8,9,3,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0xcb26292314814a38f34518828c2),(294,p 0x659314916a40f2c518828c2),(294,p 0x659314916a40d2c518828c2),(589,p 0x32c94a48b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step144187 : Forces 13 101 11 [1,4,0,0,7,6,8,0,3,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step144188 : Forces 13 101 11 [1,4,10,0,7,6,8,0,3,9,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step144189 : Forces 13 101 11 [1,4,0,10,7,6,8,0,3,9,0,2] [] Required := by
  refine priced 10001 [(526,p 0xc98b50c5a4c94838a4184a0a34618830c2),(527,p 0x64c5a862d254941c420c2c418820c2),(1315,p 0x62d6)] ?_
  decide +kernel

theorem step144190 : Forces 13 101 11 [1,4,0,0,7,6,8,10,3,9,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144191 : Forces 13 101 11 [1,4,0,0,7,6,8,0,3,9,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step83323 : Forces 13 101 10 [1,4,0,0,7,6,8,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step144187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144188⟩, step144189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144190⟩, True.intro⟩, True.intro⟩, step144191⟩, True.intro⟩
  decide +kernel

theorem step144192 : Forces 13 101 11 [1,4,0,0,7,6,8,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step144193 : Forces 13 101 11 [1,4,10,0,7,6,8,0,3,0,9,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step315594 : Forces 13 101 13 [1,4,0,10,7,6,8,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315595 : Forces 13 101 13 [1,4,12,10,7,6,8,0,3,0,9,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step315596 : Forces 13 101 13 [1,4,0,10,7,6,8,12,3,0,9,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step315597 : Forces 13 101 13 [1,4,0,10,7,6,8,0,3,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step222298 : Forces 13 101 12 [1,4,0,10,7,6,8,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315596⟩, True.intro⟩, step315597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144194 : Forces 13 101 11 [1,4,0,10,7,6,8,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222298
  decide +kernel

theorem step144195 : Forces 13 101 11 [1,4,0,0,7,6,8,10,3,0,9,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144196 : Forces 13 101 11 [1,4,0,0,7,6,8,0,3,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step83324 : Forces 13 101 10 [1,4,0,0,7,6,8,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144193⟩, step144194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144195⟩, True.intro⟩, step144196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39988 : Forces 13 101 9 [1,4,0,0,7,6,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83320⟩, step83321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83322⟩, True.intro⟩, step83323⟩, step83324⟩, True.intro⟩
  decide +kernel

theorem step39989 : Forces 13 101 9 [1,4,0,0,7,6,0,8,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step83325 : Forces 13 101 10 [1,4,0,0,7,6,0,0,3,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step83326 : Forces 13 101 10 [1,4,9,0,7,6,0,0,3,8,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step83327 : Forces 13 101 10 [1,4,0,9,7,6,0,0,3,8,0,2] [] Required := by
  refine priced 10002 [(588,p 0x3262d4316932a94730939439c834618830c2),(294,p 0x19316a18b49544739839ca24318818c2),(589,p 0x19316a18b4933c739839ca1c318818c2)] ?_
  decide +kernel

theorem step144197 : Forces 13 101 11 [1,4,0,0,7,6,9,0,3,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step144198 : Forces 13 101 11 [1,4,10,0,7,6,9,0,3,8,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step144199 : Forces 13 101 11 [1,4,0,10,7,6,9,0,3,8,0,2] [] Required := by
  refine priced 10001 [(526,p 0xc98b50c5a4c94838a4184a0a34618830c2),(527,p 0x64c5a862d254941c420c2c418820c2),(1315,p 0x62d6)] ?_
  decide +kernel

theorem step144200 : Forces 13 101 11 [1,4,0,0,7,6,9,10,3,8,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144201 : Forces 13 101 11 [1,4,0,0,7,6,9,0,3,8,10,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step83328 : Forces 13 101 10 [1,4,0,0,7,6,9,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step144197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144198⟩, step144199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144200⟩, True.intro⟩, True.intro⟩, step144201⟩, True.intro⟩
  decide +kernel

theorem step83329 : Forces 13 101 10 [1,4,0,0,7,6,0,9,3,8,0,2] [] Required := by
  refine priced 9999 [(444,p 0x3262d4316918b41524e610728d34618830c2),(667,p 0x3262d4316918b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step83330 : Forces 13 101 10 [1,4,0,0,7,6,0,0,3,8,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step39990 : Forces 13 101 9 [1,4,0,0,7,6,0,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step83325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83326⟩, step83327⟩, True.intro⟩, True.intro⟩, step83328⟩, step83329⟩, True.intro⟩, True.intro⟩, step83330⟩, True.intro⟩
  decide +kernel

theorem step83331 : Forces 13 101 10 [1,4,0,0,7,6,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step83332 : Forces 13 101 10 [1,4,9,0,7,6,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step222299 : Forces 13 101 12 [1,4,0,9,7,6,0,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222300 : Forces 13 101 12 [1,4,11,9,7,6,0,0,3,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step315598 : Forces 13 101 13 [1,4,0,9,7,6,11,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315599 : Forces 13 101 13 [1,4,12,9,7,6,11,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step315600 : Forces 13 101 13 [1,4,0,9,7,6,11,12,3,0,8,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step315601 : Forces 13 101 13 [1,4,0,9,7,6,11,0,3,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step222301 : Forces 13 101 12 [1,4,0,9,7,6,11,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315600⟩, True.intro⟩, step315601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315602 : Forces 13 101 13 [1,4,0,9,7,6,0,11,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315603 : Forces 13 101 13 [1,4,12,9,7,6,0,11,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step315604 : Forces 13 101 13 [1,4,0,9,7,6,12,11,3,0,8,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step315605 : Forces 13 101 13 [1,4,0,9,7,6,0,11,3,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step222302 : Forces 13 101 12 [1,4,0,9,7,6,0,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step315602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315604⟩, True.intro⟩, True.intro⟩, step315605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222303 : Forces 13 101 12 [1,4,0,9,7,6,0,0,3,11,8,2] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step144202 : Forces 13 101 11 [1,4,0,9,7,6,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222301⟩, step222302⟩, True.intro⟩, step222303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83333 : Forces 13 101 10 [1,4,0,9,7,6,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144202
  decide +kernel

theorem step222304 : Forces 13 101 12 [1,4,0,0,7,6,9,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step222305 : Forces 13 101 12 [1,4,11,0,7,6,9,0,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step315606 : Forces 13 101 13 [1,4,0,11,7,6,9,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315607 : Forces 13 101 13 [1,4,12,11,7,6,9,0,3,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step315608 : Forces 13 101 13 [1,4,0,11,7,6,9,12,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step315609 : Forces 13 101 13 [1,4,0,11,7,6,9,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step222306 : Forces 13 101 12 [1,4,0,11,7,6,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315608⟩, True.intro⟩, step315609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315610 : Forces 13 101 13 [1,4,0,0,7,6,9,11,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step450760 : Forces 13 101 19 [1,4,12,0,7,6,9,11,3,0,8,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450955 : Forces 13 101 20 [1,4,12,18,7,6,9,11,3,0,8,2] [19] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450956 : Forces 13 101 20 [1,4,12,18,7,6,9,11,3,19,8,2] [] Required := by
  refine collision 5 9 9 12 29 ?_
  decide +kernel

theorem step450761 : Forces 13 101 19 [1,4,12,18,7,6,9,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step450955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450762 : Forces 13 101 19 [1,4,12,0,7,6,9,11,3,18,8,2] [] Required := by
  refine collision 5 8 9 11 26 ?_
  decide +kernel

theorem step450137 : Forces 13 101 18 [1,4,12,0,7,6,9,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step450760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447881 : Forces 13 101 17 [1,4,12,0,7,6,9,11,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step450137
  decide +kernel

theorem step440549 : Forces 13 101 16 [1,4,12,0,7,6,9,11,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step447881
  decide +kernel

theorem step422928 : Forces 13 101 15 [1,4,12,0,7,6,9,11,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step440549
  decide +kernel

theorem step385612 : Forces 13 101 14 [1,4,12,0,7,6,9,11,3,0,8,2] [] Required := by
  refine advance 7 9 ?_ step422928
  decide +kernel

theorem step315611 : Forces 13 101 13 [1,4,12,0,7,6,9,11,3,0,8,2] [] Required := by
  refine advance 4 6 ?_ step385612
  decide +kernel

theorem step315612 : Forces 13 101 13 [1,4,0,12,7,6,9,11,3,0,8,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step315613 : Forces 13 101 13 [1,4,0,0,7,6,9,11,3,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step222307 : Forces 13 101 12 [1,4,0,0,7,6,9,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step315610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315611⟩, step315612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222308 : Forces 13 101 12 [1,4,0,0,7,6,9,0,3,11,8,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step144203 : Forces 13 101 11 [1,4,0,0,7,6,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222305⟩, step222306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222307⟩, True.intro⟩, step222308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83334 : Forces 13 101 10 [1,4,0,0,7,6,9,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144203
  decide +kernel

theorem step222309 : Forces 13 101 12 [1,4,0,0,7,6,0,9,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step422929 : Forces 13 101 15 [1,4,11,0,7,6,0,9,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step422930 : Forces 13 101 15 [1,4,11,14,7,6,0,9,3,0,8,2] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c8),(172,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step450138 : Forces 13 101 18 [1,4,11,0,7,6,14,9,3,0,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450139 : Forces 13 101 18 [1,4,11,17,7,6,14,9,3,0,8,2] [] Required := by
  refine collision 1 4 5 9 32 ?_
  decide +kernel

theorem step450140 : Forces 13 101 18 [1,4,11,0,7,6,14,9,3,17,8,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step447882 : Forces 13 101 17 [1,4,11,0,7,6,14,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step450138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440550 : Forces 13 101 16 [1,4,11,0,7,6,14,9,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step447882
  decide +kernel

theorem step422931 : Forces 13 101 15 [1,4,11,0,7,6,14,9,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step440550
  decide +kernel

theorem step422932 : Forces 13 101 15 [1,4,11,0,7,6,0,9,3,14,8,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step385613 : Forces 13 101 14 [1,4,11,0,7,6,0,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step422929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422930⟩, True.intro⟩, True.intro⟩, step422931⟩, True.intro⟩, True.intro⟩, step422932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315614 : Forces 13 101 13 [1,4,11,0,7,6,0,9,3,0,8,2] [] Required := by
  refine advance 4 6 ?_ step385613
  decide +kernel

theorem step222310 : Forces 13 101 12 [1,4,11,0,7,6,0,9,3,0,8,2] [] Required := by
  refine advance 7 9 ?_ step315614
  decide +kernel

theorem step222311 : Forces 13 101 12 [1,4,0,11,7,6,0,9,3,0,8,2] [] Required := by
  refine priced 9999 [(727,p 0xc98a48c520a92730939439c834618830c2),(182,p 0xc98a48c520a92730939439c82c418820c2),(909,p 0x5294)] ?_
  decide +kernel

theorem step222312 : Forces 13 101 12 [1,4,0,0,7,6,11,9,3,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x64c5246290294714a30f34518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step222313 : Forces 13 101 12 [1,4,0,0,7,6,0,9,3,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step144204 : Forces 13 101 11 [1,4,0,0,7,6,0,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step222309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222310⟩, step222311⟩, True.intro⟩, True.intro⟩, step222312⟩, True.intro⟩, True.intro⟩, step222313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83335 : Forces 13 101 10 [1,4,0,0,7,6,0,9,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144204
  decide +kernel

theorem step83336 : Forces 13 101 10 [1,4,0,0,7,6,0,0,3,9,8,2] [] Required := by
  refine priced 9999 [(476,p 0x55320e60e728d1c318818c2),(1429,p 0x54f1ce60e728d1c318818c2),(1428,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step39991 : Forces 13 101 9 [1,4,0,0,7,6,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83332⟩, step83333⟩, True.intro⟩, True.intro⟩, step83334⟩, step83335⟩, True.intro⟩, step83336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18015 : Forces 13 101 8 [1,4,0,0,7,6,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step39985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39986⟩, step39987⟩, True.intro⟩, True.intro⟩, step39988⟩, step39989⟩, True.intro⟩, step39990⟩, step39991⟩, True.intro⟩
  decide +kernel

theorem step39992 : Forces 13 101 9 [1,4,0,0,0,6,7,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step39993 : Forces 13 101 9 [1,4,8,0,0,6,7,0,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step39994 : Forces 13 101 9 [1,4,0,8,0,6,7,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step83337 : Forces 13 101 10 [1,4,0,0,8,6,7,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step83338 : Forces 13 101 10 [1,4,9,0,8,6,7,0,3,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step83339 : Forces 13 101 10 [1,4,0,9,8,6,7,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0xcb2629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step83340 : Forces 13 101 10 [1,4,0,0,8,6,7,9,3,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0xcb26292314814a38f34518828c2),(294,p 0x659314916a40f2c518828c2),(294,p 0x659314916a40d2c518828c2),(589,p 0x32c94a48b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step144205 : Forces 13 101 11 [1,4,0,0,8,6,7,0,3,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step144206 : Forces 13 101 11 [1,4,10,0,8,6,7,0,3,9,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step144207 : Forces 13 101 11 [1,4,0,10,8,6,7,0,3,9,0,2] [] Required := by
  refine priced 10001 [(526,p 0xc98b50c5a4c94838a4184a0a34618830c2),(527,p 0x64c5a862d254941c420c2c418820c2),(1315,p 0x62d6)] ?_
  decide +kernel

theorem step144208 : Forces 13 101 11 [1,4,0,0,8,6,7,10,3,9,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step144209 : Forces 13 101 11 [1,4,0,0,8,6,7,0,3,9,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step83341 : Forces 13 101 10 [1,4,0,0,8,6,7,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step144205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144206⟩, step144207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144208⟩, True.intro⟩, True.intro⟩, step144209⟩, True.intro⟩
  decide +kernel

theorem step144210 : Forces 13 101 11 [1,4,0,0,8,6,7,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step144211 : Forces 13 101 11 [1,4,10,0,8,6,7,0,3,0,9,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step315615 : Forces 13 101 13 [1,4,0,10,8,6,7,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315616 : Forces 13 101 13 [1,4,12,10,8,6,7,0,3,0,9,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step315617 : Forces 13 101 13 [1,4,0,10,8,6,7,12,3,0,9,2] [] Required := by
  refine priced 9997 [(357,p 0x19314918a40c51c528c44618830c2),(357,p 0xc98a48c520628e3c518828c2),(1072,p 0xa52818c6)] ?_
  decide +kernel

theorem step315618 : Forces 13 101 13 [1,4,0,10,8,6,7,0,3,12,9,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step222314 : Forces 13 101 12 [1,4,0,10,8,6,7,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315617⟩, True.intro⟩, step315618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144212 : Forces 13 101 11 [1,4,0,10,8,6,7,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222314
  decide +kernel

theorem step144213 : Forces 13 101 11 [1,4,0,0,8,6,7,10,3,0,9,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step144214 : Forces 13 101 11 [1,4,0,0,8,6,7,0,3,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step83342 : Forces 13 101 10 [1,4,0,0,8,6,7,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144211⟩, step144212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144213⟩, True.intro⟩, step144214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39995 : Forces 13 101 9 [1,4,0,0,8,6,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83338⟩, step83339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83340⟩, True.intro⟩, step83341⟩, step83342⟩, True.intro⟩
  decide +kernel

theorem step39996 : Forces 13 101 9 [1,4,0,0,0,6,7,8,3,0,0,2] [] Required := by
  refine priced 9999 [(89,p 0x659314918a40c51c528c4d33c618830c2),(268,p 0x659314918a40a51c528c4cf34518828c2),(893,p 0xcb262923cd24418820c2),(268,p 0xcaa52923c91c318818c2)] ?_
  decide +kernel

theorem step83343 : Forces 13 101 10 [1,4,0,0,0,6,7,0,3,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step83344 : Forces 13 101 10 [1,4,9,0,0,6,7,0,3,8,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step83345 : Forces 13 101 10 [1,4,0,9,0,6,7,0,3,8,0,2] [] Required := by
  refine priced 10002 [(517,p 0x3262d431692a520e25061e39482c418820c2),(173,p 0x3262d431692a4a0e21061e39482c418820c2),(517,p 0x3262d431692a4a0e21061e394824418820c2),(345,p 0x3262d43169264a0e21061e314824418820c2),(345,p 0xc5ac294a)] ?_
  decide +kernel

theorem step144215 : Forces 13 101 11 [1,4,0,0,9,6,7,0,3,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step144216 : Forces 13 101 11 [1,4,10,0,9,6,7,0,3,8,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step144217 : Forces 13 101 11 [1,4,0,10,9,6,7,0,3,8,0,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c5a862d254941c4a0c2c418820c2),(714,p 0x62d6)] ?_
  decide +kernel

theorem step144218 : Forces 13 101 11 [1,4,0,0,9,6,7,10,3,8,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step144219 : Forces 13 101 11 [1,4,0,0,9,6,7,0,3,8,10,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step83346 : Forces 13 101 10 [1,4,0,0,9,6,7,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step144215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144216⟩, step144217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144218⟩, True.intro⟩, True.intro⟩, step144219⟩, True.intro⟩
  decide +kernel

theorem step83347 : Forces 13 101 10 [1,4,0,0,0,6,7,9,3,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step83348 : Forces 13 101 10 [1,4,0,0,0,6,7,0,3,8,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step39997 : Forces 13 101 9 [1,4,0,0,0,6,7,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step83343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83344⟩, step83345⟩, step83346⟩, True.intro⟩, True.intro⟩, step83347⟩, True.intro⟩, True.intro⟩, step83348⟩, True.intro⟩
  decide +kernel

theorem step83349 : Forces 13 101 10 [1,4,0,0,0,6,7,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step83350 : Forces 13 101 10 [1,4,9,0,0,6,7,0,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step222315 : Forces 13 101 12 [1,4,0,9,0,6,7,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step315619 : Forces 13 101 13 [1,4,11,9,0,6,7,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step315620 : Forces 13 101 13 [1,4,11,9,12,6,7,0,3,0,8,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step315621 : Forces 13 101 13 [1,4,11,9,0,6,7,12,3,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step315622 : Forces 13 101 13 [1,4,11,9,0,6,7,0,3,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step222316 : Forces 13 101 12 [1,4,11,9,0,6,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315620⟩, True.intro⟩, True.intro⟩, step315621⟩, True.intro⟩, step315622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315623 : Forces 13 101 13 [1,4,0,9,11,6,7,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315624 : Forces 13 101 13 [1,4,12,9,11,6,7,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step315625 : Forces 13 101 13 [1,4,0,9,11,6,7,12,3,0,8,2] [] Required := by
  refine priced 61 [(1,p 0x326292314818a38c518528a44718838c2),(2,p 0x326292314818a38c518528a3c718838c2),(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step315626 : Forces 13 101 13 [1,4,0,9,11,6,7,0,3,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step222317 : Forces 13 101 12 [1,4,0,9,11,6,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315625⟩, True.intro⟩, step315626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315627 : Forces 13 101 13 [1,4,0,9,0,6,7,11,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315628 : Forces 13 101 13 [1,4,12,9,0,6,7,11,3,0,8,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step315629 : Forces 13 101 13 [1,4,0,9,12,6,7,11,3,0,8,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step315630 : Forces 13 101 13 [1,4,0,9,0,6,7,11,3,12,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step222318 : Forces 13 101 12 [1,4,0,9,0,6,7,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step315627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315628⟩, True.intro⟩, step315629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315631 : Forces 13 101 13 [1,4,0,9,0,6,7,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step315632 : Forces 13 101 13 [1,4,12,9,0,6,7,0,3,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step315633 : Forces 13 101 13 [1,4,0,9,12,6,7,0,3,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step315634 : Forces 13 101 13 [1,4,0,9,0,6,7,12,3,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step222319 : Forces 13 101 12 [1,4,0,9,0,6,7,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step315631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315632⟩, True.intro⟩, step315633⟩, True.intro⟩, True.intro⟩, step315634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144220 : Forces 13 101 11 [1,4,0,9,0,6,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222316⟩, True.intro⟩, step222317⟩, True.intro⟩, True.intro⟩, step222318⟩, True.intro⟩, step222319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83351 : Forces 13 101 10 [1,4,0,9,0,6,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144220
  decide +kernel

theorem step222320 : Forces 13 101 12 [1,4,0,0,9,6,7,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step222321 : Forces 13 101 12 [1,4,11,0,9,6,7,0,3,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step315635 : Forces 13 101 13 [1,4,0,11,9,6,7,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315636 : Forces 13 101 13 [1,4,12,11,9,6,7,0,3,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step315637 : Forces 13 101 13 [1,4,0,11,9,6,7,12,3,0,8,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step315638 : Forces 13 101 13 [1,4,0,11,9,6,7,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step222322 : Forces 13 101 12 [1,4,0,11,9,6,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315637⟩, True.intro⟩, step315638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315639 : Forces 13 101 13 [1,4,0,0,9,6,7,11,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step315640 : Forces 13 101 13 [1,4,12,0,9,6,7,11,3,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x64c5246290314718a30a51498e41872083902),(2,p 0x54a5242108)] ?_
  decide +kernel

theorem step315641 : Forces 13 101 13 [1,4,0,12,9,6,7,11,3,0,8,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step315642 : Forces 13 101 13 [1,4,0,0,9,6,7,11,3,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step222323 : Forces 13 101 12 [1,4,0,0,9,6,7,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step315639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315640⟩, step315641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222324 : Forces 13 101 12 [1,4,0,0,9,6,7,0,3,11,8,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step144221 : Forces 13 101 11 [1,4,0,0,9,6,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222321⟩, step222322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222323⟩, True.intro⟩, step222324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83352 : Forces 13 101 10 [1,4,0,0,9,6,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144221
  decide +kernel

theorem step83353 : Forces 13 101 10 [1,4,0,0,0,6,7,9,3,0,8,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c524529044d24418820c2),(1428,p 0x59218c6)] ?_
  decide +kernel

theorem step83354 : Forces 13 101 10 [1,4,0,0,0,6,7,0,3,9,8,2] [] Required := by
  refine priced 10000 [(556,p 0x54941c4a0c3cd24418820c2),(555,p 0x4c941c420c3cd24418820c2),(1111,p 0x26420e34b1c318818c2),(1111,p 0x162108)] ?_
  decide +kernel

theorem step39998 : Forces 13 101 9 [1,4,0,0,0,6,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83350⟩, step83351⟩, step83352⟩, True.intro⟩, True.intro⟩, step83353⟩, True.intro⟩, step83354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18016 : Forces 13 101 8 [1,4,0,0,0,6,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step39992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39993⟩, step39994⟩, step39995⟩, True.intro⟩, True.intro⟩, step39996⟩, True.intro⟩, step39997⟩, step39998⟩, True.intro⟩
  decide +kernel

theorem step39999 : Forces 13 101 9 [1,4,0,0,0,6,0,7,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step40000 : Forces 13 101 9 [1,4,8,0,0,6,0,7,3,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x659314918a41524e62668c41852082902),(1,p 0x659314914a41324e61e68a41842082102),(3,p 0x3252941ce7162108)] ?_
  decide +kernel

theorem step83355 : Forces 13 101 10 [1,4,0,8,0,6,0,7,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step83356 : Forces 13 101 10 [1,4,9,8,0,6,0,7,3,0,0,2] [] Required := by
  refine priced 10004 [(390,p 0x32c98a48c520a9473131ca40c51862883142),(129,p 0xcb2629231482649cc3c62902946),(520,p 0xcb2629229482649cc3c62902946),(130,p 0xcb2629229482649cc3462902946)] ?_
  decide +kernel

theorem step83357 : Forces 13 101 10 [1,4,0,8,9,6,0,7,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step83358 : Forces 13 101 10 [1,4,0,8,0,6,9,7,3,0,0,2] [] Required := by
  refine priced 10001 [(357,p 0x32c98a48c520628e294626494834618830c2),(143,p 0x1964c524629029472239482c418820c2),(786,p 0xcb2529229481a314824418820c2),(1071,p 0x62d6)] ?_
  decide +kernel

theorem step83359 : Forces 13 101 10 [1,4,0,8,0,6,0,7,3,9,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step315643 : Forces 13 101 13 [1,4,0,8,0,6,0,7,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step385614 : Forces 13 101 14 [1,4,12,8,0,6,0,7,3,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step385615 : Forces 13 101 14 [1,4,12,8,13,6,0,7,3,0,9,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step385616 : Forces 13 101 14 [1,4,12,8,0,6,13,7,3,0,9,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step385617 : Forces 13 101 14 [1,4,12,8,0,6,0,7,3,13,9,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step315644 : Forces 13 101 13 [1,4,12,8,0,6,0,7,3,0,9,2] [] Required := by
  refine splitGap ?_ step385614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385615⟩, True.intro⟩, step385616⟩, True.intro⟩, True.intro⟩, step385617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315645 : Forces 13 101 13 [1,4,0,8,12,6,0,7,3,0,9,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step315646 : Forces 13 101 13 [1,4,0,8,0,6,12,7,3,0,9,2] [] Required := by
  refine priced 25 [(1,p 0xc98a48c520528e294626414834618830c2),(2,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step315647 : Forces 13 101 13 [1,4,0,8,0,6,0,7,3,12,9,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step222325 : Forces 13 101 12 [1,4,0,8,0,6,0,7,3,0,9,2] [] Required := by
  refine splitGap ?_ step315643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315644⟩, True.intro⟩, step315645⟩, True.intro⟩, step315646⟩, True.intro⟩, True.intro⟩, step315647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144222 : Forces 13 101 11 [1,4,0,8,0,6,0,7,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222325
  decide +kernel

theorem step83360 : Forces 13 101 10 [1,4,0,8,0,6,0,7,3,0,9,2] [] Required := by
  refine advance 7 9 ?_ step144222
  decide +kernel

theorem step40001 : Forces 13 101 9 [1,4,0,8,0,6,0,7,3,0,0,2] [] Required := by
  refine splitGap ?_ step83355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83356⟩, True.intro⟩, step83357⟩, True.intro⟩, step83358⟩, True.intro⟩, True.intro⟩, step83359⟩, step83360⟩, True.intro⟩
  decide +kernel

theorem step40002 : Forces 13 101 9 [1,4,0,0,8,6,0,7,3,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x659314918a41524e612728f34618830c2),(694,p 0x659314918a41524e612728d2c518828c2),(139,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step40003 : Forces 13 101 9 [1,4,0,0,0,6,8,7,3,0,0,2] [] Required := by
  refine priced 10002 [(417,p 0x659314918a40c51c5a8c4d334618830c2),(416,p 0x1964c52452903cd24418820c2),(625,p 0xcaa529234924318818c2)] ?_
  decide +kernel

theorem step40004 : Forces 13 101 9 [1,4,0,0,0,6,0,7,3,8,0,2] [] Required := by
  refine priced 10001 [(104,p 0x64c5a862d231682a51cc4cd34518828c2),(313,p 0x64c5a862d231682a49cc44d34518828c2),(104,p 0x64c5a862d231682a49cc44d2c418820c2),(729,p 0x64c5a862d231682649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step40005 : Forces 13 101 9 [1,4,0,0,0,6,0,7,3,0,8,2] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step18017 : Forces 13 101 8 [1,4,0,0,0,6,0,7,3,0,0,2] [] Required := by
  refine splitGap ?_ step39999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40000⟩, step40001⟩, step40002⟩, True.intro⟩, step40003⟩, True.intro⟩, True.intro⟩, step40004⟩, step40005⟩, True.intro⟩
  decide +kernel

end Pure13L101
