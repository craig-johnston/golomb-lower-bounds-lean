import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33188 : Forces 13 101 9 [1,3,0,0,7,6,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step33189 : Forces 13 101 9 [1,3,8,0,7,6,0,0,5,0,0,2] [] Required := by
  refine priced 10005 [(556,p 0x659314932a92730939478c41862083102),(555,p 0x32a94a4933c73982108),(556,p 0x32a94a4913c73982108),(555,p 0xcaa529244739c2108),(1111,p 0x32529444739c2108)] ?_
  decide +kernel

theorem step71263 : Forces 13 101 10 [1,3,0,8,7,6,0,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step71264 : Forces 13 101 10 [1,3,9,8,7,6,0,0,5,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step71265 : Forces 13 101 10 [1,3,0,8,7,6,9,0,5,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step71266 : Forces 13 101 10 [1,3,0,8,7,6,0,9,5,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step129348 : Forces 13 101 11 [1,3,0,8,7,6,0,0,5,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129349 : Forces 13 101 11 [1,3,10,8,7,6,0,0,5,9,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step204137 : Forces 13 101 12 [1,3,0,8,7,6,10,0,5,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204138 : Forces 13 101 12 [1,3,11,8,7,6,10,0,5,9,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step204139 : Forces 13 101 12 [1,3,0,8,7,6,10,11,5,9,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step204140 : Forces 13 101 12 [1,3,0,8,7,6,10,0,5,9,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step129350 : Forces 13 101 11 [1,3,0,8,7,6,10,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step204137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204139⟩, True.intro⟩, True.intro⟩, step204140⟩, True.intro⟩
  decide +kernel

theorem step129351 : Forces 13 101 11 [1,3,0,8,7,6,0,10,5,9,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step129352 : Forces 13 101 11 [1,3,0,8,7,6,0,0,5,9,10,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step71267 : Forces 13 101 10 [1,3,0,8,7,6,0,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step129348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129350⟩, step129351⟩, True.intro⟩, True.intro⟩, step129352⟩, True.intro⟩
  decide +kernel

theorem step129353 : Forces 13 101 11 [1,3,0,8,7,6,0,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step129354 : Forces 13 101 11 [1,3,10,8,7,6,0,0,5,0,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step294956 : Forces 13 101 13 [1,3,0,8,7,6,10,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294957 : Forces 13 101 13 [1,3,12,8,7,6,10,0,5,0,9,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step294958 : Forces 13 101 13 [1,3,0,8,7,6,10,12,5,0,9,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step294959 : Forces 13 101 13 [1,3,0,8,7,6,10,0,5,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step204141 : Forces 13 101 12 [1,3,0,8,7,6,10,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294958⟩, True.intro⟩, step294959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129355 : Forces 13 101 11 [1,3,0,8,7,6,10,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204141
  decide +kernel

theorem step129356 : Forces 13 101 11 [1,3,0,8,7,6,0,10,5,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step129357 : Forces 13 101 11 [1,3,0,8,7,6,0,0,5,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step71268 : Forces 13 101 10 [1,3,0,8,7,6,0,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129355⟩, step129356⟩, True.intro⟩, step129357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33190 : Forces 13 101 9 [1,3,0,8,7,6,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71265⟩, step71266⟩, True.intro⟩, step71267⟩, step71268⟩, True.intro⟩
  decide +kernel

theorem step71269 : Forces 13 101 10 [1,3,0,0,7,6,8,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step71270 : Forces 13 101 10 [1,3,9,0,7,6,8,0,5,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step129358 : Forces 13 101 11 [1,3,0,9,7,6,8,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step129359 : Forces 13 101 11 [1,3,10,9,7,6,8,0,5,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step129360 : Forces 13 101 11 [1,3,0,9,7,6,8,10,5,0,0,2] [] Required := by
  refine priced 10002 [(441,p 0x1964c524629034618820c2),(147,p 0x1964c524629024418820c2),(687,p 0xcb2629224418820c2),(49,p 0xcb262921c318818c2),(147,p 0xcaa52921c318818c2)] ?_
  decide +kernel

theorem step204142 : Forces 13 101 12 [1,3,0,9,7,6,8,0,5,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204143 : Forces 13 101 12 [1,3,11,9,7,6,8,0,5,10,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step204144 : Forces 13 101 12 [1,3,0,9,7,6,8,11,5,10,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204145 : Forces 13 101 12 [1,3,0,9,7,6,8,0,5,10,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step129361 : Forces 13 101 11 [1,3,0,9,7,6,8,0,5,10,0,2] [] Required := by
  refine splitGap ?_ step204142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204144⟩, True.intro⟩, True.intro⟩, step204145⟩, True.intro⟩
  decide +kernel

theorem step204146 : Forces 13 101 12 [1,3,0,9,7,6,8,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step204147 : Forces 13 101 12 [1,3,11,9,7,6,8,0,5,0,10,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step204148 : Forces 13 101 12 [1,3,0,9,7,6,8,11,5,0,10,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204149 : Forces 13 101 12 [1,3,0,9,7,6,8,0,5,11,10,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step129362 : Forces 13 101 11 [1,3,0,9,7,6,8,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step204146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204148⟩, True.intro⟩, step204149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71271 : Forces 13 101 10 [1,3,0,9,7,6,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129360⟩, True.intro⟩, step129361⟩, step129362⟩, True.intro⟩
  decide +kernel

theorem step71272 : Forces 13 101 10 [1,3,0,0,7,6,8,9,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step71273 : Forces 13 101 10 [1,3,0,0,7,6,8,0,5,9,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step129363 : Forces 13 101 11 [1,3,0,0,7,6,8,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step129364 : Forces 13 101 11 [1,3,10,0,7,6,8,0,5,0,9,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step294960 : Forces 13 101 13 [1,3,0,10,7,6,8,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294961 : Forces 13 101 13 [1,3,12,10,7,6,8,0,5,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step294962 : Forces 13 101 13 [1,3,0,10,7,6,8,12,5,0,9,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step294963 : Forces 13 101 13 [1,3,0,10,7,6,8,0,5,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step204150 : Forces 13 101 12 [1,3,0,10,7,6,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294962⟩, True.intro⟩, step294963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129365 : Forces 13 101 11 [1,3,0,10,7,6,8,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204150
  decide +kernel

theorem step294964 : Forces 13 101 13 [1,3,0,0,7,6,8,10,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294965 : Forces 13 101 13 [1,3,12,0,7,6,8,10,5,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294966 : Forces 13 101 13 [1,3,0,12,7,6,8,10,5,0,9,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step294967 : Forces 13 101 13 [1,3,0,0,7,6,8,10,5,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step204151 : Forces 13 101 12 [1,3,0,0,7,6,8,10,5,0,9,2] [] Required := by
  refine splitGap ?_ step294964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294965⟩, step294966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129366 : Forces 13 101 11 [1,3,0,0,7,6,8,10,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204151
  decide +kernel

theorem step129367 : Forces 13 101 11 [1,3,0,0,7,6,8,0,5,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step71274 : Forces 13 101 10 [1,3,0,0,7,6,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129364⟩, step129365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129366⟩, True.intro⟩, step129367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33191 : Forces 13 101 9 [1,3,0,0,7,6,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71270⟩, step71271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71272⟩, True.intro⟩, step71273⟩, step71274⟩, True.intro⟩
  decide +kernel

theorem step33192 : Forces 13 101 9 [1,3,0,0,7,6,0,8,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step33193 : Forces 13 101 9 [1,3,0,0,7,6,0,0,5,8,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step71275 : Forces 13 101 10 [1,3,0,0,7,6,0,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step71276 : Forces 13 101 10 [1,3,9,0,7,6,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step204152 : Forces 13 101 12 [1,3,0,9,7,6,0,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step204153 : Forces 13 101 12 [1,3,11,9,7,6,0,0,5,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step294968 : Forces 13 101 13 [1,3,0,9,7,6,11,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294969 : Forces 13 101 13 [1,3,12,9,7,6,11,0,5,0,8,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step294970 : Forces 13 101 13 [1,3,0,9,7,6,11,12,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step294971 : Forces 13 101 13 [1,3,0,9,7,6,11,0,5,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step204154 : Forces 13 101 12 [1,3,0,9,7,6,11,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294970⟩, True.intro⟩, step294971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204155 : Forces 13 101 12 [1,3,0,9,7,6,0,11,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204156 : Forces 13 101 12 [1,3,0,9,7,6,0,0,5,11,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step129368 : Forces 13 101 11 [1,3,0,9,7,6,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step204152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204154⟩, step204155⟩, True.intro⟩, step204156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71277 : Forces 13 101 10 [1,3,0,9,7,6,0,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129368
  decide +kernel

theorem step204157 : Forces 13 101 12 [1,3,0,0,7,6,9,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step204158 : Forces 13 101 12 [1,3,11,0,7,6,9,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step294972 : Forces 13 101 13 [1,3,0,11,7,6,9,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294973 : Forces 13 101 13 [1,3,12,11,7,6,9,0,5,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step294974 : Forces 13 101 13 [1,3,0,11,7,6,9,12,5,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step294975 : Forces 13 101 13 [1,3,0,11,7,6,9,0,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step204159 : Forces 13 101 12 [1,3,0,11,7,6,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294974⟩, True.intro⟩, step294975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294976 : Forces 13 101 13 [1,3,0,0,7,6,9,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294977 : Forces 13 101 13 [1,3,12,0,7,6,9,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step294978 : Forces 13 101 13 [1,3,0,12,7,6,9,11,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step294979 : Forces 13 101 13 [1,3,0,0,7,6,9,11,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step204160 : Forces 13 101 12 [1,3,0,0,7,6,9,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step294976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294977⟩, step294978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294980 : Forces 13 101 13 [1,3,0,0,7,6,9,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step294981 : Forces 13 101 13 [1,3,12,0,7,6,9,0,5,11,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step294982 : Forces 13 101 13 [1,3,0,12,7,6,9,0,5,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step294983 : Forces 13 101 13 [1,3,0,0,7,6,9,12,5,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step204161 : Forces 13 101 12 [1,3,0,0,7,6,9,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step294980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294981⟩, step294982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129369 : Forces 13 101 11 [1,3,0,0,7,6,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step204157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204158⟩, step204159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204160⟩, True.intro⟩, step204161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71278 : Forces 13 101 10 [1,3,0,0,7,6,9,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129369
  decide +kernel

theorem step204162 : Forces 13 101 12 [1,3,0,0,7,6,0,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step204163 : Forces 13 101 12 [1,3,11,0,7,6,0,9,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step294984 : Forces 13 101 13 [1,3,0,11,7,6,0,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294985 : Forces 13 101 13 [1,3,12,11,7,6,0,9,5,0,8,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step294986 : Forces 13 101 13 [1,3,0,11,7,6,12,9,5,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step437063 : Forces 13 101 16 [1,3,0,11,7,6,0,9,5,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step437064 : Forces 13 101 16 [1,3,15,11,7,6,0,9,5,12,8,2] [] Required := by
  refine collision 1 5 7 12 36 ?_
  decide +kernel

theorem step437065 : Forces 13 101 16 [1,3,0,11,7,6,15,9,5,12,8,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step415965 : Forces 13 101 15 [1,3,0,11,7,6,0,9,5,12,8,2] [] Required := by
  refine splitGap ?_ step437063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372808 : Forces 13 101 14 [1,3,0,11,7,6,0,9,5,12,8,2] [] Required := by
  refine advance 7 9 ?_ step415965
  decide +kernel

theorem step294987 : Forces 13 101 13 [1,3,0,11,7,6,0,9,5,12,8,2] [] Required := by
  refine advance 4 6 ?_ step372808
  decide +kernel

theorem step204164 : Forces 13 101 12 [1,3,0,11,7,6,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294986⟩, True.intro⟩, True.intro⟩, step294987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294988 : Forces 13 101 13 [1,3,0,0,7,6,11,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294989 : Forces 13 101 13 [1,3,12,0,7,6,11,9,5,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step294990 : Forces 13 101 13 [1,3,0,12,7,6,11,9,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step294991 : Forces 13 101 13 [1,3,0,0,7,6,11,9,5,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step204165 : Forces 13 101 12 [1,3,0,0,7,6,11,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294989⟩, step294990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294992 : Forces 13 101 13 [1,3,0,0,7,6,0,9,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step294993 : Forces 13 101 13 [1,3,12,0,7,6,0,9,5,11,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step294994 : Forces 13 101 13 [1,3,0,12,7,6,0,9,5,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step294995 : Forces 13 101 13 [1,3,0,0,7,6,12,9,5,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step204166 : Forces 13 101 12 [1,3,0,0,7,6,0,9,5,11,8,2] [] Required := by
  refine splitGap ?_ step294992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294993⟩, step294994⟩, True.intro⟩, True.intro⟩, step294995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129370 : Forces 13 101 11 [1,3,0,0,7,6,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step204162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204163⟩, step204164⟩, True.intro⟩, True.intro⟩, step204165⟩, True.intro⟩, True.intro⟩, step204166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71279 : Forces 13 101 10 [1,3,0,0,7,6,0,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129370
  decide +kernel

theorem step71280 : Forces 13 101 10 [1,3,0,0,7,6,0,0,5,9,8,2] [] Required := by
  refine priced 10000 [(769,p 0x5511ce60e728d24318818c2),(769,p 0x5511ce60e728d1c318818c2),(770,p 0x54f1ce60e728d1c318818c2),(769,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step33194 : Forces 13 101 9 [1,3,0,0,7,6,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step71275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71276⟩, step71277⟩, True.intro⟩, True.intro⟩, step71278⟩, step71279⟩, True.intro⟩, step71280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14662 : Forces 13 101 8 [1,3,0,0,7,6,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33189⟩, step33190⟩, True.intro⟩, True.intro⟩, step33191⟩, step33192⟩, True.intro⟩, step33193⟩, step33194⟩, True.intro⟩
  decide +kernel

theorem step33195 : Forces 13 101 9 [1,3,0,0,0,6,7,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step71281 : Forces 13 101 10 [1,3,8,0,0,6,7,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step71282 : Forces 13 101 10 [1,3,8,9,0,6,7,0,5,0,0,2] [] Required := by
  refine priced 10001 [(323,p 0x32c98a495250712830f1ca40c51852882942),(967,p 0x6593149264a0e21061e3148),(968,p 0xcaa52924c841c314a),(161,p 0x62d6)] ?_
  decide +kernel

theorem step71283 : Forces 13 101 10 [1,3,8,0,9,6,7,0,5,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a495290712830841478c41852082902),(834,p 0x32a94a4884202108),(1666,p 0x64a5284210)] ?_
  decide +kernel

theorem step71284 : Forces 13 101 10 [1,3,8,0,0,6,7,9,5,0,0,2] [] Required := by
  refine priced 10001 [(714,p 0x1964c524529029472258841842082102),(1072,p 0x65729491e58841842082102),(1071,p 0x19294a1a2108)] ?_
  decide +kernel

theorem step71285 : Forces 13 101 10 [1,3,8,0,0,6,7,0,5,9,0,2] [] Required := by
  refine priced 8 [(1,p 0x3262d431692a4a0e25061e68a41842082102),(1,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step71286 : Forces 13 101 10 [1,3,8,0,0,6,7,0,5,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33196 : Forces 13 101 9 [1,3,8,0,0,6,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71282⟩, step71283⟩, True.intro⟩, True.intro⟩, step71284⟩, True.intro⟩, step71285⟩, step71286⟩, True.intro⟩
  decide +kernel

theorem step71287 : Forces 13 101 10 [1,3,0,8,0,6,7,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step71288 : Forces 13 101 10 [1,3,9,8,0,6,7,0,5,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step129371 : Forces 13 101 11 [1,3,0,8,9,6,7,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step129372 : Forces 13 101 11 [1,3,10,8,9,6,7,0,5,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step129373 : Forces 13 101 11 [1,3,0,8,9,6,7,10,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129374 : Forces 13 101 11 [1,3,0,8,9,6,7,0,5,10,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step204167 : Forces 13 101 12 [1,3,0,8,9,6,7,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step204168 : Forces 13 101 12 [1,3,11,8,9,6,7,0,5,0,10,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step204169 : Forces 13 101 12 [1,3,0,8,9,6,7,11,5,0,10,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step204170 : Forces 13 101 12 [1,3,0,8,9,6,7,0,5,11,10,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step129375 : Forces 13 101 11 [1,3,0,8,9,6,7,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step204167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204169⟩, True.intro⟩, step204170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71289 : Forces 13 101 10 [1,3,0,8,9,6,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129373⟩, True.intro⟩, step129374⟩, step129375⟩, True.intro⟩
  decide +kernel

theorem step71290 : Forces 13 101 10 [1,3,0,8,0,6,7,9,5,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step71291 : Forces 13 101 10 [1,3,0,8,0,6,7,0,5,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step129376 : Forces 13 101 11 [1,3,0,8,0,6,7,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step129377 : Forces 13 101 11 [1,3,10,8,0,6,7,0,5,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step294996 : Forces 13 101 13 [1,3,0,8,10,6,7,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294997 : Forces 13 101 13 [1,3,12,8,10,6,7,0,5,0,9,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step294998 : Forces 13 101 13 [1,3,0,8,10,6,7,12,5,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step294999 : Forces 13 101 13 [1,3,0,8,10,6,7,0,5,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step204171 : Forces 13 101 12 [1,3,0,8,10,6,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294998⟩, True.intro⟩, step294999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129378 : Forces 13 101 11 [1,3,0,8,10,6,7,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204171
  decide +kernel

theorem step295000 : Forces 13 101 13 [1,3,0,8,0,6,7,10,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295001 : Forces 13 101 13 [1,3,12,8,0,6,7,10,5,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295002 : Forces 13 101 13 [1,3,0,8,12,6,7,10,5,0,9,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step295003 : Forces 13 101 13 [1,3,0,8,0,6,7,10,5,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step204172 : Forces 13 101 12 [1,3,0,8,0,6,7,10,5,0,9,2] [] Required := by
  refine splitGap ?_ step295000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295001⟩, True.intro⟩, step295002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129379 : Forces 13 101 11 [1,3,0,8,0,6,7,10,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204172
  decide +kernel

theorem step295004 : Forces 13 101 13 [1,3,0,8,0,6,7,0,5,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295005 : Forces 13 101 13 [1,3,12,8,0,6,7,0,5,10,9,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step295006 : Forces 13 101 13 [1,3,0,8,12,6,7,0,5,10,9,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step295007 : Forces 13 101 13 [1,3,0,8,0,6,7,12,5,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step204173 : Forces 13 101 12 [1,3,0,8,0,6,7,0,5,10,9,2] [] Required := by
  refine splitGap ?_ step295004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295005⟩, True.intro⟩, step295006⟩, True.intro⟩, True.intro⟩, step295007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129380 : Forces 13 101 11 [1,3,0,8,0,6,7,0,5,10,9,2] [] Required := by
  refine advance 10 12 ?_ step204173
  decide +kernel

theorem step71292 : Forces 13 101 10 [1,3,0,8,0,6,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129377⟩, True.intro⟩, step129378⟩, True.intro⟩, True.intro⟩, step129379⟩, True.intro⟩, step129380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33197 : Forces 13 101 9 [1,3,0,8,0,6,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71288⟩, True.intro⟩, step71289⟩, True.intro⟩, True.intro⟩, step71290⟩, True.intro⟩, step71291⟩, step71292⟩, True.intro⟩
  decide +kernel

theorem step71293 : Forces 13 101 10 [1,3,0,0,8,6,7,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step71294 : Forces 13 101 10 [1,3,9,0,8,6,7,0,5,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step129381 : Forces 13 101 11 [1,3,0,9,8,6,7,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step129382 : Forces 13 101 11 [1,3,10,9,8,6,7,0,5,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step129383 : Forces 13 101 11 [1,3,0,9,8,6,7,10,5,0,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step204174 : Forces 13 101 12 [1,3,0,9,8,6,7,0,5,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204175 : Forces 13 101 12 [1,3,11,9,8,6,7,0,5,10,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step204176 : Forces 13 101 12 [1,3,0,9,8,6,7,11,5,10,0,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step204177 : Forces 13 101 12 [1,3,0,9,8,6,7,0,5,10,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step129384 : Forces 13 101 11 [1,3,0,9,8,6,7,0,5,10,0,2] [] Required := by
  refine splitGap ?_ step204174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204176⟩, True.intro⟩, True.intro⟩, step204177⟩, True.intro⟩
  decide +kernel

theorem step204178 : Forces 13 101 12 [1,3,0,9,8,6,7,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step204179 : Forces 13 101 12 [1,3,11,9,8,6,7,0,5,0,10,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step204180 : Forces 13 101 12 [1,3,0,9,8,6,7,11,5,0,10,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step204181 : Forces 13 101 12 [1,3,0,9,8,6,7,0,5,11,10,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step129385 : Forces 13 101 11 [1,3,0,9,8,6,7,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step204178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204180⟩, True.intro⟩, step204181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71295 : Forces 13 101 10 [1,3,0,9,8,6,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129383⟩, True.intro⟩, step129384⟩, step129385⟩, True.intro⟩
  decide +kernel

theorem step71296 : Forces 13 101 10 [1,3,0,0,8,6,7,9,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step71297 : Forces 13 101 10 [1,3,0,0,8,6,7,0,5,9,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step129386 : Forces 13 101 11 [1,3,0,0,8,6,7,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step129387 : Forces 13 101 11 [1,3,10,0,8,6,7,0,5,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step295008 : Forces 13 101 13 [1,3,0,10,8,6,7,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295009 : Forces 13 101 13 [1,3,12,10,8,6,7,0,5,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step295010 : Forces 13 101 13 [1,3,0,10,8,6,7,12,5,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step295011 : Forces 13 101 13 [1,3,0,10,8,6,7,0,5,12,9,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step204182 : Forces 13 101 12 [1,3,0,10,8,6,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step295008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295010⟩, True.intro⟩, step295011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129388 : Forces 13 101 11 [1,3,0,10,8,6,7,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204182
  decide +kernel

theorem step129389 : Forces 13 101 11 [1,3,0,0,8,6,7,10,5,0,9,2] [] Required := by
  refine priced 10006 [(417,p 0xc98a48c520628e2d4614a2933c718838c2),(1250,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step129390 : Forces 13 101 11 [1,3,0,0,8,6,7,0,5,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step71298 : Forces 13 101 10 [1,3,0,0,8,6,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129387⟩, step129388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129389⟩, True.intro⟩, step129390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33198 : Forces 13 101 9 [1,3,0,0,8,6,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71294⟩, step71295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71296⟩, True.intro⟩, step71297⟩, step71298⟩, True.intro⟩
  decide +kernel

theorem step33199 : Forces 13 101 9 [1,3,0,0,0,6,7,8,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step33200 : Forces 13 101 9 [1,3,0,0,0,6,7,0,5,8,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step71299 : Forces 13 101 10 [1,3,0,0,0,6,7,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step71300 : Forces 13 101 10 [1,3,9,0,0,6,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step204183 : Forces 13 101 12 [1,3,0,9,0,6,7,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step295012 : Forces 13 101 13 [1,3,11,9,0,6,7,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step295013 : Forces 13 101 13 [1,3,11,9,12,6,7,0,5,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step295014 : Forces 13 101 13 [1,3,11,9,0,6,7,12,5,0,8,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step295015 : Forces 13 101 13 [1,3,11,9,0,6,7,0,5,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step204184 : Forces 13 101 12 [1,3,11,9,0,6,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step295012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295013⟩, True.intro⟩, True.intro⟩, step295014⟩, True.intro⟩, step295015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295016 : Forces 13 101 13 [1,3,0,9,11,6,7,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295017 : Forces 13 101 13 [1,3,12,9,11,6,7,0,5,0,8,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step295018 : Forces 13 101 13 [1,3,0,9,11,6,7,12,5,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295019 : Forces 13 101 13 [1,3,0,9,11,6,7,0,5,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step204185 : Forces 13 101 12 [1,3,0,9,11,6,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step295016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295018⟩, True.intro⟩, step295019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295020 : Forces 13 101 13 [1,3,0,9,0,6,7,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295021 : Forces 13 101 13 [1,3,12,9,0,6,7,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step295022 : Forces 13 101 13 [1,3,0,9,12,6,7,11,5,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step295023 : Forces 13 101 13 [1,3,0,9,0,6,7,11,5,12,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step204186 : Forces 13 101 12 [1,3,0,9,0,6,7,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step295020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295021⟩, True.intro⟩, step295022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295024 : Forces 13 101 13 [1,3,0,9,0,6,7,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295025 : Forces 13 101 13 [1,3,12,9,0,6,7,0,5,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step295026 : Forces 13 101 13 [1,3,0,9,12,6,7,0,5,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step295027 : Forces 13 101 13 [1,3,0,9,0,6,7,12,5,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step204187 : Forces 13 101 12 [1,3,0,9,0,6,7,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step295024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295025⟩, True.intro⟩, step295026⟩, True.intro⟩, True.intro⟩, step295027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129391 : Forces 13 101 11 [1,3,0,9,0,6,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step204183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204184⟩, True.intro⟩, step204185⟩, True.intro⟩, True.intro⟩, step204186⟩, True.intro⟩, step204187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71301 : Forces 13 101 10 [1,3,0,9,0,6,7,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129391
  decide +kernel

theorem step204188 : Forces 13 101 12 [1,3,0,0,9,6,7,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step204189 : Forces 13 101 12 [1,3,11,0,9,6,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step295028 : Forces 13 101 13 [1,3,0,11,9,6,7,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295029 : Forces 13 101 13 [1,3,12,11,9,6,7,0,5,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step295030 : Forces 13 101 13 [1,3,0,11,9,6,7,12,5,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step295031 : Forces 13 101 13 [1,3,0,11,9,6,7,0,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step204190 : Forces 13 101 12 [1,3,0,11,9,6,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step295028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295030⟩, True.intro⟩, step295031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295032 : Forces 13 101 13 [1,3,0,0,9,6,7,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295033 : Forces 13 101 13 [1,3,12,0,9,6,7,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step295034 : Forces 13 101 13 [1,3,0,12,9,6,7,11,5,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step295035 : Forces 13 101 13 [1,3,0,0,9,6,7,11,5,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step204191 : Forces 13 101 12 [1,3,0,0,9,6,7,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step295032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295033⟩, step295034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295036 : Forces 13 101 13 [1,3,0,0,9,6,7,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step295037 : Forces 13 101 13 [1,3,12,0,9,6,7,0,5,11,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step295038 : Forces 13 101 13 [1,3,0,12,9,6,7,0,5,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step295039 : Forces 13 101 13 [1,3,0,0,9,6,7,12,5,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step204192 : Forces 13 101 12 [1,3,0,0,9,6,7,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step295036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295037⟩, step295038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129392 : Forces 13 101 11 [1,3,0,0,9,6,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step204188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204189⟩, step204190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204191⟩, True.intro⟩, step204192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71302 : Forces 13 101 10 [1,3,0,0,9,6,7,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129392
  decide +kernel

theorem step204193 : Forces 13 101 12 [1,3,0,0,0,6,7,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step204194 : Forces 13 101 12 [1,3,11,0,0,6,7,9,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step295040 : Forces 13 101 13 [1,3,0,11,0,6,7,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295041 : Forces 13 101 13 [1,3,12,11,0,6,7,9,5,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step295042 : Forces 13 101 13 [1,3,0,11,12,6,7,9,5,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step295043 : Forces 13 101 13 [1,3,0,11,0,6,7,9,5,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step204195 : Forces 13 101 12 [1,3,0,11,0,6,7,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step295040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295041⟩, True.intro⟩, step295042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295044 : Forces 13 101 13 [1,3,0,0,11,6,7,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295045 : Forces 13 101 13 [1,3,12,0,11,6,7,9,5,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step295046 : Forces 13 101 13 [1,3,0,12,11,6,7,9,5,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step295047 : Forces 13 101 13 [1,3,0,0,11,6,7,9,5,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step204196 : Forces 13 101 12 [1,3,0,0,11,6,7,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step295044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295045⟩, step295046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204197 : Forces 13 101 12 [1,3,0,0,0,6,7,9,5,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step129393 : Forces 13 101 11 [1,3,0,0,0,6,7,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step204193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204194⟩, step204195⟩, step204196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71303 : Forces 13 101 10 [1,3,0,0,0,6,7,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129393
  decide +kernel

theorem step204198 : Forces 13 101 12 [1,3,0,0,0,6,7,0,5,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step204199 : Forces 13 101 12 [1,3,11,0,0,6,7,0,5,9,8,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step295048 : Forces 13 101 13 [1,3,0,11,0,6,7,0,5,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295049 : Forces 13 101 13 [1,3,12,11,0,6,7,0,5,9,8,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e21061e2948),(1666,p 0x8420314a)] ?_
  decide +kernel

theorem step437066 : Forces 13 101 16 [1,3,0,11,12,6,7,0,5,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step437067 : Forces 13 101 16 [1,3,15,11,12,6,7,0,5,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step437068 : Forces 13 101 16 [1,3,0,11,12,6,7,15,5,9,8,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step415966 : Forces 13 101 15 [1,3,0,11,12,6,7,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step437066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372809 : Forces 13 101 14 [1,3,0,11,12,6,7,0,5,9,8,2] [] Required := by
  refine advance 8 10 ?_ step415966
  decide +kernel

theorem step295050 : Forces 13 101 13 [1,3,0,11,12,6,7,0,5,9,8,2] [] Required := by
  refine advance 5 7 ?_ step372809
  decide +kernel

theorem step295051 : Forces 13 101 13 [1,3,0,11,0,6,7,12,5,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step204200 : Forces 13 101 12 [1,3,0,11,0,6,7,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step295048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295049⟩, True.intro⟩, step295050⟩, True.intro⟩, True.intro⟩, step295051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204201 : Forces 13 101 12 [1,3,0,0,11,6,7,0,5,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step204202 : Forces 13 101 12 [1,3,0,0,0,6,7,11,5,9,8,2] [] Required := by
  refine collision 5 8 8 12 24 ?_
  decide +kernel

theorem step129394 : Forces 13 101 11 [1,3,0,0,0,6,7,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step204198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204199⟩, step204200⟩, step204201⟩, True.intro⟩, True.intro⟩, step204202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71304 : Forces 13 101 10 [1,3,0,0,0,6,7,0,5,9,8,2] [] Required := by
  refine advance 10 12 ?_ step129394
  decide +kernel

theorem step33201 : Forces 13 101 9 [1,3,0,0,0,6,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step71299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71300⟩, step71301⟩, step71302⟩, True.intro⟩, True.intro⟩, step71303⟩, True.intro⟩, step71304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14663 : Forces 13 101 8 [1,3,0,0,0,6,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33196⟩, step33197⟩, step33198⟩, True.intro⟩, True.intro⟩, step33199⟩, True.intro⟩, step33200⟩, step33201⟩, True.intro⟩
  decide +kernel

end Pure13L101
