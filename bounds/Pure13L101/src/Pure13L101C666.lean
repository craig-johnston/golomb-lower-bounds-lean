import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step119603 : Forces 13 101 11 [1,6,0,0,4,9,0,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step190423 : Forces 13 101 12 [1,6,10,0,4,9,0,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step190424 : Forces 13 101 12 [1,6,10,11,4,9,0,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step278192 : Forces 13 101 13 [1,6,10,0,4,9,11,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step278193 : Forces 13 101 13 [1,6,10,12,4,9,11,0,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step278194 : Forces 13 101 13 [1,6,10,0,4,9,11,12,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step278195 : Forces 13 101 13 [1,6,10,0,4,9,11,0,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190425 : Forces 13 101 12 [1,6,10,0,4,9,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278194⟩, True.intro⟩, step278195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278196 : Forces 13 101 13 [1,6,10,0,4,9,0,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278197 : Forces 13 101 13 [1,6,10,12,4,9,0,11,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step410907 : Forces 13 101 15 [1,6,10,0,4,9,12,11,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410908 : Forces 13 101 15 [1,6,10,14,4,9,12,11,8,0,2,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step410909 : Forces 13 101 15 [1,6,10,0,4,9,12,11,8,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step362572 : Forces 13 101 14 [1,6,10,0,4,9,12,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step410907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278198 : Forces 13 101 13 [1,6,10,0,4,9,12,11,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362572
  decide +kernel

theorem step278199 : Forces 13 101 13 [1,6,10,0,4,9,0,11,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190426 : Forces 13 101 12 [1,6,10,0,4,9,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step278196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278197⟩, True.intro⟩, True.intro⟩, step278198⟩, True.intro⟩, True.intro⟩, step278199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190427 : Forces 13 101 12 [1,6,10,0,4,9,0,0,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119604 : Forces 13 101 11 [1,6,10,0,4,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step190423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190424⟩, True.intro⟩, True.intro⟩, step190425⟩, step190426⟩, True.intro⟩, step190427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190428 : Forces 13 101 12 [1,6,0,10,4,9,0,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step190429 : Forces 13 101 12 [1,6,11,10,4,9,0,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step278200 : Forces 13 101 13 [1,6,0,10,4,9,11,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278201 : Forces 13 101 13 [1,6,12,10,4,9,11,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step278202 : Forces 13 101 13 [1,6,0,10,4,9,11,12,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step278203 : Forces 13 101 13 [1,6,0,10,4,9,11,0,8,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190430 : Forces 13 101 12 [1,6,0,10,4,9,11,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278202⟩, True.intro⟩, step278203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278204 : Forces 13 101 13 [1,6,0,10,4,9,0,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278205 : Forces 13 101 13 [1,6,12,10,4,9,0,11,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step278206 : Forces 13 101 13 [1,6,0,10,4,9,12,11,8,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step278207 : Forces 13 101 13 [1,6,0,10,4,9,0,11,8,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190431 : Forces 13 101 12 [1,6,0,10,4,9,0,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step278204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278206⟩, True.intro⟩, True.intro⟩, step278207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190432 : Forces 13 101 12 [1,6,0,10,4,9,0,0,8,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119605 : Forces 13 101 11 [1,6,0,10,4,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step190428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190430⟩, step190431⟩, True.intro⟩, step190432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190433 : Forces 13 101 12 [1,6,0,0,4,9,10,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step278208 : Forces 13 101 13 [1,6,11,0,4,9,10,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step278209 : Forces 13 101 13 [1,6,11,12,4,9,10,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step410910 : Forces 13 101 15 [1,6,11,0,4,9,10,12,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410911 : Forces 13 101 15 [1,6,11,14,4,9,10,12,8,0,2,3] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step410912 : Forces 13 101 15 [1,6,11,0,4,9,10,12,8,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362573 : Forces 13 101 14 [1,6,11,0,4,9,10,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step410910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278210 : Forces 13 101 13 [1,6,11,0,4,9,10,12,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362573
  decide +kernel

theorem step278211 : Forces 13 101 13 [1,6,11,0,4,9,10,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step190434 : Forces 13 101 12 [1,6,11,0,4,9,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278210⟩, True.intro⟩, step278211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278212 : Forces 13 101 13 [1,6,0,11,4,9,10,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278213 : Forces 13 101 13 [1,6,12,11,4,9,10,0,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step410913 : Forces 13 101 15 [1,6,0,11,4,9,10,12,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410914 : Forces 13 101 15 [1,6,14,11,4,9,10,12,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step410915 : Forces 13 101 15 [1,6,0,11,4,9,10,12,8,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362574 : Forces 13 101 14 [1,6,0,11,4,9,10,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step410913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278214 : Forces 13 101 13 [1,6,0,11,4,9,10,12,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362574
  decide +kernel

theorem step278215 : Forces 13 101 13 [1,6,0,11,4,9,10,0,8,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x26420e24318818c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step190435 : Forces 13 101 12 [1,6,0,11,4,9,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278214⟩, True.intro⟩, step278215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190436 : Forces 13 101 12 [1,6,0,0,4,9,10,11,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step190437 : Forces 13 101 12 [1,6,0,0,4,9,10,0,8,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119606 : Forces 13 101 11 [1,6,0,0,4,9,10,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step190433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190434⟩, step190435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190436⟩, True.intro⟩, step190437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190438 : Forces 13 101 12 [1,6,0,0,4,9,0,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step190439 : Forces 13 101 12 [1,6,11,0,4,9,0,10,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step278216 : Forces 13 101 13 [1,6,0,11,4,9,0,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278217 : Forces 13 101 13 [1,6,12,11,4,9,0,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step410916 : Forces 13 101 15 [1,6,0,11,4,9,12,10,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410917 : Forces 13 101 15 [1,6,14,11,4,9,12,10,8,0,2,3] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step410918 : Forces 13 101 15 [1,6,0,11,4,9,12,10,8,14,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step362575 : Forces 13 101 14 [1,6,0,11,4,9,12,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step410916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278218 : Forces 13 101 13 [1,6,0,11,4,9,12,10,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362575
  decide +kernel

theorem step278219 : Forces 13 101 13 [1,6,0,11,4,9,0,10,8,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step190440 : Forces 13 101 12 [1,6,0,11,4,9,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step278216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278218⟩, True.intro⟩, True.intro⟩, step278219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278220 : Forces 13 101 13 [1,6,0,0,4,9,11,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278221 : Forces 13 101 13 [1,6,12,0,4,9,11,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step410919 : Forces 13 101 15 [1,6,0,12,4,9,11,10,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410920 : Forces 13 101 15 [1,6,14,12,4,9,11,10,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step410921 : Forces 13 101 15 [1,6,0,12,4,9,11,10,8,14,2,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step362576 : Forces 13 101 14 [1,6,0,12,4,9,11,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step410919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278222 : Forces 13 101 13 [1,6,0,12,4,9,11,10,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362576
  decide +kernel

theorem step278223 : Forces 13 101 13 [1,6,0,0,4,9,11,10,8,12,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step190441 : Forces 13 101 12 [1,6,0,0,4,9,11,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step278220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278221⟩, step278222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190442 : Forces 13 101 12 [1,6,0,0,4,9,0,10,8,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119607 : Forces 13 101 11 [1,6,0,0,4,9,0,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step190438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190439⟩, step190440⟩, True.intro⟩, True.intro⟩, step190441⟩, True.intro⟩, True.intro⟩, step190442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119608 : Forces 13 101 11 [1,6,0,0,4,9,0,0,8,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step64954 : Forces 13 101 10 [1,6,0,0,4,9,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step119603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119604⟩, step119605⟩, True.intro⟩, True.intro⟩, step119606⟩, step119607⟩, True.intro⟩, step119608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119609 : Forces 13 101 11 [1,6,0,0,4,0,9,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step190443 : Forces 13 101 12 [1,6,10,0,4,0,9,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190444 : Forces 13 101 12 [1,6,10,11,4,0,9,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step278224 : Forces 13 101 13 [1,6,10,0,4,11,9,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step278225 : Forces 13 101 13 [1,6,10,12,4,11,9,0,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step278226 : Forces 13 101 13 [1,6,10,0,4,11,9,12,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step278227 : Forces 13 101 13 [1,6,10,0,4,11,9,0,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190445 : Forces 13 101 12 [1,6,10,0,4,11,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278226⟩, True.intro⟩, step278227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278228 : Forces 13 101 13 [1,6,10,0,4,0,9,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278229 : Forces 13 101 13 [1,6,10,12,4,0,9,11,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step278230 : Forces 13 101 13 [1,6,10,0,4,12,9,11,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step278231 : Forces 13 101 13 [1,6,10,0,4,0,9,11,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190446 : Forces 13 101 12 [1,6,10,0,4,0,9,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step278228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278229⟩, True.intro⟩, step278230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190447 : Forces 13 101 12 [1,6,10,0,4,0,9,0,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119610 : Forces 13 101 11 [1,6,10,0,4,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step190443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190444⟩, True.intro⟩, step190445⟩, True.intro⟩, step190446⟩, True.intro⟩, step190447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190448 : Forces 13 101 12 [1,6,0,10,4,0,9,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step190449 : Forces 13 101 12 [1,6,11,10,4,0,9,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step278232 : Forces 13 101 13 [1,6,0,10,4,11,9,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278233 : Forces 13 101 13 [1,6,12,10,4,11,9,0,8,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step278234 : Forces 13 101 13 [1,6,0,10,4,11,9,12,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step278235 : Forces 13 101 13 [1,6,0,10,4,11,9,0,8,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190450 : Forces 13 101 12 [1,6,0,10,4,11,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278234⟩, True.intro⟩, step278235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278236 : Forces 13 101 13 [1,6,0,10,4,0,9,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278237 : Forces 13 101 13 [1,6,12,10,4,0,9,11,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step362577 : Forces 13 101 14 [1,6,0,10,4,12,9,11,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362578 : Forces 13 101 14 [1,6,13,10,4,12,9,11,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step362579 : Forces 13 101 14 [1,6,0,10,4,12,9,11,8,13,2,3] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step278238 : Forces 13 101 13 [1,6,0,10,4,12,9,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step362577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278239 : Forces 13 101 13 [1,6,0,10,4,0,9,11,8,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190451 : Forces 13 101 12 [1,6,0,10,4,0,9,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step278236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278237⟩, True.intro⟩, True.intro⟩, step278238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278240 : Forces 13 101 13 [1,6,0,10,4,0,9,0,8,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step278241 : Forces 13 101 13 [1,6,12,10,4,0,9,0,8,11,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step278242 : Forces 13 101 13 [1,6,0,10,4,12,9,0,8,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step278243 : Forces 13 101 13 [1,6,0,10,4,0,9,12,8,11,2,3] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step190452 : Forces 13 101 12 [1,6,0,10,4,0,9,0,8,11,2,3] [] Required := by
  refine splitGap ?_ step278240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278241⟩, True.intro⟩, True.intro⟩, step278242⟩, True.intro⟩, step278243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119611 : Forces 13 101 11 [1,6,0,10,4,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step190448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190449⟩, True.intro⟩, True.intro⟩, step190450⟩, True.intro⟩, step190451⟩, True.intro⟩, step190452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190453 : Forces 13 101 12 [1,6,0,0,4,10,9,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step278244 : Forces 13 101 13 [1,6,11,0,4,10,9,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step278245 : Forces 13 101 13 [1,6,11,12,4,10,9,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step362580 : Forces 13 101 14 [1,6,11,0,4,10,9,12,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362581 : Forces 13 101 14 [1,6,11,13,4,10,9,12,8,0,2,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step362582 : Forces 13 101 14 [1,6,11,0,4,10,9,12,8,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step278246 : Forces 13 101 13 [1,6,11,0,4,10,9,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step362580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278247 : Forces 13 101 13 [1,6,11,0,4,10,9,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step190454 : Forces 13 101 12 [1,6,11,0,4,10,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278246⟩, True.intro⟩, step278247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278248 : Forces 13 101 13 [1,6,0,11,4,10,9,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278249 : Forces 13 101 13 [1,6,12,11,4,10,9,0,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step362583 : Forces 13 101 14 [1,6,0,11,4,10,9,12,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362584 : Forces 13 101 14 [1,6,13,11,4,10,9,12,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step362585 : Forces 13 101 14 [1,6,0,11,4,10,9,12,8,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step278250 : Forces 13 101 13 [1,6,0,11,4,10,9,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step362583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278251 : Forces 13 101 13 [1,6,0,11,4,10,9,0,8,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190455 : Forces 13 101 12 [1,6,0,11,4,10,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278250⟩, True.intro⟩, step278251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190456 : Forces 13 101 12 [1,6,0,0,4,10,9,11,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step190457 : Forces 13 101 12 [1,6,0,0,4,10,9,0,8,11,2,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step119612 : Forces 13 101 11 [1,6,0,0,4,10,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step190453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190454⟩, step190455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190456⟩, True.intro⟩, step190457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190458 : Forces 13 101 12 [1,6,0,0,4,0,9,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step190459 : Forces 13 101 12 [1,6,11,0,4,0,9,10,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step278252 : Forces 13 101 13 [1,6,0,11,4,0,9,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278253 : Forces 13 101 13 [1,6,12,11,4,0,9,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step278254 : Forces 13 101 13 [1,6,0,11,4,12,9,10,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step278255 : Forces 13 101 13 [1,6,0,11,4,0,9,10,8,12,2,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step190460 : Forces 13 101 12 [1,6,0,11,4,0,9,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step278252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278253⟩, True.intro⟩, True.intro⟩, step278254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278256 : Forces 13 101 13 [1,6,0,0,4,11,9,10,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278257 : Forces 13 101 13 [1,6,12,0,4,11,9,10,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step278258 : Forces 13 101 13 [1,6,0,12,4,11,9,10,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step278259 : Forces 13 101 13 [1,6,0,0,4,11,9,10,8,12,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step190461 : Forces 13 101 12 [1,6,0,0,4,11,9,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step278256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278257⟩, step278258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190462 : Forces 13 101 12 [1,6,0,0,4,0,9,10,8,11,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step119613 : Forces 13 101 11 [1,6,0,0,4,0,9,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step190458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190459⟩, step190460⟩, True.intro⟩, step190461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119614 : Forces 13 101 11 [1,6,0,0,4,0,9,0,8,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step64955 : Forces 13 101 10 [1,6,0,0,4,0,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step119609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119610⟩, step119611⟩, True.intro⟩, step119612⟩, True.intro⟩, step119613⟩, True.intro⟩, step119614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119615 : Forces 13 101 11 [1,6,0,0,4,0,0,9,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step119616 : Forces 13 101 11 [1,6,10,0,4,0,0,9,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step190463 : Forces 13 101 12 [1,6,0,10,4,0,0,9,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step190464 : Forces 13 101 12 [1,6,11,10,4,0,0,9,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step278260 : Forces 13 101 13 [1,6,0,10,4,11,0,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278261 : Forces 13 101 13 [1,6,12,10,4,11,0,9,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step362586 : Forces 13 101 14 [1,6,0,10,4,11,12,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362587 : Forces 13 101 14 [1,6,13,10,4,11,12,9,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step362588 : Forces 13 101 14 [1,6,0,10,4,11,12,9,8,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step278262 : Forces 13 101 13 [1,6,0,10,4,11,12,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step362586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278263 : Forces 13 101 13 [1,6,0,10,4,11,0,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190465 : Forces 13 101 12 [1,6,0,10,4,11,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step278260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278262⟩, True.intro⟩, True.intro⟩, step278263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278264 : Forces 13 101 13 [1,6,0,10,4,0,11,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278265 : Forces 13 101 13 [1,6,12,10,4,0,11,9,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step362589 : Forces 13 101 14 [1,6,0,10,4,12,11,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362590 : Forces 13 101 14 [1,6,13,10,4,12,11,9,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step362591 : Forces 13 101 14 [1,6,0,10,4,12,11,9,8,13,2,3] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step278266 : Forces 13 101 13 [1,6,0,10,4,12,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step362589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278267 : Forces 13 101 13 [1,6,0,10,4,0,11,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190466 : Forces 13 101 12 [1,6,0,10,4,0,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step278264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278265⟩, True.intro⟩, True.intro⟩, step278266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190467 : Forces 13 101 12 [1,6,0,10,4,0,0,9,8,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x1344731431882c418820c2),(1,p 0x1134631418c6)] ?_
  decide +kernel

theorem step119617 : Forces 13 101 11 [1,6,0,10,4,0,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step190463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190464⟩, True.intro⟩, True.intro⟩, step190465⟩, step190466⟩, True.intro⟩, True.intro⟩, step190467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190468 : Forces 13 101 12 [1,6,0,0,4,10,0,9,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step190469 : Forces 13 101 12 [1,6,11,0,4,10,0,9,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step278268 : Forces 13 101 13 [1,6,0,11,4,10,0,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278269 : Forces 13 101 13 [1,6,12,11,4,10,0,9,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step362592 : Forces 13 101 14 [1,6,0,11,4,10,12,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362593 : Forces 13 101 14 [1,6,13,11,4,10,12,9,8,0,2,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step362594 : Forces 13 101 14 [1,6,0,11,4,10,12,9,8,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step278270 : Forces 13 101 13 [1,6,0,11,4,10,12,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step362592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278271 : Forces 13 101 13 [1,6,0,11,4,10,0,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190470 : Forces 13 101 12 [1,6,0,11,4,10,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step278268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278270⟩, True.intro⟩, True.intro⟩, step278271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278272 : Forces 13 101 13 [1,6,0,0,4,10,11,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step362595 : Forces 13 101 14 [1,6,12,0,4,10,11,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362596 : Forces 13 101 14 [1,6,12,13,4,10,11,9,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step362597 : Forces 13 101 14 [1,6,12,0,4,10,11,9,8,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step278273 : Forces 13 101 13 [1,6,12,0,4,10,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step362595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362598 : Forces 13 101 14 [1,6,0,12,4,10,11,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362599 : Forces 13 101 14 [1,6,13,12,4,10,11,9,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step362600 : Forces 13 101 14 [1,6,0,12,4,10,11,9,8,13,2,3] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step278274 : Forces 13 101 13 [1,6,0,12,4,10,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step362598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278275 : Forces 13 101 13 [1,6,0,0,4,10,11,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190471 : Forces 13 101 12 [1,6,0,0,4,10,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step278272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278273⟩, step278274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190472 : Forces 13 101 12 [1,6,0,0,4,10,0,9,8,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x88e730b1c318818c2),(1,p 0x1ce71618c6)] ?_
  decide +kernel

theorem step119618 : Forces 13 101 11 [1,6,0,0,4,10,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step190468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190469⟩, step190470⟩, True.intro⟩, True.intro⟩, step190471⟩, True.intro⟩, True.intro⟩, step190472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190473 : Forces 13 101 12 [1,6,0,0,4,0,10,9,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step190474 : Forces 13 101 12 [1,6,11,0,4,0,10,9,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step278276 : Forces 13 101 13 [1,6,0,11,4,0,10,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278277 : Forces 13 101 13 [1,6,12,11,4,0,10,9,8,0,2,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step278278 : Forces 13 101 13 [1,6,0,11,4,12,10,9,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step278279 : Forces 13 101 13 [1,6,0,11,4,0,10,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190475 : Forces 13 101 12 [1,6,0,11,4,0,10,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step278276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278277⟩, True.intro⟩, True.intro⟩, step278278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278280 : Forces 13 101 13 [1,6,0,0,4,11,10,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278281 : Forces 13 101 13 [1,6,12,0,4,11,10,9,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step278282 : Forces 13 101 13 [1,6,0,12,4,11,10,9,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step278283 : Forces 13 101 13 [1,6,0,0,4,11,10,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190476 : Forces 13 101 12 [1,6,0,0,4,11,10,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step278280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278281⟩, step278282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190477 : Forces 13 101 12 [1,6,0,0,4,0,10,9,8,11,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step119619 : Forces 13 101 11 [1,6,0,0,4,0,10,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step190473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190474⟩, step190475⟩, True.intro⟩, step190476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119620 : Forces 13 101 11 [1,6,0,0,4,0,0,9,8,10,2,3] [] Required := by
  refine priced 11 [(1,p 0x2688e628d2c418820c2),(1,p 0x2278c628b1c318818c2),(1,p 0x44d18c51618c6)] ?_
  decide +kernel

theorem step64956 : Forces 13 101 10 [1,6,0,0,4,0,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step119615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119616⟩, step119617⟩, True.intro⟩, step119618⟩, step119619⟩, True.intro⟩, True.intro⟩, step119620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64957 : Forces 13 101 10 [1,6,0,0,4,0,0,0,8,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step30668 : Forces 13 101 9 [1,6,0,0,4,0,0,0,0,8,2,3] [] Required := by
  refine priced 1 [(1,p 0x1344f18c61218c6)] ?_
  decide +kernel

theorem step14047 : Forces 13 101 8 [1,0,6,0,4,0,0,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

end Pure13L101
