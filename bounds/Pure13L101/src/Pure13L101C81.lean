import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22977 : Forces 13 101 9 [1,2,0,0,7,0,0,0,6,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step22978 : Forces 13 101 9 [1,2,8,0,7,0,0,0,6,0,4,5] [] Required := by
  refine priced 80 [(2,p 0x3262926554c931478c41862083102),(1,p 0x3262925d54c831468a41852082902),(5,p 0x32629255344731468a41852082902),(16,p 0xa52889e318c)] ?_
  decide +kernel

theorem step102182 : Forces 13 101 11 [1,2,0,8,7,0,0,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step102183 : Forces 13 101 11 [1,2,10,8,7,0,0,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step168214 : Forces 13 101 12 [1,2,0,8,7,10,0,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step168215 : Forces 13 101 12 [1,2,11,8,7,10,0,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step255505 : Forces 13 101 13 [1,2,0,8,7,10,11,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255506 : Forces 13 101 13 [1,2,12,8,7,10,11,0,6,0,4,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step350061 : Forces 13 101 14 [1,2,0,8,7,10,11,12,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350062 : Forces 13 101 14 [1,2,13,8,7,10,11,12,6,0,4,5] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step350063 : Forces 13 101 14 [1,2,0,8,7,10,11,12,6,13,4,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step255507 : Forces 13 101 13 [1,2,0,8,7,10,11,12,6,0,4,5] [] Required := by
  refine splitGap ?_ step350061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255508 : Forces 13 101 13 [1,2,0,8,7,10,11,0,6,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step168216 : Forces 13 101 12 [1,2,0,8,7,10,11,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255507⟩, True.intro⟩, step255508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168217 : Forces 13 101 12 [1,2,0,8,7,10,0,11,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step168218 : Forces 13 101 12 [1,2,0,8,7,10,0,0,6,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step102184 : Forces 13 101 11 [1,2,0,8,7,10,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168216⟩, step168217⟩, True.intro⟩, step168218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168219 : Forces 13 101 12 [1,2,0,8,7,0,10,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step168220 : Forces 13 101 12 [1,2,11,8,7,0,10,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step255509 : Forces 13 101 13 [1,2,0,8,7,11,10,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255510 : Forces 13 101 13 [1,2,12,8,7,11,10,0,6,0,4,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step255511 : Forces 13 101 13 [1,2,0,8,7,11,10,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255512 : Forces 13 101 13 [1,2,0,8,7,11,10,0,6,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step168221 : Forces 13 101 12 [1,2,0,8,7,11,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255511⟩, True.intro⟩, step255512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168222 : Forces 13 101 12 [1,2,0,8,7,0,10,11,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step168223 : Forces 13 101 12 [1,2,0,8,7,0,10,0,6,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step102185 : Forces 13 101 11 [1,2,0,8,7,0,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168220⟩, True.intro⟩, True.intro⟩, step168221⟩, True.intro⟩, step168222⟩, True.intro⟩, step168223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102186 : Forces 13 101 11 [1,2,0,8,7,0,0,10,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step102187 : Forces 13 101 11 [1,2,0,8,7,0,0,0,6,10,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x5d33c7314318824418820c2),(1666,p 0x1e318c)] ?_
  decide +kernel

theorem step51362 : Forces 13 101 10 [1,2,0,8,7,0,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step102182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102183⟩, True.intro⟩, True.intro⟩, step102184⟩, step102185⟩, step102186⟩, True.intro⟩, step102187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22979 : Forces 13 101 9 [1,2,0,8,7,0,0,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51362
  decide +kernel

theorem step102188 : Forces 13 101 11 [1,2,0,0,7,8,0,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step102189 : Forces 13 101 11 [1,2,10,0,7,8,0,0,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step168224 : Forces 13 101 12 [1,2,0,10,7,8,0,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step168225 : Forces 13 101 12 [1,2,11,10,7,8,0,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step255513 : Forces 13 101 13 [1,2,0,10,7,8,11,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255514 : Forces 13 101 13 [1,2,12,10,7,8,11,0,6,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step350064 : Forces 13 101 14 [1,2,0,10,7,8,11,12,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350065 : Forces 13 101 14 [1,2,13,10,7,8,11,12,6,0,4,5] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step350066 : Forces 13 101 14 [1,2,0,10,7,8,11,12,6,13,4,5] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step255515 : Forces 13 101 13 [1,2,0,10,7,8,11,12,6,0,4,5] [] Required := by
  refine splitGap ?_ step350064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350067 : Forces 13 101 14 [1,2,0,10,7,8,11,0,6,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350068 : Forces 13 101 14 [1,2,13,10,7,8,11,0,6,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step350069 : Forces 13 101 14 [1,2,0,10,7,8,11,13,6,12,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step255516 : Forces 13 101 13 [1,2,0,10,7,8,11,0,6,12,4,5] [] Required := by
  refine splitGap ?_ step350067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168226 : Forces 13 101 12 [1,2,0,10,7,8,11,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255515⟩, True.intro⟩, step255516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168227 : Forces 13 101 12 [1,2,0,10,7,8,0,11,6,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step168228 : Forces 13 101 12 [1,2,0,10,7,8,0,0,6,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102190 : Forces 13 101 11 [1,2,0,10,7,8,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168226⟩, step168227⟩, True.intro⟩, step168228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168229 : Forces 13 101 12 [1,2,0,0,7,8,10,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step255517 : Forces 13 101 13 [1,2,11,0,7,8,10,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step255518 : Forces 13 101 13 [1,2,11,12,7,8,10,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step255519 : Forces 13 101 13 [1,2,11,0,7,8,10,12,6,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step255520 : Forces 13 101 13 [1,2,11,0,7,8,10,0,6,12,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step168230 : Forces 13 101 12 [1,2,11,0,7,8,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step255518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255519⟩, True.intro⟩, step255520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168231 : Forces 13 101 12 [1,2,0,11,7,8,10,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step255521 : Forces 13 101 13 [1,2,0,0,7,8,10,11,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255522 : Forces 13 101 13 [1,2,12,0,7,8,10,11,6,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step255523 : Forces 13 101 13 [1,2,0,12,7,8,10,11,6,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step255524 : Forces 13 101 13 [1,2,0,0,7,8,10,11,6,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step168232 : Forces 13 101 12 [1,2,0,0,7,8,10,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step255521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255522⟩, step255523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168233 : Forces 13 101 12 [1,2,0,0,7,8,10,0,6,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102191 : Forces 13 101 11 [1,2,0,0,7,8,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168230⟩, step168231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168232⟩, True.intro⟩, step168233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168234 : Forces 13 101 12 [1,2,0,0,7,8,0,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step168235 : Forces 13 101 12 [1,2,11,0,7,8,0,10,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step255525 : Forces 13 101 13 [1,2,0,11,7,8,0,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255526 : Forces 13 101 13 [1,2,12,11,7,8,0,10,6,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step350070 : Forces 13 101 14 [1,2,0,11,7,8,12,10,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350071 : Forces 13 101 14 [1,2,13,11,7,8,12,10,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step350072 : Forces 13 101 14 [1,2,0,11,7,8,12,10,6,13,4,5] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step255527 : Forces 13 101 13 [1,2,0,11,7,8,12,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step350070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255528 : Forces 13 101 13 [1,2,0,11,7,8,0,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168236 : Forces 13 101 12 [1,2,0,11,7,8,0,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255527⟩, True.intro⟩, True.intro⟩, step255528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255529 : Forces 13 101 13 [1,2,0,0,7,8,11,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255530 : Forces 13 101 13 [1,2,12,0,7,8,11,10,6,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step255531 : Forces 13 101 13 [1,2,0,12,7,8,11,10,6,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step255532 : Forces 13 101 13 [1,2,0,0,7,8,11,10,6,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step168237 : Forces 13 101 12 [1,2,0,0,7,8,11,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255530⟩, step255531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168238 : Forces 13 101 12 [1,2,0,0,7,8,0,10,6,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102192 : Forces 13 101 11 [1,2,0,0,7,8,0,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step168234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168235⟩, step168236⟩, True.intro⟩, True.intro⟩, step168237⟩, True.intro⟩, True.intro⟩, step168238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102193 : Forces 13 101 11 [1,2,0,0,7,8,0,0,6,10,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x2688e730d1c318818c2),(1666,p 0x2678e730b1c318818c2),(1667,p 0x44739c2108)] ?_
  decide +kernel

theorem step51363 : Forces 13 101 10 [1,2,0,0,7,8,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step102188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102189⟩, step102190⟩, True.intro⟩, True.intro⟩, step102191⟩, step102192⟩, True.intro⟩, step102193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22980 : Forces 13 101 9 [1,2,0,0,7,8,0,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51363
  decide +kernel

theorem step102194 : Forces 13 101 11 [1,2,0,0,7,0,8,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step168239 : Forces 13 101 12 [1,2,10,0,7,0,8,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step168240 : Forces 13 101 12 [1,2,10,11,7,0,8,0,6,0,4,5] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step404435 : Forces 13 101 15 [1,2,10,0,7,11,8,0,6,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404436 : Forces 13 101 15 [1,2,10,14,7,11,8,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step432416 : Forces 13 101 16 [1,2,10,0,7,11,8,14,6,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432417 : Forces 13 101 16 [1,2,10,15,7,11,8,14,6,0,4,5] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step432418 : Forces 13 101 16 [1,2,10,0,7,11,8,14,6,15,4,5] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step404437 : Forces 13 101 15 [1,2,10,0,7,11,8,14,6,0,4,5] [] Required := by
  refine splitGap ?_ step432416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404438 : Forces 13 101 15 [1,2,10,0,7,11,8,0,6,14,4,5] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step350073 : Forces 13 101 14 [1,2,10,0,7,11,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step404435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404437⟩, True.intro⟩, step404438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255533 : Forces 13 101 13 [1,2,10,0,7,11,8,0,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step350073
  decide +kernel

theorem step168241 : Forces 13 101 12 [1,2,10,0,7,11,8,0,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step255533
  decide +kernel

theorem step404439 : Forces 13 101 15 [1,2,10,0,7,0,8,11,6,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step404440 : Forces 13 101 15 [1,2,10,14,7,0,8,11,6,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904473143188)] ?_
  decide +kernel

theorem step432419 : Forces 13 101 16 [1,2,10,0,7,14,8,11,6,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432420 : Forces 13 101 16 [1,2,10,15,7,14,8,11,6,0,4,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step432421 : Forces 13 101 16 [1,2,10,0,7,14,8,11,6,15,4,5] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step404441 : Forces 13 101 15 [1,2,10,0,7,14,8,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step432419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432422 : Forces 13 101 16 [1,2,10,0,7,0,8,11,6,14,4,5] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step432423 : Forces 13 101 16 [1,2,10,15,7,0,8,11,6,14,4,5] [] Required := by
  refine collision 0 5 7 11 35 ?_
  decide +kernel

theorem step432424 : Forces 13 101 16 [1,2,10,0,7,15,8,11,6,14,4,5] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step404442 : Forces 13 101 15 [1,2,10,0,7,0,8,11,6,14,4,5] [] Required := by
  refine splitGap ?_ step432422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432423⟩, True.intro⟩, step432424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350074 : Forces 13 101 14 [1,2,10,0,7,0,8,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step404439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404440⟩, True.intro⟩, step404441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255534 : Forces 13 101 13 [1,2,10,0,7,0,8,11,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step350074
  decide +kernel

theorem step168242 : Forces 13 101 12 [1,2,10,0,7,0,8,11,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step255534
  decide +kernel

theorem step168243 : Forces 13 101 12 [1,2,10,0,7,0,8,0,6,11,4,5] [] Required := by
  refine priced 10001 [(435,p 0x2a4a0e3c731458a41852082902),(435,p 0x26420e3c731458841842082102),(2173,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step102195 : Forces 13 101 11 [1,2,10,0,7,0,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168240⟩, True.intro⟩, step168241⟩, True.intro⟩, step168242⟩, True.intro⟩, step168243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168244 : Forces 13 101 12 [1,2,0,10,7,0,8,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step168245 : Forces 13 101 12 [1,2,11,10,7,0,8,0,6,0,4,5] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step255535 : Forces 13 101 13 [1,2,0,10,7,11,8,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255536 : Forces 13 101 13 [1,2,12,10,7,11,8,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step255537 : Forces 13 101 13 [1,2,0,10,7,11,8,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255538 : Forces 13 101 13 [1,2,0,10,7,11,8,0,6,12,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step168246 : Forces 13 101 12 [1,2,0,10,7,11,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255537⟩, True.intro⟩, step255538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168247 : Forces 13 101 12 [1,2,0,10,7,0,8,11,6,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step168248 : Forces 13 101 12 [1,2,0,10,7,0,8,0,6,11,4,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step102196 : Forces 13 101 11 [1,2,0,10,7,0,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168245⟩, True.intro⟩, True.intro⟩, step168246⟩, True.intro⟩, step168247⟩, True.intro⟩, step168248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168249 : Forces 13 101 12 [1,2,0,0,7,10,8,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step255539 : Forces 13 101 13 [1,2,11,0,7,10,8,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step255540 : Forces 13 101 13 [1,2,11,12,7,10,8,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step255541 : Forces 13 101 13 [1,2,11,0,7,10,8,12,6,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step255542 : Forces 13 101 13 [1,2,11,0,7,10,8,0,6,12,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step168250 : Forces 13 101 12 [1,2,11,0,7,10,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step255540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255541⟩, True.intro⟩, step255542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168251 : Forces 13 101 12 [1,2,0,11,7,10,8,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step168252 : Forces 13 101 12 [1,2,0,0,7,10,8,11,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step168253 : Forces 13 101 12 [1,2,0,0,7,10,8,0,6,11,4,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step102197 : Forces 13 101 11 [1,2,0,0,7,10,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168250⟩, step168251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168252⟩, True.intro⟩, step168253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168254 : Forces 13 101 12 [1,2,0,0,7,0,8,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step255543 : Forces 13 101 13 [1,2,11,0,7,0,8,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step255544 : Forces 13 101 13 [1,2,11,12,7,0,8,10,6,0,4,5] [] Required := by
  refine priced 10003 [(1429,p 0x64c52452904473143188),(1428,p 0x318c)] ?_
  decide +kernel

theorem step432425 : Forces 13 101 16 [1,2,11,0,7,12,8,10,6,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432426 : Forces 13 101 16 [1,2,11,15,7,12,8,10,6,0,4,5] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step432427 : Forces 13 101 16 [1,2,11,0,7,12,8,10,6,15,4,5] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step404443 : Forces 13 101 15 [1,2,11,0,7,12,8,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step432425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350075 : Forces 13 101 14 [1,2,11,0,7,12,8,10,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step404443
  decide +kernel

theorem step255545 : Forces 13 101 13 [1,2,11,0,7,12,8,10,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step350075
  decide +kernel

theorem step255546 : Forces 13 101 13 [1,2,11,0,7,0,8,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168255 : Forces 13 101 12 [1,2,11,0,7,0,8,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step255544⟩, True.intro⟩, step255545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168256 : Forces 13 101 12 [1,2,0,11,7,0,8,10,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step168257 : Forces 13 101 12 [1,2,0,0,7,11,8,10,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step168258 : Forces 13 101 12 [1,2,0,0,7,0,8,10,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step102198 : Forces 13 101 11 [1,2,0,0,7,0,8,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step168254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168255⟩, step168256⟩, True.intro⟩, step168257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102199 : Forces 13 101 11 [1,2,0,0,7,0,8,0,6,10,4,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51364 : Forces 13 101 10 [1,2,0,0,7,0,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step102194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102195⟩, step102196⟩, True.intro⟩, step102197⟩, True.intro⟩, step102198⟩, True.intro⟩, step102199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22981 : Forces 13 101 9 [1,2,0,0,7,0,8,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51364
  decide +kernel

theorem step102200 : Forces 13 101 11 [1,2,0,0,7,0,0,8,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step102201 : Forces 13 101 11 [1,2,10,0,7,0,0,8,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step102202 : Forces 13 101 11 [1,2,0,10,7,0,0,8,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step168259 : Forces 13 101 12 [1,2,0,0,7,10,0,8,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step168260 : Forces 13 101 12 [1,2,11,0,7,10,0,8,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step168261 : Forces 13 101 12 [1,2,0,11,7,10,0,8,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step255547 : Forces 13 101 13 [1,2,0,0,7,10,11,8,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255548 : Forces 13 101 13 [1,2,12,0,7,10,11,8,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step255549 : Forces 13 101 13 [1,2,0,12,7,10,11,8,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step255550 : Forces 13 101 13 [1,2,0,0,7,10,11,8,6,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step168262 : Forces 13 101 12 [1,2,0,0,7,10,11,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step255547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255548⟩, step255549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168263 : Forces 13 101 12 [1,2,0,0,7,10,0,8,6,11,4,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step102203 : Forces 13 101 11 [1,2,0,0,7,10,0,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step168259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168260⟩, step168261⟩, True.intro⟩, True.intro⟩, step168262⟩, True.intro⟩, True.intro⟩, step168263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168264 : Forces 13 101 12 [1,2,0,0,7,0,10,8,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step168265 : Forces 13 101 12 [1,2,11,0,7,0,10,8,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step168266 : Forces 13 101 12 [1,2,0,11,7,0,10,8,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step168267 : Forces 13 101 12 [1,2,0,0,7,11,10,8,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step168268 : Forces 13 101 12 [1,2,0,0,7,0,10,8,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step102204 : Forces 13 101 11 [1,2,0,0,7,0,10,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step168264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168265⟩, step168266⟩, True.intro⟩, step168267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102205 : Forces 13 101 11 [1,2,0,0,7,0,0,8,6,10,4,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step51365 : Forces 13 101 10 [1,2,0,0,7,0,0,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step102200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102201⟩, step102202⟩, True.intro⟩, step102203⟩, step102204⟩, True.intro⟩, True.intro⟩, step102205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22982 : Forces 13 101 9 [1,2,0,0,7,0,0,8,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51365
  decide +kernel

theorem step22983 : Forces 13 101 9 [1,2,0,0,7,0,0,0,6,8,4,5] [] Required := by
  refine priced 9998 [(533,p 0xcaa990628f2c518828c2),(400,p 0xaa678e628d2c418820c2),(267,p 0x9a278e628d1c318818c2),(267,p 0x9a278e628b1c318818c2),(266,p 0x99e78c628b1c318818c2)] ?_
  decide +kernel

theorem step10664 : Forces 13 101 8 [1,2,0,0,7,0,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step22977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22978⟩, step22979⟩, True.intro⟩, step22980⟩, step22981⟩, step22982⟩, True.intro⟩, step22983⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
