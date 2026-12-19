import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step57348 : Forces 13 101 10 [1,5,0,0,2,8,0,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step57349 : Forces 13 101 10 [1,5,9,0,2,8,0,0,0,0,4,3] [] Required := by
  refine priced 9998 [(769,p 0x32cae990730839478c41862083102),(3846,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step57350 : Forces 13 101 10 [1,5,0,9,2,8,0,0,0,0,4,3] [] Required := by
  refine priced 9997 [(392,p 0x32cb2992730839441c834618830c2),(392,p 0x32cae990730739439c834518828c2),(196,p 0x32ca6890730739439c82c418820c2),(1961,p 0x2a9a239ce),(196,p 0x294a2239ce)] ?_
  decide +kernel

theorem step176168 : Forces 13 101 12 [1,5,0,0,2,8,9,0,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step176169 : Forces 13 101 12 [1,5,11,0,2,8,9,0,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step176170 : Forces 13 101 12 [1,5,0,11,2,8,9,0,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xcb29928388418420a34518828c2),(4,p 0xaa64210)] ?_
  decide +kernel

theorem step264047 : Forces 13 101 13 [1,5,0,0,2,8,9,11,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step264048 : Forces 13 101 13 [1,5,12,0,2,8,9,11,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step264049 : Forces 13 101 13 [1,5,0,12,2,8,9,11,0,0,4,3] [] Required := by
  refine priced 9998 [(526,p 0x65931281493894984a4a3c618830c2),(1053,p 0xca64a501c318818c2),(1579,p 0x2a4a52)] ?_
  decide +kernel

theorem step354101 : Forces 13 101 14 [1,5,0,0,2,8,9,11,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step354102 : Forces 13 101 14 [1,5,13,0,2,8,9,11,12,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step354103 : Forces 13 101 14 [1,5,0,13,2,8,9,11,12,0,4,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step354104 : Forces 13 101 14 [1,5,0,0,2,8,9,11,12,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264050 : Forces 13 101 13 [1,5,0,0,2,8,9,11,12,0,4,3] [] Required := by
  refine splitGap ?_ step354101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354102⟩, step354103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264051 : Forces 13 101 13 [1,5,0,0,2,8,9,11,0,12,4,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step176171 : Forces 13 101 12 [1,5,0,0,2,8,9,11,0,0,4,3] [] Required := by
  refine splitGap ?_ step264047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264048⟩, step264049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264050⟩, step264051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264052 : Forces 13 101 13 [1,5,0,0,2,8,9,0,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step264053 : Forces 13 101 13 [1,5,12,0,2,8,9,0,11,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step354105 : Forces 13 101 14 [1,5,0,12,2,8,9,0,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step354106 : Forces 13 101 14 [1,5,13,12,2,8,9,0,11,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step354107 : Forces 13 101 14 [1,5,0,12,2,8,9,13,11,0,4,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step354108 : Forces 13 101 14 [1,5,0,12,2,8,9,0,11,13,4,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step264054 : Forces 13 101 13 [1,5,0,12,2,8,9,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step354105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354107⟩, True.intro⟩, step354108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354109 : Forces 13 101 14 [1,5,0,0,2,8,9,12,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step354110 : Forces 13 101 14 [1,5,13,0,2,8,9,12,11,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step354111 : Forces 13 101 14 [1,5,0,13,2,8,9,12,11,0,4,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step354112 : Forces 13 101 14 [1,5,0,0,2,8,9,12,11,13,4,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step264055 : Forces 13 101 13 [1,5,0,0,2,8,9,12,11,0,4,3] [] Required := by
  refine splitGap ?_ step354109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354110⟩, step354111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264056 : Forces 13 101 13 [1,5,0,0,2,8,9,0,11,12,4,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step176172 : Forces 13 101 12 [1,5,0,0,2,8,9,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step264052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264053⟩, step264054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264055⟩, True.intro⟩, step264056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176173 : Forces 13 101 12 [1,5,0,0,2,8,9,0,0,11,4,3] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step109483 : Forces 13 101 11 [1,5,0,0,2,8,9,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step176168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176169⟩, step176170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176171⟩, step176172⟩, step176173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57351 : Forces 13 101 10 [1,5,0,0,2,8,9,0,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step109483
  decide +kernel

theorem step176174 : Forces 13 101 12 [1,5,0,0,2,8,0,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264057 : Forces 13 101 13 [1,5,11,0,2,8,0,9,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step264058 : Forces 13 101 13 [1,5,11,12,2,8,0,9,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step354113 : Forces 13 101 14 [1,5,11,0,2,8,12,9,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step354114 : Forces 13 101 14 [1,5,11,13,2,8,12,9,0,0,4,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step354115 : Forces 13 101 14 [1,5,11,0,2,8,12,9,13,0,4,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step354116 : Forces 13 101 14 [1,5,11,0,2,8,12,9,0,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step264059 : Forces 13 101 13 [1,5,11,0,2,8,12,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step354113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354115⟩, step354116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354117 : Forces 13 101 14 [1,5,11,0,2,8,0,9,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354118 : Forces 13 101 14 [1,5,11,13,2,8,0,9,12,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step354119 : Forces 13 101 14 [1,5,11,0,2,8,13,9,12,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step354120 : Forces 13 101 14 [1,5,11,0,2,8,0,9,12,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step264060 : Forces 13 101 13 [1,5,11,0,2,8,0,9,12,0,4,3] [] Required := by
  refine splitGap ?_ step354117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354118⟩, True.intro⟩, True.intro⟩, step354119⟩, True.intro⟩, True.intro⟩, step354120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264061 : Forces 13 101 13 [1,5,11,0,2,8,0,9,0,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step176175 : Forces 13 101 12 [1,5,11,0,2,8,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step264057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264058⟩, True.intro⟩, True.intro⟩, step264059⟩, True.intro⟩, step264060⟩, step264061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176176 : Forces 13 101 12 [1,5,0,11,2,8,0,9,0,0,4,3] [] Required := by
  refine priced 9998 [(769,p 0x1964c4a0992730839441c834618830c2),(769,p 0xb92948739c18c6),(1539,p 0x5494a439ce)] ?_
  decide +kernel

theorem step264062 : Forces 13 101 13 [1,5,0,0,2,8,11,9,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step354121 : Forces 13 101 14 [1,5,12,0,2,8,11,9,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step354122 : Forces 13 101 14 [1,5,12,13,2,8,11,9,0,0,4,3] [] Required := by
  refine collision 1 4 4 8 30 ?_
  decide +kernel

theorem step406436 : Forces 13 101 15 [1,5,12,0,2,8,11,9,13,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406437 : Forces 13 101 15 [1,5,12,14,2,8,11,9,13,0,4,3] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step406438 : Forces 13 101 15 [1,5,12,0,2,8,11,9,13,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354123 : Forces 13 101 14 [1,5,12,0,2,8,11,9,13,0,4,3] [] Required := by
  refine splitGap ?_ step406436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354124 : Forces 13 101 14 [1,5,12,0,2,8,11,9,0,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264063 : Forces 13 101 13 [1,5,12,0,2,8,11,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step354121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354123⟩, step354124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354125 : Forces 13 101 14 [1,5,0,12,2,8,11,9,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step354126 : Forces 13 101 14 [1,5,13,12,2,8,11,9,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step354127 : Forces 13 101 14 [1,5,0,12,2,8,11,9,13,0,4,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step354128 : Forces 13 101 14 [1,5,0,12,2,8,11,9,0,13,4,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264064 : Forces 13 101 13 [1,5,0,12,2,8,11,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step354125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354127⟩, step354128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264065 : Forces 13 101 13 [1,5,0,0,2,8,11,9,12,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step264066 : Forces 13 101 13 [1,5,0,0,2,8,11,9,0,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step176177 : Forces 13 101 12 [1,5,0,0,2,8,11,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step264062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264063⟩, step264064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264065⟩, step264066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264067 : Forces 13 101 13 [1,5,0,0,2,8,0,9,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step354129 : Forces 13 101 14 [1,5,12,0,2,8,0,9,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354130 : Forces 13 101 14 [1,5,12,13,2,8,0,9,11,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step406439 : Forces 13 101 15 [1,5,12,0,2,8,13,9,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406440 : Forces 13 101 15 [1,5,12,14,2,8,13,9,11,0,4,3] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step406441 : Forces 13 101 15 [1,5,12,0,2,8,13,9,11,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step354131 : Forces 13 101 14 [1,5,12,0,2,8,13,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step406439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354132 : Forces 13 101 14 [1,5,12,0,2,8,0,9,11,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264068 : Forces 13 101 13 [1,5,12,0,2,8,0,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step354129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354130⟩, True.intro⟩, True.intro⟩, step354131⟩, True.intro⟩, True.intro⟩, step354132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354133 : Forces 13 101 14 [1,5,0,12,2,8,0,9,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step354134 : Forces 13 101 14 [1,5,13,12,2,8,0,9,11,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step354135 : Forces 13 101 14 [1,5,0,12,2,8,13,9,11,0,4,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step354136 : Forces 13 101 14 [1,5,0,12,2,8,0,9,11,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264069 : Forces 13 101 13 [1,5,0,12,2,8,0,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step354133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354135⟩, True.intro⟩, True.intro⟩, step354136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264070 : Forces 13 101 13 [1,5,0,0,2,8,12,9,11,0,4,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step354137 : Forces 13 101 14 [1,5,0,0,2,8,0,9,11,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354138 : Forces 13 101 14 [1,5,13,0,2,8,0,9,11,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step354139 : Forces 13 101 14 [1,5,0,13,2,8,0,9,11,12,4,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step354140 : Forces 13 101 14 [1,5,0,0,2,8,13,9,11,12,4,3] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step264071 : Forces 13 101 13 [1,5,0,0,2,8,0,9,11,12,4,3] [] Required := by
  refine splitGap ?_ step354137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354138⟩, step354139⟩, True.intro⟩, True.intro⟩, step354140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176178 : Forces 13 101 12 [1,5,0,0,2,8,0,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step264067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264068⟩, step264069⟩, True.intro⟩, True.intro⟩, step264070⟩, True.intro⟩, True.intro⟩, step264071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264072 : Forces 13 101 13 [1,5,0,0,2,8,0,9,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264073 : Forces 13 101 13 [1,5,12,0,2,8,0,9,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step264074 : Forces 13 101 13 [1,5,0,12,2,8,0,9,0,11,4,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step354141 : Forces 13 101 14 [1,5,0,0,2,8,12,9,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step354142 : Forces 13 101 14 [1,5,13,0,2,8,12,9,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354143 : Forces 13 101 14 [1,5,0,13,2,8,12,9,0,11,4,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step354144 : Forces 13 101 14 [1,5,0,0,2,8,12,9,13,11,4,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step264075 : Forces 13 101 13 [1,5,0,0,2,8,12,9,0,11,4,3] [] Required := by
  refine splitGap ?_ step354141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354142⟩, step354143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354145 : Forces 13 101 14 [1,5,0,0,2,8,0,9,12,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354146 : Forces 13 101 14 [1,5,13,0,2,8,0,9,12,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354147 : Forces 13 101 14 [1,5,0,13,2,8,0,9,12,11,4,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step354148 : Forces 13 101 14 [1,5,0,0,2,8,13,9,12,11,4,3] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step264076 : Forces 13 101 13 [1,5,0,0,2,8,0,9,12,11,4,3] [] Required := by
  refine splitGap ?_ step354145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354146⟩, step354147⟩, True.intro⟩, True.intro⟩, step354148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176179 : Forces 13 101 12 [1,5,0,0,2,8,0,9,0,11,4,3] [] Required := by
  refine splitGap ?_ step264072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264073⟩, step264074⟩, True.intro⟩, True.intro⟩, step264075⟩, True.intro⟩, step264076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109484 : Forces 13 101 11 [1,5,0,0,2,8,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step176174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176175⟩, step176176⟩, True.intro⟩, True.intro⟩, step176177⟩, True.intro⟩, step176178⟩, step176179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57352 : Forces 13 101 10 [1,5,0,0,2,8,0,9,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step109484
  decide +kernel

theorem step176180 : Forces 13 101 12 [1,5,0,0,2,8,0,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step264077 : Forces 13 101 13 [1,5,11,0,2,8,0,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step264078 : Forces 13 101 13 [1,5,11,12,2,8,0,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step354149 : Forces 13 101 14 [1,5,11,0,2,8,12,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354150 : Forces 13 101 14 [1,5,11,13,2,8,12,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step354151 : Forces 13 101 14 [1,5,11,0,2,8,12,13,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step354152 : Forces 13 101 14 [1,5,11,0,2,8,12,0,9,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step264079 : Forces 13 101 13 [1,5,11,0,2,8,12,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step354149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354151⟩, True.intro⟩, step354152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354153 : Forces 13 101 14 [1,5,11,0,2,8,0,12,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354154 : Forces 13 101 14 [1,5,11,13,2,8,0,12,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step354155 : Forces 13 101 14 [1,5,11,0,2,8,13,12,9,0,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step354156 : Forces 13 101 14 [1,5,11,0,2,8,0,12,9,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step264080 : Forces 13 101 13 [1,5,11,0,2,8,0,12,9,0,4,3] [] Required := by
  refine splitGap ?_ step354153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354154⟩, True.intro⟩, True.intro⟩, step354155⟩, True.intro⟩, True.intro⟩, step354156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264081 : Forces 13 101 13 [1,5,11,0,2,8,0,0,9,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step176181 : Forces 13 101 12 [1,5,11,0,2,8,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step264077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264078⟩, True.intro⟩, True.intro⟩, step264079⟩, step264080⟩, True.intro⟩, step264081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176182 : Forces 13 101 12 [1,5,0,11,2,8,0,0,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1931492e990730839439c834518828c2),(2,p 0x294a2239ce)] ?_
  decide +kernel

theorem step264082 : Forces 13 101 13 [1,5,0,0,2,8,11,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step354157 : Forces 13 101 14 [1,5,12,0,2,8,11,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354158 : Forces 13 101 14 [1,5,12,13,2,8,11,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step406442 : Forces 13 101 15 [1,5,12,0,2,8,11,13,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406443 : Forces 13 101 15 [1,5,12,14,2,8,11,13,9,0,4,3] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step406444 : Forces 13 101 15 [1,5,12,0,2,8,11,13,9,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354159 : Forces 13 101 14 [1,5,12,0,2,8,11,13,9,0,4,3] [] Required := by
  refine splitGap ?_ step406442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354160 : Forces 13 101 14 [1,5,12,0,2,8,11,0,9,13,4,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step264083 : Forces 13 101 13 [1,5,12,0,2,8,11,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step354157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354159⟩, True.intro⟩, step354160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354161 : Forces 13 101 14 [1,5,0,12,2,8,11,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step354162 : Forces 13 101 14 [1,5,13,12,2,8,11,0,9,0,4,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step354163 : Forces 13 101 14 [1,5,0,12,2,8,11,13,9,0,4,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step354164 : Forces 13 101 14 [1,5,0,12,2,8,11,0,9,13,4,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step264084 : Forces 13 101 13 [1,5,0,12,2,8,11,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step354161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354163⟩, True.intro⟩, step354164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264085 : Forces 13 101 13 [1,5,0,0,2,8,11,12,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step264086 : Forces 13 101 13 [1,5,0,0,2,8,11,0,9,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step176183 : Forces 13 101 12 [1,5,0,0,2,8,11,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step264082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264083⟩, step264084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264085⟩, True.intro⟩, step264086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264087 : Forces 13 101 13 [1,5,0,0,2,8,0,11,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step354165 : Forces 13 101 14 [1,5,12,0,2,8,0,11,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354166 : Forces 13 101 14 [1,5,12,13,2,8,0,11,9,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step406445 : Forces 13 101 15 [1,5,12,0,2,8,13,11,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406446 : Forces 13 101 15 [1,5,12,14,2,8,13,11,9,0,4,3] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step406447 : Forces 13 101 15 [1,5,12,0,2,8,13,11,9,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step354167 : Forces 13 101 14 [1,5,12,0,2,8,13,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step406445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354168 : Forces 13 101 14 [1,5,12,0,2,8,0,11,9,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264088 : Forces 13 101 13 [1,5,12,0,2,8,0,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step354165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354166⟩, True.intro⟩, True.intro⟩, step354167⟩, True.intro⟩, True.intro⟩, step354168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354169 : Forces 13 101 14 [1,5,0,12,2,8,0,11,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step354170 : Forces 13 101 14 [1,5,13,12,2,8,0,11,9,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step354171 : Forces 13 101 14 [1,5,0,12,2,8,13,11,9,0,4,3] [] Required := by
  refine priced 9996 [(833,p 0x64c524629034618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step354172 : Forces 13 101 14 [1,5,0,12,2,8,0,11,9,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264089 : Forces 13 101 13 [1,5,0,12,2,8,0,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step354169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354171⟩, True.intro⟩, True.intro⟩, step354172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264090 : Forces 13 101 13 [1,5,0,0,2,8,12,11,9,0,4,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step354173 : Forces 13 101 14 [1,5,0,0,2,8,0,11,9,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354174 : Forces 13 101 14 [1,5,13,0,2,8,0,11,9,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step406448 : Forces 13 101 15 [1,5,0,13,2,8,0,11,9,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step406449 : Forces 13 101 15 [1,5,14,13,2,8,0,11,9,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step406450 : Forces 13 101 15 [1,5,0,13,2,8,14,11,9,12,4,3] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step354175 : Forces 13 101 14 [1,5,0,13,2,8,0,11,9,12,4,3] [] Required := by
  refine splitGap ?_ step406448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354176 : Forces 13 101 14 [1,5,0,0,2,8,13,11,9,12,4,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step264091 : Forces 13 101 13 [1,5,0,0,2,8,0,11,9,12,4,3] [] Required := by
  refine splitGap ?_ step354173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354174⟩, step354175⟩, True.intro⟩, True.intro⟩, step354176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176184 : Forces 13 101 12 [1,5,0,0,2,8,0,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step264087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264088⟩, step264089⟩, True.intro⟩, True.intro⟩, step264090⟩, True.intro⟩, True.intro⟩, step264091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264092 : Forces 13 101 13 [1,5,0,0,2,8,0,0,9,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step264093 : Forces 13 101 13 [1,5,12,0,2,8,0,0,9,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step264094 : Forces 13 101 13 [1,5,0,12,2,8,0,0,9,11,4,3] [] Required := by
  refine priced 1 [(1,p 0x44739c18c6)] ?_
  decide +kernel

theorem step264095 : Forces 13 101 13 [1,5,0,0,2,8,12,0,9,11,4,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step354177 : Forces 13 101 14 [1,5,0,0,2,8,0,12,9,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354178 : Forces 13 101 14 [1,5,13,0,2,8,0,12,9,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354179 : Forces 13 101 14 [1,5,0,13,2,8,0,12,9,11,4,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step354180 : Forces 13 101 14 [1,5,0,0,2,8,13,12,9,11,4,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step264096 : Forces 13 101 13 [1,5,0,0,2,8,0,12,9,11,4,3] [] Required := by
  refine splitGap ?_ step354177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354178⟩, step354179⟩, True.intro⟩, True.intro⟩, step354180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176185 : Forces 13 101 12 [1,5,0,0,2,8,0,0,9,11,4,3] [] Required := by
  refine splitGap ?_ step264092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264093⟩, step264094⟩, True.intro⟩, True.intro⟩, step264095⟩, step264096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109485 : Forces 13 101 11 [1,5,0,0,2,8,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step176180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176181⟩, step176182⟩, True.intro⟩, True.intro⟩, step176183⟩, step176184⟩, True.intro⟩, step176185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57353 : Forces 13 101 10 [1,5,0,0,2,8,0,0,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step109485
  decide +kernel

theorem step57354 : Forces 13 101 10 [1,5,0,0,2,8,0,0,0,9,4,3] [] Required := by
  refine priced 10 [(2,p 0x174d11ce60e728d1c318818c2),(1,p 0x2688e738b1c318818c2),(1,p 0x4d11ce71618c6),(2,p 0x4210)] ?_
  decide +kernel

theorem step26130 : Forces 13 101 9 [1,5,0,0,2,8,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step57348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57349⟩, step57350⟩, True.intro⟩, True.intro⟩, step57351⟩, step57352⟩, step57353⟩, step57354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57355 : Forces 13 101 10 [1,5,0,0,2,0,8,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step109486 : Forces 13 101 11 [1,5,9,0,2,0,8,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step109487 : Forces 13 101 11 [1,5,9,10,2,0,8,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step176186 : Forces 13 101 12 [1,5,9,0,2,10,8,0,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step176187 : Forces 13 101 12 [1,5,9,11,2,10,8,0,0,0,4,3] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step176188 : Forces 13 101 12 [1,5,9,0,2,10,8,11,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step354181 : Forces 13 101 14 [1,5,9,0,2,10,8,0,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354182 : Forces 13 101 14 [1,5,9,13,2,10,8,0,11,0,4,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step444881 : Forces 13 101 17 [1,5,9,0,2,10,8,13,11,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444882 : Forces 13 101 17 [1,5,9,16,2,10,8,13,11,0,4,3] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step444883 : Forces 13 101 17 [1,5,9,0,2,10,8,13,11,16,4,3] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step433192 : Forces 13 101 16 [1,5,9,0,2,10,8,13,11,0,4,3] [] Required := by
  refine splitGap ?_ step444881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406451 : Forces 13 101 15 [1,5,9,0,2,10,8,13,11,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433192
  decide +kernel

theorem step354183 : Forces 13 101 14 [1,5,9,0,2,10,8,13,11,0,4,3] [] Required := by
  refine advance 1 3 ?_ step406451
  decide +kernel

theorem step354184 : Forces 13 101 14 [1,5,9,0,2,10,8,0,11,13,4,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step264097 : Forces 13 101 13 [1,5,9,0,2,10,8,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step354181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354183⟩, True.intro⟩, step354184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176189 : Forces 13 101 12 [1,5,9,0,2,10,8,0,11,0,4,3] [] Required := by
  refine advance 4 6 ?_ step264097
  decide +kernel

theorem step176190 : Forces 13 101 12 [1,5,9,0,2,10,8,0,0,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step109488 : Forces 13 101 11 [1,5,9,0,2,10,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step176186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176188⟩, step176189⟩, step176190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176191 : Forces 13 101 12 [1,5,9,0,2,0,8,10,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step176192 : Forces 13 101 12 [1,5,9,11,2,0,8,10,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step264098 : Forces 13 101 13 [1,5,9,0,2,11,8,10,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step264099 : Forces 13 101 13 [1,5,9,12,2,11,8,10,0,0,4,3] [] Required := by
  refine collision 0 5 5 8 29 ?_
  decide +kernel

theorem step444884 : Forces 13 101 17 [1,5,9,0,2,11,8,10,12,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444885 : Forces 13 101 17 [1,5,9,16,2,11,8,10,12,0,4,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step444886 : Forces 13 101 17 [1,5,9,0,2,11,8,10,12,16,4,3] [] Required := by
  refine priced 2 [(1,p 0x2908)] ?_
  decide +kernel

theorem step433193 : Forces 13 101 16 [1,5,9,0,2,11,8,10,12,0,4,3] [] Required := by
  refine splitGap ?_ step444884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406452 : Forces 13 101 15 [1,5,9,0,2,11,8,10,12,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433193
  decide +kernel

theorem step354185 : Forces 13 101 14 [1,5,9,0,2,11,8,10,12,0,4,3] [] Required := by
  refine advance 1 3 ?_ step406452
  decide +kernel

theorem step264100 : Forces 13 101 13 [1,5,9,0,2,11,8,10,12,0,4,3] [] Required := by
  refine advance 4 6 ?_ step354185
  decide +kernel

theorem step264101 : Forces 13 101 13 [1,5,9,0,2,11,8,10,0,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step176193 : Forces 13 101 12 [1,5,9,0,2,11,8,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step264098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264100⟩, step264101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264102 : Forces 13 101 13 [1,5,9,0,2,0,8,10,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264103 : Forces 13 101 13 [1,5,9,12,2,0,8,10,11,0,4,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step264104 : Forces 13 101 13 [1,5,9,0,2,12,8,10,11,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step354186 : Forces 13 101 14 [1,5,9,0,2,0,8,10,11,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step354187 : Forces 13 101 14 [1,5,9,13,2,0,8,10,11,12,4,3] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step354188 : Forces 13 101 14 [1,5,9,0,2,13,8,10,11,12,4,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step264105 : Forces 13 101 13 [1,5,9,0,2,0,8,10,11,12,4,3] [] Required := by
  refine splitGap ?_ step354186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354187⟩, True.intro⟩, step354188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176194 : Forces 13 101 12 [1,5,9,0,2,0,8,10,11,0,4,3] [] Required := by
  refine splitGap ?_ step264102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264103⟩, True.intro⟩, step264104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176195 : Forces 13 101 12 [1,5,9,0,2,0,8,10,0,11,4,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step109489 : Forces 13 101 11 [1,5,9,0,2,0,8,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step176191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176192⟩, True.intro⟩, step176193⟩, True.intro⟩, True.intro⟩, step176194⟩, step176195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176196 : Forces 13 101 12 [1,5,9,0,2,0,8,0,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step176197 : Forces 13 101 12 [1,5,9,11,2,0,8,0,10,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step264106 : Forces 13 101 13 [1,5,9,0,2,11,8,0,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step264107 : Forces 13 101 13 [1,5,9,12,2,11,8,0,10,0,4,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step444887 : Forces 13 101 17 [1,5,9,0,2,11,8,12,10,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444888 : Forces 13 101 17 [1,5,9,16,2,11,8,12,10,0,4,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step444889 : Forces 13 101 17 [1,5,9,0,2,11,8,12,10,16,4,3] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step433194 : Forces 13 101 16 [1,5,9,0,2,11,8,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step444887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406453 : Forces 13 101 15 [1,5,9,0,2,11,8,12,10,0,4,3] [] Required := by
  refine advance 0 3 ?_ step433194
  decide +kernel

theorem step354189 : Forces 13 101 14 [1,5,9,0,2,11,8,12,10,0,4,3] [] Required := by
  refine advance 1 3 ?_ step406453
  decide +kernel

theorem step264108 : Forces 13 101 13 [1,5,9,0,2,11,8,12,10,0,4,3] [] Required := by
  refine advance 4 6 ?_ step354189
  decide +kernel

theorem step264109 : Forces 13 101 13 [1,5,9,0,2,11,8,0,10,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step176198 : Forces 13 101 12 [1,5,9,0,2,11,8,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step264106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264108⟩, True.intro⟩, step264109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264110 : Forces 13 101 13 [1,5,9,0,2,0,8,11,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step264111 : Forces 13 101 13 [1,5,9,12,2,0,8,11,10,0,4,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step264112 : Forces 13 101 13 [1,5,9,0,2,12,8,11,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step264113 : Forces 13 101 13 [1,5,9,0,2,0,8,11,10,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176199 : Forces 13 101 12 [1,5,9,0,2,0,8,11,10,0,4,3] [] Required := by
  refine splitGap ?_ step264110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264111⟩, True.intro⟩, step264112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176200 : Forces 13 101 12 [1,5,9,0,2,0,8,0,10,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step109490 : Forces 13 101 11 [1,5,9,0,2,0,8,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step176196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176197⟩, True.intro⟩, step176198⟩, True.intro⟩, step176199⟩, True.intro⟩, step176200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109491 : Forces 13 101 11 [1,5,9,0,2,0,8,0,0,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step57356 : Forces 13 101 10 [1,5,9,0,2,0,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step109486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109487⟩, True.intro⟩, step109488⟩, True.intro⟩, step109489⟩, step109490⟩, step109491⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
