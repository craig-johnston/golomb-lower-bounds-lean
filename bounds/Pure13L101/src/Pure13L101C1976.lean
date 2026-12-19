import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46953 : Forces 13 101 9 [3,1,0,0,0,6,0,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46954 : Forces 13 101 9 [3,1,8,0,0,6,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step161138 : Forces 13 101 11 [3,1,0,8,0,6,0,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161139 : Forces 13 101 11 [3,1,10,8,0,6,0,0,5,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step246031 : Forces 13 101 12 [3,1,0,8,10,6,0,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step246032 : Forces 13 101 12 [3,1,11,8,10,6,0,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step342057 : Forces 13 101 13 [3,1,0,8,10,6,11,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342058 : Forces 13 101 13 [3,1,12,8,10,6,11,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step342059 : Forces 13 101 13 [3,1,0,8,10,6,11,12,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step342060 : Forces 13 101 13 [3,1,0,8,10,6,11,0,5,12,7,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step246033 : Forces 13 101 12 [3,1,0,8,10,6,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step342057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342059⟩, True.intro⟩, step342060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246034 : Forces 13 101 12 [3,1,0,8,10,6,0,11,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step246035 : Forces 13 101 12 [3,1,0,8,10,6,0,0,5,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step161140 : Forces 13 101 11 [3,1,0,8,10,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step246031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246033⟩, step246034⟩, True.intro⟩, step246035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246036 : Forces 13 101 12 [3,1,0,8,0,6,10,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step246037 : Forces 13 101 12 [3,1,11,8,0,6,10,0,5,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x64c524a92838941878c520528c2944)] ?_
  decide +kernel

theorem step342061 : Forces 13 101 13 [3,1,0,8,11,6,10,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342062 : Forces 13 101 13 [3,1,12,8,11,6,10,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step342063 : Forces 13 101 13 [3,1,0,8,11,6,10,12,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step342064 : Forces 13 101 13 [3,1,0,8,11,6,10,0,5,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step246038 : Forces 13 101 12 [3,1,0,8,11,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step342061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342063⟩, True.intro⟩, step342064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246039 : Forces 13 101 12 [3,1,0,8,0,6,10,11,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step246040 : Forces 13 101 12 [3,1,0,8,0,6,10,0,5,11,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step161141 : Forces 13 101 11 [3,1,0,8,0,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step246036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246037⟩, True.intro⟩, step246038⟩, True.intro⟩, True.intro⟩, step246039⟩, True.intro⟩, step246040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246041 : Forces 13 101 12 [3,1,0,8,0,6,0,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246042 : Forces 13 101 12 [3,1,11,8,0,6,0,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342065 : Forces 13 101 13 [3,1,0,8,11,6,0,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342066 : Forces 13 101 13 [3,1,12,8,11,6,0,10,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step400347 : Forces 13 101 14 [3,1,0,8,11,6,12,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400348 : Forces 13 101 14 [3,1,13,8,11,6,12,10,5,0,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step400349 : Forces 13 101 14 [3,1,0,8,11,6,12,10,5,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step342067 : Forces 13 101 13 [3,1,0,8,11,6,12,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step400347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342068 : Forces 13 101 13 [3,1,0,8,11,6,0,10,5,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step246043 : Forces 13 101 12 [3,1,0,8,11,6,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step342065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342067⟩, True.intro⟩, True.intro⟩, step342068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342069 : Forces 13 101 13 [3,1,0,8,0,6,11,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342070 : Forces 13 101 13 [3,1,12,8,0,6,11,10,5,0,7,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step342071 : Forces 13 101 13 [3,1,0,8,12,6,11,10,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step342072 : Forces 13 101 13 [3,1,0,8,0,6,11,10,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step246044 : Forces 13 101 12 [3,1,0,8,0,6,11,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step342069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342070⟩, True.intro⟩, step342071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246045 : Forces 13 101 12 [3,1,0,8,0,6,0,10,5,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step161142 : Forces 13 101 11 [3,1,0,8,0,6,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step246041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246042⟩, True.intro⟩, step246043⟩, True.intro⟩, step246044⟩, True.intro⟩, True.intro⟩, step246045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161143 : Forces 13 101 11 [3,1,0,8,0,6,0,0,5,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step96303 : Forces 13 101 10 [3,1,0,8,0,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step161138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161139⟩, True.intro⟩, step161140⟩, True.intro⟩, step161141⟩, step161142⟩, True.intro⟩, step161143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46955 : Forces 13 101 9 [3,1,0,8,0,6,0,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96303
  decide +kernel

theorem step161144 : Forces 13 101 11 [3,1,0,0,8,6,0,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step161145 : Forces 13 101 11 [3,1,10,0,8,6,0,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step246046 : Forces 13 101 12 [3,1,0,10,8,6,0,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step246047 : Forces 13 101 12 [3,1,11,10,8,6,0,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step342073 : Forces 13 101 13 [3,1,0,10,8,6,11,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342074 : Forces 13 101 13 [3,1,12,10,8,6,11,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step342075 : Forces 13 101 13 [3,1,0,10,8,6,11,12,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step342076 : Forces 13 101 13 [3,1,0,10,8,6,11,0,5,12,7,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step246048 : Forces 13 101 12 [3,1,0,10,8,6,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step342073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342075⟩, True.intro⟩, step342076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342077 : Forces 13 101 13 [3,1,0,10,8,6,0,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342078 : Forces 13 101 13 [3,1,12,10,8,6,0,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342079 : Forces 13 101 13 [3,1,0,10,8,6,12,11,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step342080 : Forces 13 101 13 [3,1,0,10,8,6,0,11,5,12,7,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step246049 : Forces 13 101 12 [3,1,0,10,8,6,0,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step342077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342079⟩, True.intro⟩, True.intro⟩, step342080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246050 : Forces 13 101 12 [3,1,0,10,8,6,0,0,5,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step161146 : Forces 13 101 11 [3,1,0,10,8,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step246046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246048⟩, step246049⟩, True.intro⟩, step246050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246051 : Forces 13 101 12 [3,1,0,0,8,6,10,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step246052 : Forces 13 101 12 [3,1,11,0,8,6,10,0,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step342081 : Forces 13 101 13 [3,1,0,11,8,6,10,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342082 : Forces 13 101 13 [3,1,12,11,8,6,10,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step400350 : Forces 13 101 14 [3,1,0,11,8,6,10,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400351 : Forces 13 101 14 [3,1,13,11,8,6,10,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step400352 : Forces 13 101 14 [3,1,0,11,8,6,10,12,5,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step342083 : Forces 13 101 13 [3,1,0,11,8,6,10,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step400350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342084 : Forces 13 101 13 [3,1,0,11,8,6,10,0,5,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step246053 : Forces 13 101 12 [3,1,0,11,8,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step342081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342083⟩, True.intro⟩, step342084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246054 : Forces 13 101 12 [3,1,0,0,8,6,10,11,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step246055 : Forces 13 101 12 [3,1,0,0,8,6,10,0,5,11,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step161147 : Forces 13 101 11 [3,1,0,0,8,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step246051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246052⟩, step246053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246054⟩, True.intro⟩, step246055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246056 : Forces 13 101 12 [3,1,0,0,8,6,0,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step246057 : Forces 13 101 12 [3,1,11,0,8,6,0,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342085 : Forces 13 101 13 [3,1,0,11,8,6,0,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342086 : Forces 13 101 13 [3,1,12,11,8,6,0,10,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step342087 : Forces 13 101 13 [3,1,0,11,8,6,12,10,5,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c528c34618830c2),(416,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step342088 : Forces 13 101 13 [3,1,0,11,8,6,0,10,5,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step246058 : Forces 13 101 12 [3,1,0,11,8,6,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step342085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342087⟩, True.intro⟩, True.intro⟩, step342088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342089 : Forces 13 101 13 [3,1,0,0,8,6,11,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342090 : Forces 13 101 13 [3,1,12,0,8,6,11,10,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step342091 : Forces 13 101 13 [3,1,0,12,8,6,11,10,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step342092 : Forces 13 101 13 [3,1,0,0,8,6,11,10,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step246059 : Forces 13 101 12 [3,1,0,0,8,6,11,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step342089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342090⟩, step342091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342093 : Forces 13 101 13 [3,1,0,0,8,6,0,10,5,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step342094 : Forces 13 101 13 [3,1,12,0,8,6,0,10,5,11,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step342095 : Forces 13 101 13 [3,1,0,12,8,6,0,10,5,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step342096 : Forces 13 101 13 [3,1,0,0,8,6,12,10,5,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step246060 : Forces 13 101 12 [3,1,0,0,8,6,0,10,5,11,7,2] [] Required := by
  refine splitGap ?_ step342093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342094⟩, step342095⟩, True.intro⟩, True.intro⟩, step342096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161148 : Forces 13 101 11 [3,1,0,0,8,6,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step246056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246057⟩, step246058⟩, True.intro⟩, True.intro⟩, step246059⟩, True.intro⟩, True.intro⟩, step246060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161149 : Forces 13 101 11 [3,1,0,0,8,6,0,0,5,10,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step96304 : Forces 13 101 10 [3,1,0,0,8,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step161144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161145⟩, step161146⟩, True.intro⟩, True.intro⟩, step161147⟩, step161148⟩, True.intro⟩, step161149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46956 : Forces 13 101 9 [3,1,0,0,8,6,0,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96304
  decide +kernel

theorem step161150 : Forces 13 101 11 [3,1,0,0,0,6,8,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step161151 : Forces 13 101 11 [3,1,10,0,0,6,8,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step246061 : Forces 13 101 12 [3,1,0,10,0,6,8,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step400353 : Forces 13 101 14 [3,1,11,10,0,6,8,0,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step400354 : Forces 13 101 14 [3,1,11,10,13,6,8,0,5,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step400355 : Forces 13 101 14 [3,1,11,10,0,6,8,13,5,0,7,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step400356 : Forces 13 101 14 [3,1,11,10,0,6,8,0,5,13,7,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step342097 : Forces 13 101 13 [3,1,11,10,0,6,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step400353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400354⟩, True.intro⟩, True.intro⟩, step400355⟩, True.intro⟩, step400356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246062 : Forces 13 101 12 [3,1,11,10,0,6,8,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step342097
  decide +kernel

theorem step342098 : Forces 13 101 13 [3,1,0,10,11,6,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342099 : Forces 13 101 13 [3,1,12,10,11,6,8,0,5,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step342100 : Forces 13 101 13 [3,1,0,10,11,6,8,12,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step342101 : Forces 13 101 13 [3,1,0,10,11,6,8,0,5,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step246063 : Forces 13 101 12 [3,1,0,10,11,6,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step342098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342100⟩, True.intro⟩, step342101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342102 : Forces 13 101 13 [3,1,0,10,0,6,8,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342103 : Forces 13 101 13 [3,1,12,10,0,6,8,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step400357 : Forces 13 101 14 [3,1,0,10,12,6,8,11,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400358 : Forces 13 101 14 [3,1,13,10,12,6,8,11,5,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step400359 : Forces 13 101 14 [3,1,0,10,12,6,8,11,5,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step342104 : Forces 13 101 13 [3,1,0,10,12,6,8,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step400357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342105 : Forces 13 101 13 [3,1,0,10,0,6,8,11,5,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step246064 : Forces 13 101 12 [3,1,0,10,0,6,8,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step342102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342103⟩, True.intro⟩, step342104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246065 : Forces 13 101 12 [3,1,0,10,0,6,8,0,5,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step161152 : Forces 13 101 11 [3,1,0,10,0,6,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step246061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246062⟩, True.intro⟩, step246063⟩, True.intro⟩, True.intro⟩, step246064⟩, True.intro⟩, step246065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246066 : Forces 13 101 12 [3,1,0,0,10,6,8,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step246067 : Forces 13 101 12 [3,1,11,0,10,6,8,0,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step342106 : Forces 13 101 13 [3,1,0,11,10,6,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342107 : Forces 13 101 13 [3,1,12,11,10,6,8,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step400360 : Forces 13 101 14 [3,1,0,11,10,6,8,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400361 : Forces 13 101 14 [3,1,13,11,10,6,8,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step400362 : Forces 13 101 14 [3,1,0,11,10,6,8,12,5,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step342108 : Forces 13 101 13 [3,1,0,11,10,6,8,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step400360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342109 : Forces 13 101 13 [3,1,0,11,10,6,8,0,5,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step246068 : Forces 13 101 12 [3,1,0,11,10,6,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step342106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342108⟩, True.intro⟩, step342109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246069 : Forces 13 101 12 [3,1,0,0,10,6,8,11,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step246070 : Forces 13 101 12 [3,1,0,0,10,6,8,0,5,11,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step161153 : Forces 13 101 11 [3,1,0,0,10,6,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step246066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246067⟩, step246068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246069⟩, True.intro⟩, step246070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246071 : Forces 13 101 12 [3,1,0,0,0,6,8,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step246072 : Forces 13 101 12 [3,1,11,0,0,6,8,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342110 : Forces 13 101 13 [3,1,0,11,0,6,8,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342111 : Forces 13 101 13 [3,1,12,11,0,6,8,10,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step342112 : Forces 13 101 13 [3,1,0,11,12,6,8,10,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step342113 : Forces 13 101 13 [3,1,0,11,0,6,8,10,5,12,7,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step246073 : Forces 13 101 12 [3,1,0,11,0,6,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step342110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342111⟩, True.intro⟩, step342112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342114 : Forces 13 101 13 [3,1,0,0,11,6,8,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342115 : Forces 13 101 13 [3,1,12,0,11,6,8,10,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step342116 : Forces 13 101 13 [3,1,0,12,11,6,8,10,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step342117 : Forces 13 101 13 [3,1,0,0,11,6,8,10,5,12,7,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step246074 : Forces 13 101 12 [3,1,0,0,11,6,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step342114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342115⟩, step342116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246075 : Forces 13 101 12 [3,1,0,0,0,6,8,10,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step161154 : Forces 13 101 11 [3,1,0,0,0,6,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step246071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246072⟩, step246073⟩, step246074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161155 : Forces 13 101 11 [3,1,0,0,0,6,8,0,5,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step96305 : Forces 13 101 10 [3,1,0,0,0,6,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step161150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161151⟩, step161152⟩, step161153⟩, True.intro⟩, True.intro⟩, step161154⟩, True.intro⟩, step161155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46957 : Forces 13 101 9 [3,1,0,0,0,6,8,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96305
  decide +kernel

theorem step161156 : Forces 13 101 11 [3,1,0,0,0,6,0,8,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step161157 : Forces 13 101 11 [3,1,10,0,0,6,0,8,5,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e61e68a41852082102),(555,p 0x19314914a41324e61e68841842082102),(1111,p 0x52941ce71a2108),(1111,p 0x1ce7162108)] ?_
  decide +kernel

theorem step246076 : Forces 13 101 12 [3,1,0,10,0,6,0,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step430734 : Forces 13 101 15 [3,1,11,10,0,6,0,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step430735 : Forces 13 101 15 [3,1,11,10,14,6,0,8,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step430736 : Forces 13 101 15 [3,1,11,10,0,6,14,8,5,0,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step430737 : Forces 13 101 15 [3,1,11,10,0,6,0,8,5,14,7,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step400363 : Forces 13 101 14 [3,1,11,10,0,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step430734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430735⟩, True.intro⟩, step430736⟩, True.intro⟩, True.intro⟩, step430737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342118 : Forces 13 101 13 [3,1,11,10,0,6,0,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step400363
  decide +kernel

theorem step246077 : Forces 13 101 12 [3,1,11,10,0,6,0,8,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step342118
  decide +kernel

theorem step342119 : Forces 13 101 13 [3,1,0,10,11,6,0,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342120 : Forces 13 101 13 [3,1,12,10,11,6,0,8,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step342121 : Forces 13 101 13 [3,1,0,10,11,6,12,8,5,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c528c34618830c2),(416,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step342122 : Forces 13 101 13 [3,1,0,10,11,6,0,8,5,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step246078 : Forces 13 101 12 [3,1,0,10,11,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step342119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342121⟩, True.intro⟩, True.intro⟩, step342122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342123 : Forces 13 101 13 [3,1,0,10,0,6,11,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342124 : Forces 13 101 13 [3,1,12,10,0,6,11,8,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step430738 : Forces 13 101 15 [3,1,0,10,12,6,11,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430739 : Forces 13 101 15 [3,1,14,10,12,6,11,8,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step430740 : Forces 13 101 15 [3,1,0,10,12,6,11,8,5,14,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step400364 : Forces 13 101 14 [3,1,0,10,12,6,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step430738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342125 : Forces 13 101 13 [3,1,0,10,12,6,11,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step400364
  decide +kernel

theorem step342126 : Forces 13 101 13 [3,1,0,10,0,6,11,8,5,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step246079 : Forces 13 101 12 [3,1,0,10,0,6,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step342123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342124⟩, True.intro⟩, step342125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246080 : Forces 13 101 12 [3,1,0,10,0,6,0,8,5,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161158 : Forces 13 101 11 [3,1,0,10,0,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step246076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246077⟩, True.intro⟩, step246078⟩, True.intro⟩, step246079⟩, True.intro⟩, True.intro⟩, step246080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246081 : Forces 13 101 12 [3,1,0,0,10,6,0,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step246082 : Forces 13 101 12 [3,1,11,0,10,6,0,8,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step342127 : Forces 13 101 13 [3,1,0,11,10,6,0,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step342128 : Forces 13 101 13 [3,1,12,11,10,6,0,8,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step342129 : Forces 13 101 13 [3,1,0,11,10,6,12,8,5,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c528c34618830c2),(416,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step342130 : Forces 13 101 13 [3,1,0,11,10,6,0,8,5,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step246083 : Forces 13 101 12 [3,1,0,11,10,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step342127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342129⟩, True.intro⟩, True.intro⟩, step342130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342131 : Forces 13 101 13 [3,1,0,0,10,6,11,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342132 : Forces 13 101 13 [3,1,12,0,10,6,11,8,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step342133 : Forces 13 101 13 [3,1,0,12,10,6,11,8,5,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c528c34618830c2),(416,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step342134 : Forces 13 101 13 [3,1,0,0,10,6,11,8,5,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step246084 : Forces 13 101 12 [3,1,0,0,10,6,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step342131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342132⟩, step342133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246085 : Forces 13 101 12 [3,1,0,0,10,6,0,8,5,11,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step161159 : Forces 13 101 11 [3,1,0,0,10,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step246081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246082⟩, step246083⟩, True.intro⟩, True.intro⟩, step246084⟩, True.intro⟩, True.intro⟩, step246085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246086 : Forces 13 101 12 [3,1,0,0,0,6,10,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step246087 : Forces 13 101 12 [3,1,11,0,0,6,10,8,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x32629229481e58841842082102),(3,p 0x294a1a2108)] ?_
  decide +kernel

theorem step342135 : Forces 13 101 13 [3,1,0,11,0,6,10,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342136 : Forces 13 101 13 [3,1,12,11,0,6,10,8,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step342137 : Forces 13 101 13 [3,1,0,11,12,6,10,8,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step342138 : Forces 13 101 13 [3,1,0,11,0,6,10,8,5,12,7,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step246088 : Forces 13 101 12 [3,1,0,11,0,6,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step342135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342136⟩, True.intro⟩, step342137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342139 : Forces 13 101 13 [3,1,0,0,11,6,10,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342140 : Forces 13 101 13 [3,1,12,0,11,6,10,8,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step342141 : Forces 13 101 13 [3,1,0,12,11,6,10,8,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step342142 : Forces 13 101 13 [3,1,0,0,11,6,10,8,5,12,7,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step246089 : Forces 13 101 12 [3,1,0,0,11,6,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step342139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342140⟩, step342141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246090 : Forces 13 101 12 [3,1,0,0,0,6,10,8,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step161160 : Forces 13 101 11 [3,1,0,0,0,6,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step246086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246087⟩, step246088⟩, step246089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161161 : Forces 13 101 11 [3,1,0,0,0,6,0,8,5,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96306 : Forces 13 101 10 [3,1,0,0,0,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step161156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161157⟩, step161158⟩, step161159⟩, True.intro⟩, step161160⟩, True.intro⟩, True.intro⟩, step161161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46958 : Forces 13 101 9 [3,1,0,0,0,6,0,8,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96306
  decide +kernel

theorem step46959 : Forces 13 101 9 [3,1,0,0,0,6,0,0,5,8,7,2] [] Required := by
  refine priced 9 [(1,p 0xaa641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step20482 : Forces 13 101 8 [3,1,0,0,0,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step46953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46954⟩, step46955⟩, step46956⟩, True.intro⟩, step46957⟩, step46958⟩, True.intro⟩, step46959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20483 : Forces 13 101 8 [3,1,0,0,0,0,6,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step20484 : Forces 13 101 8 [3,1,7,0,0,0,6,0,5,0,0,2] [] Required := by
  refine priced 10001 [(556,p 0xcb2629254a41c9a268a41852082902),(555,p 0xcb2629254941c89e58a41852082102),(1111,p 0xc94a5084207962108),(556,p 0x32529421081a294a)] ?_
  decide +kernel

end Pure13L101
