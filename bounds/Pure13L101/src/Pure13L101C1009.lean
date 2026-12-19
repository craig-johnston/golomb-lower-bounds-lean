import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72628 : Forces 13 101 10 [1,3,0,8,0,0,0,6,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step72629 : Forces 13 101 10 [1,3,9,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step132010 : Forces 13 101 11 [1,3,0,8,9,0,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step132011 : Forces 13 101 11 [1,3,10,8,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a089e318a),(1,p 0x55325281e318c)] ?_
  decide +kernel

theorem step207953 : Forces 13 101 12 [1,3,0,8,9,10,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step207954 : Forces 13 101 12 [1,3,11,8,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step207955 : Forces 13 101 12 [1,3,0,8,9,10,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step207956 : Forces 13 101 12 [1,3,0,8,9,10,0,6,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step300021 : Forces 13 101 13 [1,3,0,8,9,10,0,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300022 : Forces 13 101 13 [1,3,12,8,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step300023 : Forces 13 101 13 [1,3,0,8,9,10,12,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step300024 : Forces 13 101 13 [1,3,0,8,9,10,0,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step207957 : Forces 13 101 12 [1,3,0,8,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step300021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300023⟩, True.intro⟩, step300024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132012 : Forces 13 101 11 [1,3,0,8,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step207953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207955⟩, True.intro⟩, step207956⟩, step207957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207958 : Forces 13 101 12 [1,3,0,8,9,0,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step300025 : Forces 13 101 13 [1,3,11,8,9,0,10,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step300026 : Forces 13 101 13 [1,3,11,8,9,12,10,6,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step300027 : Forces 13 101 13 [1,3,11,8,9,0,10,6,12,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step300028 : Forces 13 101 13 [1,3,11,8,9,0,10,6,0,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step207959 : Forces 13 101 12 [1,3,11,8,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300026⟩, True.intro⟩, True.intro⟩, step300027⟩, step300028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300029 : Forces 13 101 13 [1,3,0,8,9,11,10,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step300030 : Forces 13 101 13 [1,3,12,8,9,11,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step300031 : Forces 13 101 13 [1,3,0,8,9,11,10,6,12,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step300032 : Forces 13 101 13 [1,3,0,8,9,11,10,6,0,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step207960 : Forces 13 101 12 [1,3,0,8,9,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300031⟩, step300032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207961 : Forces 13 101 12 [1,3,0,8,9,0,10,6,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step207962 : Forces 13 101 12 [1,3,0,8,9,0,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step132013 : Forces 13 101 11 [1,3,0,8,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step207958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207959⟩, True.intro⟩, True.intro⟩, step207960⟩, True.intro⟩, True.intro⟩, step207961⟩, step207962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207963 : Forces 13 101 12 [1,3,0,8,9,0,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step300033 : Forces 13 101 13 [1,3,11,8,9,0,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step375385 : Forces 13 101 14 [1,3,11,8,9,12,0,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375386 : Forces 13 101 14 [1,3,11,8,9,12,13,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step375387 : Forces 13 101 14 [1,3,11,8,9,12,0,6,10,13,5,2] [] Required := by
  refine collision 2 5 8 11 28 ?_
  decide +kernel

theorem step300034 : Forces 13 101 13 [1,3,11,8,9,12,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step375385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375386⟩, True.intro⟩, True.intro⟩, step375387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300035 : Forces 13 101 13 [1,3,11,8,9,0,12,6,10,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step300036 : Forces 13 101 13 [1,3,11,8,9,0,0,6,10,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step207964 : Forces 13 101 12 [1,3,11,8,9,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300034⟩, step300035⟩, True.intro⟩, True.intro⟩, step300036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300037 : Forces 13 101 13 [1,3,0,8,9,11,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300038 : Forces 13 101 13 [1,3,12,8,9,11,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300039 : Forces 13 101 13 [1,3,0,8,9,11,12,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step300040 : Forces 13 101 13 [1,3,0,8,9,11,0,6,10,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step207965 : Forces 13 101 12 [1,3,0,8,9,11,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300039⟩, True.intro⟩, True.intro⟩, step300040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207966 : Forces 13 101 12 [1,3,0,8,9,0,11,6,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step207967 : Forces 13 101 12 [1,3,0,8,9,0,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132014 : Forces 13 101 11 [1,3,0,8,9,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step207963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207964⟩, True.intro⟩, True.intro⟩, step207965⟩, step207966⟩, True.intro⟩, True.intro⟩, step207967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132015 : Forces 13 101 11 [1,3,0,8,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72630 : Forces 13 101 10 [1,3,0,8,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132011⟩, True.intro⟩, True.intro⟩, step132012⟩, step132013⟩, True.intro⟩, step132014⟩, step132015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132016 : Forces 13 101 11 [1,3,0,8,0,9,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step132017 : Forces 13 101 11 [1,3,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step207968 : Forces 13 101 12 [1,3,0,8,10,9,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step207969 : Forces 13 101 12 [1,3,11,8,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step300041 : Forces 13 101 13 [1,3,0,8,10,9,11,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step300042 : Forces 13 101 13 [1,3,12,8,10,9,11,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step300043 : Forces 13 101 13 [1,3,0,8,10,9,11,6,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step300044 : Forces 13 101 13 [1,3,0,8,10,9,11,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207970 : Forces 13 101 12 [1,3,0,8,10,9,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300043⟩, step300044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300045 : Forces 13 101 13 [1,3,0,8,10,9,0,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step375388 : Forces 13 101 14 [1,3,12,8,10,9,0,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375389 : Forces 13 101 14 [1,3,12,8,10,9,13,6,11,0,5,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step375390 : Forces 13 101 14 [1,3,12,8,10,9,0,6,11,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step300046 : Forces 13 101 13 [1,3,12,8,10,9,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step375388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375389⟩, True.intro⟩, True.intro⟩, step375390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300047 : Forces 13 101 13 [1,3,0,8,10,9,12,6,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step300048 : Forces 13 101 13 [1,3,0,8,10,9,0,6,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step207971 : Forces 13 101 12 [1,3,0,8,10,9,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step300045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300047⟩, True.intro⟩, True.intro⟩, step300048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207972 : Forces 13 101 12 [1,3,0,8,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step132018 : Forces 13 101 11 [1,3,0,8,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step207968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207970⟩, True.intro⟩, step207971⟩, step207972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207973 : Forces 13 101 12 [1,3,0,8,0,9,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step207974 : Forces 13 101 12 [1,3,11,8,0,9,10,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step207975 : Forces 13 101 12 [1,3,0,8,11,9,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step300049 : Forces 13 101 13 [1,3,0,8,0,9,10,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300050 : Forces 13 101 13 [1,3,12,8,0,9,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step375391 : Forces 13 101 14 [1,3,0,8,12,9,10,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375392 : Forces 13 101 14 [1,3,13,8,12,9,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375393 : Forces 13 101 14 [1,3,0,8,12,9,10,6,11,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300051 : Forces 13 101 13 [1,3,0,8,12,9,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step375391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300052 : Forces 13 101 13 [1,3,0,8,0,9,10,6,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step207976 : Forces 13 101 12 [1,3,0,8,0,9,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step300049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300050⟩, True.intro⟩, step300051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207977 : Forces 13 101 12 [1,3,0,8,0,9,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step132019 : Forces 13 101 11 [1,3,0,8,0,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step207973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207974⟩, True.intro⟩, step207975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207976⟩, step207977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207978 : Forces 13 101 12 [1,3,0,8,0,9,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step300053 : Forces 13 101 13 [1,3,11,8,0,9,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step375394 : Forces 13 101 14 [1,3,11,8,12,9,0,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375395 : Forces 13 101 14 [1,3,11,8,12,9,13,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step375396 : Forces 13 101 14 [1,3,11,8,12,9,0,6,10,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300054 : Forces 13 101 13 [1,3,11,8,12,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step375394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375395⟩, True.intro⟩, True.intro⟩, step375396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375397 : Forces 13 101 14 [1,3,11,8,0,9,12,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step375398 : Forces 13 101 14 [1,3,11,8,13,9,12,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step375399 : Forces 13 101 14 [1,3,11,8,0,9,12,6,10,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step300055 : Forces 13 101 13 [1,3,11,8,0,9,12,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step375397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300056 : Forces 13 101 13 [1,3,11,8,0,9,0,6,10,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step207979 : Forces 13 101 12 [1,3,11,8,0,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300054⟩, True.intro⟩, step300055⟩, True.intro⟩, True.intro⟩, step300056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300057 : Forces 13 101 13 [1,3,0,8,11,9,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300058 : Forces 13 101 13 [1,3,12,8,11,9,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300059 : Forces 13 101 13 [1,3,0,8,11,9,12,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step300060 : Forces 13 101 13 [1,3,0,8,11,9,0,6,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207980 : Forces 13 101 12 [1,3,0,8,11,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300059⟩, True.intro⟩, True.intro⟩, step300060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300061 : Forces 13 101 13 [1,3,0,8,0,9,11,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300062 : Forces 13 101 13 [1,3,12,8,0,9,11,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300063 : Forces 13 101 13 [1,3,0,8,12,9,11,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step300064 : Forces 13 101 13 [1,3,0,8,0,9,11,6,10,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207981 : Forces 13 101 12 [1,3,0,8,0,9,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300062⟩, True.intro⟩, step300063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207982 : Forces 13 101 12 [1,3,0,8,0,9,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132020 : Forces 13 101 11 [1,3,0,8,0,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step207978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207979⟩, True.intro⟩, step207980⟩, True.intro⟩, step207981⟩, True.intro⟩, True.intro⟩, step207982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207983 : Forces 13 101 12 [1,3,0,8,0,9,0,6,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step207984 : Forces 13 101 12 [1,3,11,8,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step300065 : Forces 13 101 13 [1,3,0,8,11,9,0,6,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300066 : Forces 13 101 13 [1,3,12,8,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step375400 : Forces 13 101 14 [1,3,0,8,11,9,12,6,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375401 : Forces 13 101 14 [1,3,13,8,11,9,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step375402 : Forces 13 101 14 [1,3,0,8,11,9,12,6,13,10,5,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step300067 : Forces 13 101 13 [1,3,0,8,11,9,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step375400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300068 : Forces 13 101 13 [1,3,0,8,11,9,0,6,12,10,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step207985 : Forces 13 101 12 [1,3,0,8,11,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step300065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300067⟩, True.intro⟩, step300068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207986 : Forces 13 101 12 [1,3,0,8,0,9,11,6,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step207987 : Forces 13 101 12 [1,3,0,8,0,9,0,6,11,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step132021 : Forces 13 101 11 [1,3,0,8,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step207983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207984⟩, True.intro⟩, step207985⟩, True.intro⟩, step207986⟩, True.intro⟩, step207987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72631 : Forces 13 101 10 [1,3,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132017⟩, True.intro⟩, step132018⟩, True.intro⟩, step132019⟩, True.intro⟩, step132020⟩, step132021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132022 : Forces 13 101 11 [1,3,0,8,0,0,9,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step132023 : Forces 13 101 11 [1,3,10,8,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step207988 : Forces 13 101 12 [1,3,0,8,10,0,9,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step207989 : Forces 13 101 12 [1,3,11,8,10,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step300069 : Forces 13 101 13 [1,3,0,8,10,11,9,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step300070 : Forces 13 101 13 [1,3,12,8,10,11,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step300071 : Forces 13 101 13 [1,3,0,8,10,11,9,6,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step375403 : Forces 13 101 14 [1,3,0,8,10,11,9,6,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375404 : Forces 13 101 14 [1,3,13,8,10,11,9,6,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375405 : Forces 13 101 14 [1,3,0,8,10,11,9,6,13,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step300072 : Forces 13 101 13 [1,3,0,8,10,11,9,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step375403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207990 : Forces 13 101 12 [1,3,0,8,10,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300071⟩, step300072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300073 : Forces 13 101 13 [1,3,0,8,10,0,9,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300074 : Forces 13 101 13 [1,3,12,8,10,0,9,6,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step375406 : Forces 13 101 14 [1,3,0,8,10,12,9,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375407 : Forces 13 101 14 [1,3,13,8,10,12,9,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375408 : Forces 13 101 14 [1,3,0,8,10,12,9,6,11,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step300075 : Forces 13 101 13 [1,3,0,8,10,12,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step375406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300076 : Forces 13 101 13 [1,3,0,8,10,0,9,6,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step207991 : Forces 13 101 12 [1,3,0,8,10,0,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step300073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300074⟩, True.intro⟩, True.intro⟩, step300075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207992 : Forces 13 101 12 [1,3,0,8,10,0,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step132024 : Forces 13 101 11 [1,3,0,8,10,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step207988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207989⟩, True.intro⟩, True.intro⟩, step207990⟩, True.intro⟩, True.intro⟩, step207991⟩, step207992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207993 : Forces 13 101 12 [1,3,0,8,0,10,9,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step207994 : Forces 13 101 12 [1,3,11,8,0,10,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step207995 : Forces 13 101 12 [1,3,0,8,11,10,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step300077 : Forces 13 101 13 [1,3,0,8,0,10,9,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300078 : Forces 13 101 13 [1,3,12,8,0,10,9,6,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step375409 : Forces 13 101 14 [1,3,0,8,12,10,9,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375410 : Forces 13 101 14 [1,3,13,8,12,10,9,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375411 : Forces 13 101 14 [1,3,0,8,12,10,9,6,11,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300079 : Forces 13 101 13 [1,3,0,8,12,10,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step375409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300080 : Forces 13 101 13 [1,3,0,8,0,10,9,6,11,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step207996 : Forces 13 101 12 [1,3,0,8,0,10,9,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step300077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300078⟩, True.intro⟩, step300079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300081 : Forces 13 101 13 [1,3,0,8,0,10,9,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step300082 : Forces 13 101 13 [1,3,12,8,0,10,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375412 : Forces 13 101 14 [1,3,0,8,12,10,9,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375413 : Forces 13 101 14 [1,3,13,8,12,10,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375414 : Forces 13 101 14 [1,3,0,8,12,10,9,6,13,11,5,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step300083 : Forces 13 101 13 [1,3,0,8,12,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step375412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300084 : Forces 13 101 13 [1,3,0,8,0,10,9,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step207997 : Forces 13 101 12 [1,3,0,8,0,10,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step300081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300082⟩, True.intro⟩, step300083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132025 : Forces 13 101 11 [1,3,0,8,0,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step207993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207994⟩, True.intro⟩, step207995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207996⟩, step207997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207998 : Forces 13 101 12 [1,3,0,8,0,0,9,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step207999 : Forces 13 101 12 [1,3,11,8,0,0,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step300085 : Forces 13 101 13 [1,3,0,8,11,0,9,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300086 : Forces 13 101 13 [1,3,12,8,11,0,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step375415 : Forces 13 101 14 [1,3,0,8,11,12,9,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375416 : Forces 13 101 14 [1,3,13,8,11,12,9,6,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step375417 : Forces 13 101 14 [1,3,0,8,11,12,9,6,10,13,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step300087 : Forces 13 101 13 [1,3,0,8,11,12,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step375415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300088 : Forces 13 101 13 [1,3,0,8,11,0,9,6,10,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208000 : Forces 13 101 12 [1,3,0,8,11,0,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300086⟩, True.intro⟩, True.intro⟩, step300087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300089 : Forces 13 101 13 [1,3,0,8,0,11,9,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300090 : Forces 13 101 13 [1,3,12,8,0,11,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300091 : Forces 13 101 13 [1,3,0,8,12,11,9,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step375418 : Forces 13 101 14 [1,3,0,8,0,11,9,6,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step375419 : Forces 13 101 14 [1,3,13,8,0,11,9,6,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step375420 : Forces 13 101 14 [1,3,0,8,13,11,9,6,10,12,5,2] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step300092 : Forces 13 101 13 [1,3,0,8,0,11,9,6,10,12,5,2] [] Required := by
  refine splitGap ?_ step375418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375419⟩, True.intro⟩, step375420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208001 : Forces 13 101 12 [1,3,0,8,0,11,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300090⟩, True.intro⟩, step300091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208002 : Forces 13 101 12 [1,3,0,8,0,0,9,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132026 : Forces 13 101 11 [1,3,0,8,0,0,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step207998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207999⟩, True.intro⟩, step208000⟩, step208001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132027 : Forces 13 101 11 [1,3,0,8,0,0,9,6,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step72632 : Forces 13 101 10 [1,3,0,8,0,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132023⟩, True.intro⟩, step132024⟩, step132025⟩, True.intro⟩, True.intro⟩, step132026⟩, step132027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132028 : Forces 13 101 11 [1,3,0,8,0,0,0,6,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step208003 : Forces 13 101 12 [1,3,10,8,0,0,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step208004 : Forces 13 101 12 [1,3,10,8,11,0,0,6,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134473143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step300093 : Forces 13 101 13 [1,3,10,8,0,11,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step446263 : Forces 13 101 17 [1,3,10,8,12,11,0,6,9,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446264 : Forces 13 101 17 [1,3,10,8,12,11,16,6,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step446265 : Forces 13 101 17 [1,3,10,8,12,11,0,6,9,16,5,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step437771 : Forces 13 101 16 [1,3,10,8,12,11,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step446263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446264⟩, True.intro⟩, True.intro⟩, step446265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417122 : Forces 13 101 15 [1,3,10,8,12,11,0,6,9,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437771
  decide +kernel

theorem step375421 : Forces 13 101 14 [1,3,10,8,12,11,0,6,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417122
  decide +kernel

theorem step300094 : Forces 13 101 13 [1,3,10,8,12,11,0,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375421
  decide +kernel

theorem step300095 : Forces 13 101 13 [1,3,10,8,0,11,12,6,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step300096 : Forces 13 101 13 [1,3,10,8,0,11,0,6,9,12,5,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step208005 : Forces 13 101 12 [1,3,10,8,0,11,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300094⟩, True.intro⟩, step300095⟩, True.intro⟩, True.intro⟩, step300096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208006 : Forces 13 101 12 [1,3,10,8,0,0,11,6,9,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x64a52479a2948),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step208007 : Forces 13 101 12 [1,3,10,8,0,0,0,6,9,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step132029 : Forces 13 101 11 [1,3,10,8,0,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208004⟩, step208005⟩, step208006⟩, True.intro⟩, True.intro⟩, step208007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208008 : Forces 13 101 12 [1,3,0,8,10,0,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step208009 : Forces 13 101 12 [1,3,11,8,10,0,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300097 : Forces 13 101 13 [1,3,0,8,10,11,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300098 : Forces 13 101 13 [1,3,12,8,10,11,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step300099 : Forces 13 101 13 [1,3,0,8,10,11,12,6,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step300100 : Forces 13 101 13 [1,3,0,8,10,11,0,6,9,12,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step208010 : Forces 13 101 12 [1,3,0,8,10,11,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300099⟩, True.intro⟩, True.intro⟩, step300100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300101 : Forces 13 101 13 [1,3,0,8,10,0,11,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300102 : Forces 13 101 13 [1,3,12,8,10,0,11,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375422 : Forces 13 101 14 [1,3,0,8,10,12,11,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375423 : Forces 13 101 14 [1,3,13,8,10,12,11,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step375424 : Forces 13 101 14 [1,3,0,8,10,12,11,6,9,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step300103 : Forces 13 101 13 [1,3,0,8,10,12,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300104 : Forces 13 101 13 [1,3,0,8,10,0,11,6,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step208011 : Forces 13 101 12 [1,3,0,8,10,0,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300102⟩, True.intro⟩, True.intro⟩, step300103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208012 : Forces 13 101 12 [1,3,0,8,10,0,0,6,9,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step132030 : Forces 13 101 11 [1,3,0,8,10,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208009⟩, True.intro⟩, True.intro⟩, step208010⟩, step208011⟩, True.intro⟩, True.intro⟩, step208012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208013 : Forces 13 101 12 [1,3,0,8,0,10,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208014 : Forces 13 101 12 [1,3,11,8,0,10,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300105 : Forces 13 101 13 [1,3,0,8,11,10,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300106 : Forces 13 101 13 [1,3,12,8,11,10,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375425 : Forces 13 101 14 [1,3,0,8,11,10,12,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375426 : Forces 13 101 14 [1,3,13,8,11,10,12,6,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step375427 : Forces 13 101 14 [1,3,0,8,11,10,12,6,9,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step300107 : Forces 13 101 13 [1,3,0,8,11,10,12,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300108 : Forces 13 101 13 [1,3,0,8,11,10,0,6,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208015 : Forces 13 101 12 [1,3,0,8,11,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300107⟩, True.intro⟩, True.intro⟩, step300108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300109 : Forces 13 101 13 [1,3,0,8,0,10,11,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300110 : Forces 13 101 13 [1,3,12,8,0,10,11,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375428 : Forces 13 101 14 [1,3,0,8,12,10,11,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375429 : Forces 13 101 14 [1,3,13,8,12,10,11,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step375430 : Forces 13 101 14 [1,3,0,8,12,10,11,6,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300111 : Forces 13 101 13 [1,3,0,8,12,10,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300112 : Forces 13 101 13 [1,3,0,8,0,10,11,6,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step208016 : Forces 13 101 12 [1,3,0,8,0,10,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300110⟩, True.intro⟩, step300111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300113 : Forces 13 101 13 [1,3,0,8,0,10,0,6,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step300114 : Forces 13 101 13 [1,3,12,8,0,10,0,6,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step300115 : Forces 13 101 13 [1,3,0,8,12,10,0,6,9,11,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step300116 : Forces 13 101 13 [1,3,0,8,0,10,12,6,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step208017 : Forces 13 101 12 [1,3,0,8,0,10,0,6,9,11,5,2] [] Required := by
  refine splitGap ?_ step300113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300114⟩, True.intro⟩, step300115⟩, True.intro⟩, step300116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132031 : Forces 13 101 11 [1,3,0,8,0,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208014⟩, True.intro⟩, step208015⟩, True.intro⟩, step208016⟩, True.intro⟩, True.intro⟩, step208017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208018 : Forces 13 101 12 [1,3,0,8,0,0,10,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step208019 : Forces 13 101 12 [1,3,11,8,0,0,10,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300117 : Forces 13 101 13 [1,3,0,8,11,0,10,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step300118 : Forces 13 101 13 [1,3,12,8,11,0,10,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375431 : Forces 13 101 14 [1,3,0,8,11,12,10,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375432 : Forces 13 101 14 [1,3,13,8,11,12,10,6,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step375433 : Forces 13 101 14 [1,3,0,8,11,12,10,6,9,13,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step300119 : Forces 13 101 13 [1,3,0,8,11,12,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300120 : Forces 13 101 13 [1,3,0,8,11,0,10,6,9,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208020 : Forces 13 101 12 [1,3,0,8,11,0,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300118⟩, True.intro⟩, True.intro⟩, step300119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300121 : Forces 13 101 13 [1,3,0,8,0,11,10,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300122 : Forces 13 101 13 [1,3,12,8,0,11,10,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375434 : Forces 13 101 14 [1,3,0,8,12,11,10,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375435 : Forces 13 101 14 [1,3,13,8,12,11,10,6,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step375436 : Forces 13 101 14 [1,3,0,8,12,11,10,6,9,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step300123 : Forces 13 101 13 [1,3,0,8,12,11,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300124 : Forces 13 101 13 [1,3,0,8,0,11,10,6,9,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step208021 : Forces 13 101 12 [1,3,0,8,0,11,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300122⟩, True.intro⟩, step300123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208022 : Forces 13 101 12 [1,3,0,8,0,0,10,6,9,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step132032 : Forces 13 101 11 [1,3,0,8,0,0,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208019⟩, True.intro⟩, step208020⟩, step208021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132033 : Forces 13 101 11 [1,3,0,8,0,0,0,6,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step72633 : Forces 13 101 10 [1,3,0,8,0,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step132028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132029⟩, True.intro⟩, step132030⟩, step132031⟩, step132032⟩, True.intro⟩, True.intro⟩, step132033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132034 : Forces 13 101 11 [1,3,0,8,0,0,0,6,0,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step132035 : Forces 13 101 11 [1,3,10,8,0,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step208023 : Forces 13 101 12 [1,3,0,8,10,0,0,6,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step208024 : Forces 13 101 12 [1,3,11,8,10,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step300125 : Forces 13 101 13 [1,3,0,8,10,11,0,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300126 : Forces 13 101 13 [1,3,12,8,10,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step300127 : Forces 13 101 13 [1,3,0,8,10,11,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step300128 : Forces 13 101 13 [1,3,0,8,10,11,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step208025 : Forces 13 101 12 [1,3,0,8,10,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step300125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300127⟩, True.intro⟩, step300128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300129 : Forces 13 101 13 [1,3,0,8,10,0,11,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step300130 : Forces 13 101 13 [1,3,12,8,10,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375437 : Forces 13 101 14 [1,3,0,8,10,12,11,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375438 : Forces 13 101 14 [1,3,13,8,10,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375439 : Forces 13 101 14 [1,3,0,8,10,12,11,6,13,9,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step300131 : Forces 13 101 13 [1,3,0,8,10,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step375437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300132 : Forces 13 101 13 [1,3,0,8,10,0,11,6,12,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step208026 : Forces 13 101 12 [1,3,0,8,10,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step300129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300130⟩, True.intro⟩, True.intro⟩, step300131⟩, True.intro⟩, True.intro⟩, step300132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300133 : Forces 13 101 13 [1,3,0,8,10,0,0,6,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step300134 : Forces 13 101 13 [1,3,12,8,10,0,0,6,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375440 : Forces 13 101 14 [1,3,0,8,10,12,0,6,11,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step375441 : Forces 13 101 14 [1,3,13,8,10,12,0,6,11,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375442 : Forces 13 101 14 [1,3,0,8,10,12,13,6,11,9,5,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step300135 : Forces 13 101 13 [1,3,0,8,10,12,0,6,11,9,5,2] [] Required := by
  refine splitGap ?_ step375440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300136 : Forces 13 101 13 [1,3,0,8,10,0,12,6,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step208027 : Forces 13 101 12 [1,3,0,8,10,0,0,6,11,9,5,2] [] Required := by
  refine splitGap ?_ step300133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300134⟩, True.intro⟩, True.intro⟩, step300135⟩, step300136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132036 : Forces 13 101 11 [1,3,0,8,10,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step208023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208024⟩, True.intro⟩, True.intro⟩, step208025⟩, step208026⟩, True.intro⟩, step208027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208028 : Forces 13 101 12 [1,3,0,8,0,10,0,6,0,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208029 : Forces 13 101 12 [1,3,11,8,0,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step300137 : Forces 13 101 13 [1,3,0,8,11,10,0,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300138 : Forces 13 101 13 [1,3,12,8,11,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375443 : Forces 13 101 14 [1,3,0,8,11,10,12,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375444 : Forces 13 101 14 [1,3,13,8,11,10,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375445 : Forces 13 101 14 [1,3,0,8,11,10,12,6,13,9,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step300139 : Forces 13 101 13 [1,3,0,8,11,10,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step375443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300140 : Forces 13 101 13 [1,3,0,8,11,10,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step208030 : Forces 13 101 12 [1,3,0,8,11,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step300137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300139⟩, True.intro⟩, step300140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300141 : Forces 13 101 13 [1,3,0,8,0,10,11,6,0,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step300142 : Forces 13 101 13 [1,3,12,8,0,10,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step375446 : Forces 13 101 14 [1,3,0,8,12,10,11,6,0,9,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375447 : Forces 13 101 14 [1,3,13,8,12,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step375448 : Forces 13 101 14 [1,3,0,8,12,10,11,6,13,9,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step300143 : Forces 13 101 13 [1,3,0,8,12,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step375446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300144 : Forces 13 101 13 [1,3,0,8,0,10,11,6,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step208031 : Forces 13 101 12 [1,3,0,8,0,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step300141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300142⟩, True.intro⟩, step300143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300145 : Forces 13 101 13 [1,3,0,8,0,10,0,6,11,9,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step300146 : Forces 13 101 13 [1,3,12,8,0,10,0,6,11,9,5,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step300147 : Forces 13 101 13 [1,3,0,8,12,10,0,6,11,9,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step300148 : Forces 13 101 13 [1,3,0,8,0,10,12,6,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step208032 : Forces 13 101 12 [1,3,0,8,0,10,0,6,11,9,5,2] [] Required := by
  refine splitGap ?_ step300145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300146⟩, True.intro⟩, step300147⟩, True.intro⟩, step300148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132037 : Forces 13 101 11 [1,3,0,8,0,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step208028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208029⟩, True.intro⟩, step208030⟩, True.intro⟩, step208031⟩, True.intro⟩, step208032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132038 : Forces 13 101 11 [1,3,0,8,0,0,10,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step132039 : Forces 13 101 11 [1,3,0,8,0,0,0,6,10,9,5,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step72634 : Forces 13 101 10 [1,3,0,8,0,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step132034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132035⟩, True.intro⟩, step132036⟩, step132037⟩, step132038⟩, True.intro⟩, step132039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33666 : Forces 13 101 9 [1,3,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step72628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72629⟩, True.intro⟩, step72630⟩, step72631⟩, step72632⟩, True.intro⟩, step72633⟩, step72634⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
