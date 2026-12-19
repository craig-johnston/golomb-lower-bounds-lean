import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45963 : Forces 13 101 9 [3,1,0,5,0,0,0,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step45964 : Forces 13 101 9 [3,1,8,5,0,0,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step158445 : Forces 13 101 11 [3,1,0,5,8,0,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step158446 : Forces 13 101 11 [3,1,10,5,8,0,0,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step241941 : Forces 13 101 12 [3,1,0,5,8,10,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step241942 : Forces 13 101 12 [3,1,11,5,8,10,0,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step337477 : Forces 13 101 13 [3,1,0,5,8,10,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337478 : Forces 13 101 13 [3,1,12,5,8,10,11,0,6,0,7,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step337479 : Forces 13 101 13 [3,1,0,5,8,10,11,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step337480 : Forces 13 101 13 [3,1,0,5,8,10,11,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step241943 : Forces 13 101 12 [3,1,0,5,8,10,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step337477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337479⟩, True.intro⟩, step337480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241944 : Forces 13 101 12 [3,1,0,5,8,10,0,11,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step241945 : Forces 13 101 12 [3,1,0,5,8,10,0,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step158447 : Forces 13 101 11 [3,1,0,5,8,10,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step241941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241943⟩, step241944⟩, True.intro⟩, step241945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241946 : Forces 13 101 12 [3,1,0,5,8,0,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step241947 : Forces 13 101 12 [3,1,11,5,8,0,10,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step337481 : Forces 13 101 13 [3,1,0,5,8,11,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337482 : Forces 13 101 13 [3,1,12,5,8,11,10,0,6,0,7,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step429718 : Forces 13 101 15 [3,1,0,5,8,11,10,12,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429719 : Forces 13 101 15 [3,1,14,5,8,11,10,12,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step429720 : Forces 13 101 15 [3,1,0,5,8,11,10,12,6,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step397667 : Forces 13 101 14 [3,1,0,5,8,11,10,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step429718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337483 : Forces 13 101 13 [3,1,0,5,8,11,10,12,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step397667
  decide +kernel

theorem step337484 : Forces 13 101 13 [3,1,0,5,8,11,10,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step241948 : Forces 13 101 12 [3,1,0,5,8,11,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step337481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337483⟩, True.intro⟩, step337484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241949 : Forces 13 101 12 [3,1,0,5,8,0,10,11,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step241950 : Forces 13 101 12 [3,1,0,5,8,0,10,0,6,11,7,2] [] Required := by
  refine priced 10000 [(741,p 0x32520e4c731439882c518828c2),(370,p 0x2e4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step158448 : Forces 13 101 11 [3,1,0,5,8,0,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step241946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241947⟩, True.intro⟩, True.intro⟩, step241948⟩, True.intro⟩, step241949⟩, True.intro⟩, step241950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158449 : Forces 13 101 11 [3,1,0,5,8,0,0,10,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step158450 : Forces 13 101 11 [3,1,0,5,8,0,0,0,6,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step94276 : Forces 13 101 10 [3,1,0,5,8,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step158445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158446⟩, True.intro⟩, True.intro⟩, step158447⟩, step158448⟩, step158449⟩, True.intro⟩, step158450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45965 : Forces 13 101 9 [3,1,0,5,8,0,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94276
  decide +kernel

theorem step158451 : Forces 13 101 11 [3,1,0,5,0,8,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158452 : Forces 13 101 11 [3,1,10,5,0,8,0,0,6,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step241951 : Forces 13 101 12 [3,1,0,5,10,8,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step241952 : Forces 13 101 12 [3,1,11,5,10,8,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step337485 : Forces 13 101 13 [3,1,0,5,10,8,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337486 : Forces 13 101 13 [3,1,12,5,10,8,11,0,6,0,7,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step337487 : Forces 13 101 13 [3,1,0,5,10,8,11,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step337488 : Forces 13 101 13 [3,1,0,5,10,8,11,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step241953 : Forces 13 101 12 [3,1,0,5,10,8,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step337485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337487⟩, True.intro⟩, step337488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337489 : Forces 13 101 13 [3,1,0,5,10,8,0,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337490 : Forces 13 101 13 [3,1,12,5,10,8,0,11,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step337491 : Forces 13 101 13 [3,1,0,5,10,8,12,11,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step337492 : Forces 13 101 13 [3,1,0,5,10,8,0,11,6,12,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step241954 : Forces 13 101 12 [3,1,0,5,10,8,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step337489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337491⟩, True.intro⟩, True.intro⟩, step337492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241955 : Forces 13 101 12 [3,1,0,5,10,8,0,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step158453 : Forces 13 101 11 [3,1,0,5,10,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step241951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241953⟩, step241954⟩, True.intro⟩, step241955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241956 : Forces 13 101 12 [3,1,0,5,0,8,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241957 : Forces 13 101 12 [3,1,11,5,0,8,10,0,6,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step337493 : Forces 13 101 13 [3,1,0,5,11,8,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337494 : Forces 13 101 13 [3,1,12,5,11,8,10,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step337495 : Forces 13 101 13 [3,1,0,5,11,8,10,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step337496 : Forces 13 101 13 [3,1,0,5,11,8,10,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step241958 : Forces 13 101 12 [3,1,0,5,11,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step337493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337495⟩, True.intro⟩, step337496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337497 : Forces 13 101 13 [3,1,0,5,0,8,10,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337498 : Forces 13 101 13 [3,1,12,5,0,8,10,11,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step337499 : Forces 13 101 13 [3,1,0,5,12,8,10,11,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step337500 : Forces 13 101 13 [3,1,0,5,0,8,10,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step241959 : Forces 13 101 12 [3,1,0,5,0,8,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step337497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337498⟩, True.intro⟩, step337499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241960 : Forces 13 101 12 [3,1,0,5,0,8,10,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step158454 : Forces 13 101 11 [3,1,0,5,0,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step241956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241957⟩, True.intro⟩, step241958⟩, True.intro⟩, True.intro⟩, step241959⟩, True.intro⟩, step241960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241961 : Forces 13 101 12 [3,1,0,5,0,8,0,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241962 : Forces 13 101 12 [3,1,11,5,0,8,0,10,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step241963 : Forces 13 101 12 [3,1,0,5,11,8,0,10,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step337501 : Forces 13 101 13 [3,1,0,5,0,8,11,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337502 : Forces 13 101 13 [3,1,12,5,0,8,11,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step397668 : Forces 13 101 14 [3,1,0,5,12,8,11,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397669 : Forces 13 101 14 [3,1,13,5,12,8,11,10,6,0,7,2] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step397670 : Forces 13 101 14 [3,1,0,5,12,8,11,10,6,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step337503 : Forces 13 101 13 [3,1,0,5,12,8,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step397668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337504 : Forces 13 101 13 [3,1,0,5,0,8,11,10,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step241964 : Forces 13 101 12 [3,1,0,5,0,8,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step337501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337502⟩, True.intro⟩, step337503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241965 : Forces 13 101 12 [3,1,0,5,0,8,0,10,6,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step158455 : Forces 13 101 11 [3,1,0,5,0,8,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step241961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241962⟩, True.intro⟩, step241963⟩, True.intro⟩, step241964⟩, True.intro⟩, True.intro⟩, step241965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241966 : Forces 13 101 12 [3,1,0,5,0,8,0,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241967 : Forces 13 101 12 [3,1,11,5,0,8,0,0,6,10,7,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step241968 : Forces 13 101 12 [3,1,0,5,11,8,0,0,6,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241969 : Forces 13 101 12 [3,1,0,5,0,8,11,0,6,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step241970 : Forces 13 101 12 [3,1,0,5,0,8,0,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158456 : Forces 13 101 11 [3,1,0,5,0,8,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step241966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241967⟩, True.intro⟩, step241968⟩, True.intro⟩, step241969⟩, step241970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94277 : Forces 13 101 10 [3,1,0,5,0,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step158451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158452⟩, True.intro⟩, step158453⟩, True.intro⟩, step158454⟩, step158455⟩, True.intro⟩, step158456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45966 : Forces 13 101 9 [3,1,0,5,0,8,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94277
  decide +kernel

theorem step158457 : Forces 13 101 11 [3,1,0,5,0,0,8,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step158458 : Forces 13 101 11 [3,1,10,5,0,0,8,0,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step241971 : Forces 13 101 12 [3,1,0,5,10,0,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step241972 : Forces 13 101 12 [3,1,11,5,10,0,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step337505 : Forces 13 101 13 [3,1,0,5,10,11,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337506 : Forces 13 101 13 [3,1,12,5,10,11,8,0,6,0,7,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step337507 : Forces 13 101 13 [3,1,0,5,10,11,8,12,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step337508 : Forces 13 101 13 [3,1,0,5,10,11,8,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step241973 : Forces 13 101 12 [3,1,0,5,10,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step337505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337507⟩, True.intro⟩, step337508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241974 : Forces 13 101 12 [3,1,0,5,10,0,8,11,6,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e4c831439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step337509 : Forces 13 101 13 [3,1,0,5,10,0,8,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step337510 : Forces 13 101 13 [3,1,12,5,10,0,8,0,6,11,7,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step337511 : Forces 13 101 13 [3,1,0,5,10,12,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step337512 : Forces 13 101 13 [3,1,0,5,10,0,8,12,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step241975 : Forces 13 101 12 [3,1,0,5,10,0,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step337509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337510⟩, True.intro⟩, True.intro⟩, step337511⟩, True.intro⟩, step337512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158459 : Forces 13 101 11 [3,1,0,5,10,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step241971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241972⟩, True.intro⟩, True.intro⟩, step241973⟩, True.intro⟩, step241974⟩, True.intro⟩, step241975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241976 : Forces 13 101 12 [3,1,0,5,0,10,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241977 : Forces 13 101 12 [3,1,11,5,0,10,8,0,6,0,7,2] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step337513 : Forces 13 101 13 [3,1,0,5,11,10,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step337514 : Forces 13 101 13 [3,1,12,5,11,10,8,0,6,0,7,2] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step337515 : Forces 13 101 13 [3,1,0,5,11,10,8,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step337516 : Forces 13 101 13 [3,1,0,5,11,10,8,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step241978 : Forces 13 101 12 [3,1,0,5,11,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step337513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337515⟩, True.intro⟩, step337516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337517 : Forces 13 101 13 [3,1,0,5,0,10,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337518 : Forces 13 101 13 [3,1,12,5,0,10,8,11,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step337519 : Forces 13 101 13 [3,1,0,5,12,10,8,11,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step337520 : Forces 13 101 13 [3,1,0,5,0,10,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step241979 : Forces 13 101 12 [3,1,0,5,0,10,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step337517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337518⟩, True.intro⟩, step337519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241980 : Forces 13 101 12 [3,1,0,5,0,10,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step158460 : Forces 13 101 11 [3,1,0,5,0,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step241976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241977⟩, True.intro⟩, step241978⟩, True.intro⟩, True.intro⟩, step241979⟩, True.intro⟩, step241980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241981 : Forces 13 101 12 [3,1,0,5,0,0,8,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step241982 : Forces 13 101 12 [3,1,11,5,0,0,8,10,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step241983 : Forces 13 101 12 [3,1,0,5,11,0,8,10,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step337521 : Forces 13 101 13 [3,1,0,5,0,11,8,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337522 : Forces 13 101 13 [3,1,12,5,0,11,8,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step397671 : Forces 13 101 14 [3,1,0,5,12,11,8,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397672 : Forces 13 101 14 [3,1,13,5,12,11,8,10,6,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step397673 : Forces 13 101 14 [3,1,0,5,12,11,8,10,6,13,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step337523 : Forces 13 101 13 [3,1,0,5,12,11,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step397671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337524 : Forces 13 101 13 [3,1,0,5,0,11,8,10,6,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step241984 : Forces 13 101 12 [3,1,0,5,0,11,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step337521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337522⟩, True.intro⟩, step337523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241985 : Forces 13 101 12 [3,1,0,5,0,0,8,10,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step158461 : Forces 13 101 11 [3,1,0,5,0,0,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step241981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241982⟩, True.intro⟩, step241983⟩, step241984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158462 : Forces 13 101 11 [3,1,0,5,0,0,8,0,6,10,7,2] [] Required := by
  refine priced 10002 [(476,p 0x64a41c99e39482c518828c2),(476,p 0x54941c89e314824418820c2),(477,p 0x54941c79e314824418820c2),(952,p 0x1a294a)] ?_
  decide +kernel

theorem step94278 : Forces 13 101 10 [3,1,0,5,0,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step158457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158458⟩, True.intro⟩, step158459⟩, step158460⟩, True.intro⟩, step158461⟩, True.intro⟩, step158462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45967 : Forces 13 101 9 [3,1,0,5,0,0,8,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94278
  decide +kernel

theorem step158463 : Forces 13 101 11 [3,1,0,5,0,0,0,8,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step158464 : Forces 13 101 11 [3,1,10,5,0,0,0,8,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step158465 : Forces 13 101 11 [3,1,0,5,10,0,0,8,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step241986 : Forces 13 101 12 [3,1,0,5,0,10,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step241987 : Forces 13 101 12 [3,1,11,5,0,10,0,8,6,0,7,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step241988 : Forces 13 101 12 [3,1,0,5,11,10,0,8,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step337525 : Forces 13 101 13 [3,1,0,5,0,10,11,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337526 : Forces 13 101 13 [3,1,12,5,0,10,11,8,6,0,7,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step397674 : Forces 13 101 14 [3,1,0,5,12,10,11,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397675 : Forces 13 101 14 [3,1,13,5,12,10,11,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step397676 : Forces 13 101 14 [3,1,0,5,12,10,11,8,6,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step337527 : Forces 13 101 13 [3,1,0,5,12,10,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step397674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337528 : Forces 13 101 13 [3,1,0,5,0,10,11,8,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step241989 : Forces 13 101 12 [3,1,0,5,0,10,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step337525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337526⟩, True.intro⟩, step337527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241990 : Forces 13 101 12 [3,1,0,5,0,10,0,8,6,11,7,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step158466 : Forces 13 101 11 [3,1,0,5,0,10,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step241986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241987⟩, True.intro⟩, step241988⟩, True.intro⟩, step241989⟩, True.intro⟩, True.intro⟩, step241990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241991 : Forces 13 101 12 [3,1,0,5,0,0,10,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step241992 : Forces 13 101 12 [3,1,11,5,0,0,10,8,6,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0x64c52462904cf18a40a51852882942),(555,p 0x19314918a4133c62902946),(2222,p 0x1a294a)] ?_
  decide +kernel

theorem step241993 : Forces 13 101 12 [3,1,0,5,11,0,10,8,6,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e4c831439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step337529 : Forces 13 101 13 [3,1,0,5,0,11,10,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337530 : Forces 13 101 13 [3,1,12,5,0,11,10,8,6,0,7,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step397677 : Forces 13 101 14 [3,1,0,5,12,11,10,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397678 : Forces 13 101 14 [3,1,13,5,12,11,10,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step397679 : Forces 13 101 14 [3,1,0,5,12,11,10,8,6,13,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step337531 : Forces 13 101 13 [3,1,0,5,12,11,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step397677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337532 : Forces 13 101 13 [3,1,0,5,0,11,10,8,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step241994 : Forces 13 101 12 [3,1,0,5,0,11,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step337529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337530⟩, True.intro⟩, step337531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241995 : Forces 13 101 12 [3,1,0,5,0,0,10,8,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step158467 : Forces 13 101 11 [3,1,0,5,0,0,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step241991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241992⟩, True.intro⟩, step241993⟩, step241994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158468 : Forces 13 101 11 [3,1,0,5,0,0,0,8,6,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step94279 : Forces 13 101 10 [3,1,0,5,0,0,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step158463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158464⟩, True.intro⟩, step158465⟩, step158466⟩, step158467⟩, True.intro⟩, True.intro⟩, step158468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45968 : Forces 13 101 9 [3,1,0,5,0,0,0,8,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94279
  decide +kernel

theorem step45969 : Forces 13 101 9 [3,1,0,5,0,0,0,0,6,8,7,2] [] Required := by
  refine priced 9998 [(370,p 0xcaa89e39482c518828c2),(741,p 0xba689e394824418820c2),(370,p 0xaa279a314824418820c2),(741,p 0x79a294a)] ?_
  decide +kernel

theorem step20226 : Forces 13 101 8 [3,1,0,5,0,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step45963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45964⟩, True.intro⟩, step45965⟩, step45966⟩, step45967⟩, step45968⟩, True.intro⟩, step45969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20227 : Forces 13 101 8 [3,1,0,5,0,0,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step20228 : Forces 13 101 8 [3,1,7,5,0,0,0,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534d11ca40a51852882942),(1,p 0x19316a329a689e3148),(1,p 0x19316a269a279a2948)] ?_
  decide +kernel

theorem step45970 : Forces 13 101 9 [3,1,0,5,7,0,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step45971 : Forces 13 101 9 [3,1,8,5,7,0,0,0,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step45972 : Forces 13 101 9 [3,1,0,5,7,8,0,0,0,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8cb2a92730839441c834618830c2),(179,p 0x64c5a8caa890730739439c82c518820c2),(536,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step45973 : Forces 13 101 9 [3,1,0,5,7,0,8,0,0,6,0,2] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8cae520e44831439882c518828c2),(555,p 0x64c5a8caa4a0e44831439882c518828c2),(1111,p 0x62d64c8420318c)] ?_
  decide +kernel

theorem step45974 : Forces 13 101 9 [3,1,0,5,7,0,0,8,0,6,0,2] [] Required := by
  refine priced 9997 [(476,p 0x64c5a8c9894154c8314418834618830c2),(476,p 0x64c5a8c98941544831439882c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step45975 : Forces 13 101 9 [3,1,0,5,7,0,0,0,8,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a862d26554c8314398834618828c2),(1,p 0x64c5a862d265544731439882c518828c2),(2,p 0x316b1e318c)] ?_
  decide +kernel

theorem step45976 : Forces 13 101 9 [3,1,0,5,7,0,0,0,0,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x195d344831439882c518828c2),(1,p 0x2689e318c)] ?_
  decide +kernel

theorem step20229 : Forces 13 101 8 [3,1,0,5,7,0,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step45970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45971⟩, True.intro⟩, True.intro⟩, step45972⟩, step45973⟩, step45974⟩, step45975⟩, True.intro⟩, step45976⟩, True.intro⟩
  decide +kernel

theorem step45977 : Forces 13 101 9 [3,1,0,5,0,7,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step45978 : Forces 13 101 9 [3,1,8,5,0,7,0,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb299273111ca40a51852882942),(1,p 0xc98b5194d320e61e3148),(1,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step45979 : Forces 13 101 9 [3,1,0,5,8,7,0,0,0,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8cb2a92730839441c834618830c2),(179,p 0x64c5a8caa890730739439c82c518820c2),(536,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step94280 : Forces 13 101 10 [3,1,0,5,0,7,8,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step94281 : Forces 13 101 10 [3,1,9,5,0,7,8,0,0,6,0,2] [] Required := by
  refine collision 1 4 5 7 15 ?_
  decide +kernel

theorem step94282 : Forces 13 101 10 [3,1,0,5,9,7,8,0,0,6,0,2] [] Required := by
  refine priced 33 [(1,p 0x3262d46592907148308414420834618828c2),(2,p 0x19316a32a928388418420a2c518820c2),(1,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step158469 : Forces 13 101 11 [3,1,0,5,0,7,8,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158470 : Forces 13 101 11 [3,1,10,5,0,7,8,9,0,6,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step158471 : Forces 13 101 11 [3,1,0,5,10,7,8,9,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step158472 : Forces 13 101 11 [3,1,0,5,0,7,8,9,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step241996 : Forces 13 101 12 [3,1,0,5,0,7,8,9,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step241997 : Forces 13 101 12 [3,1,11,5,0,7,8,9,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step241998 : Forces 13 101 12 [3,1,0,5,11,7,8,9,0,6,10,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step241999 : Forces 13 101 12 [3,1,0,5,0,7,8,9,11,6,10,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step158473 : Forces 13 101 11 [3,1,0,5,0,7,8,9,0,6,10,2] [] Required := by
  refine splitGap ?_ step241996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241997⟩, True.intro⟩, step241998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94283 : Forces 13 101 10 [3,1,0,5,0,7,8,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step158469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158470⟩, True.intro⟩, step158471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158472⟩, True.intro⟩, step158473⟩, True.intro⟩
  decide +kernel

theorem step94284 : Forces 13 101 10 [3,1,0,5,0,7,8,0,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step94285 : Forces 13 101 10 [3,1,0,5,0,7,8,0,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step45980 : Forces 13 101 9 [3,1,0,5,0,7,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step94280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94281⟩, True.intro⟩, step94282⟩, True.intro⟩, True.intro⟩, step94283⟩, step94284⟩, True.intro⟩, step94285⟩, True.intro⟩
  decide +kernel

theorem step94286 : Forces 13 101 10 [3,1,0,5,0,7,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94287 : Forces 13 101 10 [3,1,9,5,0,7,0,8,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0b94731320a41051862883142),(104,p 0x3262d464c4a0b9473131ca40e51862883142),(48,p 0x3262d464c4a0b9473111ca40e51862883142),(19,p 0x3262d464c4a0b9073111ca40e51852882942),(200,p 0x3262d464c4a0b90731118a40c51852882942),(200,p 0x3262d464c4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0890730f18a40a51852882942),(57,p 0xc98b5192d282241cc3c52902946),(38,p 0xc98b51929282241cc3c52902946),(19,p 0xc98b51529282241cc3452902946),(915,p 0x64c5a85252447398314a)] ?_
  decide +kernel

theorem step94288 : Forces 13 101 10 [3,1,0,5,9,7,0,8,0,6,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step158474 : Forces 13 101 11 [3,1,0,5,0,7,9,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step158475 : Forces 13 101 11 [3,1,10,5,0,7,9,8,0,6,0,2] [] Required := by
  refine collision 1 4 5 7 16 ?_
  decide +kernel

theorem step158476 : Forces 13 101 11 [3,1,0,5,10,7,9,8,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step158477 : Forces 13 101 11 [3,1,0,5,0,7,9,8,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step158478 : Forces 13 101 11 [3,1,0,5,0,7,9,8,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step94289 : Forces 13 101 10 [3,1,0,5,0,7,9,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step158474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158475⟩, True.intro⟩, step158476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158477⟩, True.intro⟩, step158478⟩, True.intro⟩
  decide +kernel

theorem step94290 : Forces 13 101 10 [3,1,0,5,0,7,0,8,9,6,0,2] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step158479 : Forces 13 101 11 [3,1,0,5,0,7,0,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158480 : Forces 13 101 11 [3,1,10,5,0,7,0,8,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158481 : Forces 13 101 11 [3,1,0,5,10,7,0,8,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step158482 : Forces 13 101 11 [3,1,0,5,0,7,10,8,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step158483 : Forces 13 101 11 [3,1,0,5,0,7,0,8,10,6,9,2] [] Required := by
  refine priced 10002 [(1250,p 0x1320e61e394824418820c2),(417,p 0x111ce61a314824418820c2)] ?_
  decide +kernel

theorem step94291 : Forces 13 101 10 [3,1,0,5,0,7,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step158479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158480⟩, True.intro⟩, step158481⟩, True.intro⟩, step158482⟩, True.intro⟩, step158483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45981 : Forces 13 101 9 [3,1,0,5,0,7,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step94286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94287⟩, True.intro⟩, step94288⟩, True.intro⟩, step94289⟩, True.intro⟩, step94290⟩, True.intro⟩, step94291⟩, True.intro⟩
  decide +kernel

theorem step45982 : Forces 13 101 9 [3,1,0,5,0,7,0,0,8,6,0,2] [] Required := by
  refine priced 10002 [(392,p 0x64c5a862d265524e62239482c518828c2),(392,p 0x64c5a862d255320e61e394824418820c2),(245,p 0x64c5a862d255320e61e314824418820c2),(442,p 0x64c5a862d25511ce61e314824418820c2),(98,p 0xc98b5111ce71a2948)] ?_
  decide +kernel

theorem step94292 : Forces 13 101 10 [3,1,0,5,0,7,0,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94293 : Forces 13 101 10 [3,1,9,5,0,7,0,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94294 : Forces 13 101 10 [3,1,0,5,9,7,0,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step94295 : Forces 13 101 10 [3,1,0,5,0,7,9,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step242000 : Forces 13 101 12 [3,1,0,5,0,7,0,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242001 : Forces 13 101 12 [3,1,11,5,0,7,0,9,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step242002 : Forces 13 101 12 [3,1,0,5,11,7,0,9,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step337533 : Forces 13 101 13 [3,1,0,5,0,7,11,9,0,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337534 : Forces 13 101 13 [3,1,12,5,0,7,11,9,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step397680 : Forces 13 101 14 [3,1,0,5,12,7,11,9,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397681 : Forces 13 101 14 [3,1,13,5,12,7,11,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step397682 : Forces 13 101 14 [3,1,0,5,12,7,11,9,13,6,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step337535 : Forces 13 101 13 [3,1,0,5,12,7,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step397680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337536 : Forces 13 101 13 [3,1,0,5,0,7,11,9,12,6,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step242003 : Forces 13 101 12 [3,1,0,5,0,7,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step337533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337534⟩, True.intro⟩, step337535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242004 : Forces 13 101 12 [3,1,0,5,0,7,0,9,11,6,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step158484 : Forces 13 101 11 [3,1,0,5,0,7,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step242000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242001⟩, True.intro⟩, step242002⟩, True.intro⟩, step242003⟩, True.intro⟩, step242004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94296 : Forces 13 101 10 [3,1,0,5,0,7,0,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step158484
  decide +kernel

theorem step94297 : Forces 13 101 10 [3,1,0,5,0,7,0,0,9,6,8,2] [] Required := by
  refine priced 10002 [(333,p 0x5d320e61e394824418820c2),(334,p 0x55320e61e314824418820c2),(1000,p 0x55120e61e314824418820c2),(666,p 0x111ce7162948)] ?_
  decide +kernel

theorem step45983 : Forces 13 101 9 [3,1,0,5,0,7,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step94292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94293⟩, True.intro⟩, step94294⟩, True.intro⟩, step94295⟩, step94296⟩, step94297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20230 : Forces 13 101 8 [3,1,0,5,0,7,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step45977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45978⟩, True.intro⟩, step45979⟩, True.intro⟩, step45980⟩, step45981⟩, step45982⟩, True.intro⟩, step45983⟩, True.intro⟩
  decide +kernel

end Pure13L101
