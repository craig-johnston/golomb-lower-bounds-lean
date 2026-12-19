import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62894 : Forces 13 101 10 [1,3,0,8,0,0,0,6,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step62895 : Forces 13 101 10 [1,3,9,8,0,0,0,6,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step116433 : Forces 13 101 11 [1,3,0,8,9,0,0,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step116434 : Forces 13 101 11 [1,3,10,8,9,0,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step185645 : Forces 13 101 12 [1,3,0,8,9,10,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step185646 : Forces 13 101 12 [1,3,11,8,9,10,0,6,0,0,2,5] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step185647 : Forces 13 101 12 [1,3,0,8,9,10,11,6,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step185648 : Forces 13 101 12 [1,3,0,8,9,10,0,6,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step273934 : Forces 13 101 13 [1,3,0,8,9,10,0,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step273935 : Forces 13 101 13 [1,3,12,8,9,10,0,6,0,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step273936 : Forces 13 101 13 [1,3,0,8,9,10,12,6,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step273937 : Forces 13 101 13 [1,3,0,8,9,10,0,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step185649 : Forces 13 101 12 [1,3,0,8,9,10,0,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step273934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273936⟩, True.intro⟩, step273937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116435 : Forces 13 101 11 [1,3,0,8,9,10,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185647⟩, True.intro⟩, step185648⟩, step185649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185650 : Forces 13 101 12 [1,3,0,8,9,0,10,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step185651 : Forces 13 101 12 [1,3,11,8,9,0,10,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step273938 : Forces 13 101 13 [1,3,0,8,9,11,10,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273939 : Forces 13 101 13 [1,3,12,8,9,11,10,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step273940 : Forces 13 101 13 [1,3,0,8,9,11,10,6,12,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step360486 : Forces 13 101 14 [1,3,0,8,9,11,10,6,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step360487 : Forces 13 101 14 [1,3,13,8,9,11,10,6,0,12,2,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step360488 : Forces 13 101 14 [1,3,0,8,9,11,10,6,13,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step273941 : Forces 13 101 13 [1,3,0,8,9,11,10,6,0,12,2,5] [] Required := by
  refine splitGap ?_ step360486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185652 : Forces 13 101 12 [1,3,0,8,9,11,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step273938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273940⟩, step273941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185653 : Forces 13 101 12 [1,3,0,8,9,0,10,6,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step273942 : Forces 13 101 13 [1,3,0,8,9,0,10,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step273943 : Forces 13 101 13 [1,3,12,8,9,0,10,6,0,11,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step409684 : Forces 13 101 15 [1,3,0,8,9,12,10,6,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409685 : Forces 13 101 15 [1,3,14,8,9,12,10,6,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409686 : Forces 13 101 15 [1,3,0,8,9,12,10,6,14,11,2,5] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step360489 : Forces 13 101 14 [1,3,0,8,9,12,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step409684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273944 : Forces 13 101 13 [1,3,0,8,9,12,10,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360489
  decide +kernel

theorem step273945 : Forces 13 101 13 [1,3,0,8,9,0,10,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step185654 : Forces 13 101 12 [1,3,0,8,9,0,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step273942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273943⟩, True.intro⟩, True.intro⟩, step273944⟩, True.intro⟩, True.intro⟩, step273945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116436 : Forces 13 101 11 [1,3,0,8,9,0,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185651⟩, True.intro⟩, True.intro⟩, step185652⟩, True.intro⟩, True.intro⟩, step185653⟩, step185654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185655 : Forces 13 101 12 [1,3,0,8,9,0,0,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step185656 : Forces 13 101 12 [1,3,11,8,9,0,0,6,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step273946 : Forces 13 101 13 [1,3,0,8,9,11,0,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step273947 : Forces 13 101 13 [1,3,12,8,9,11,0,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step273948 : Forces 13 101 13 [1,3,0,8,9,11,12,6,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273949 : Forces 13 101 13 [1,3,0,8,9,11,0,6,10,12,2,5] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step185657 : Forces 13 101 12 [1,3,0,8,9,11,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step273946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273948⟩, True.intro⟩, True.intro⟩, step273949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185658 : Forces 13 101 12 [1,3,0,8,9,0,11,6,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step185659 : Forces 13 101 12 [1,3,0,8,9,0,0,6,10,11,2,5] [] Required := by
  refine priced 10003 [(1429,p 0x1344731431882c418820c2),(1428,p 0x1e318c)] ?_
  decide +kernel

theorem step116437 : Forces 13 101 11 [1,3,0,8,9,0,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step185655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185656⟩, True.intro⟩, True.intro⟩, step185657⟩, step185658⟩, True.intro⟩, True.intro⟩, step185659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116438 : Forces 13 101 11 [1,3,0,8,9,0,0,6,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step62896 : Forces 13 101 10 [1,3,0,8,9,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step116433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116434⟩, True.intro⟩, True.intro⟩, step116435⟩, step116436⟩, True.intro⟩, step116437⟩, step116438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116439 : Forces 13 101 11 [1,3,0,8,0,9,0,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116440 : Forces 13 101 11 [1,3,10,8,0,9,0,6,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step185660 : Forces 13 101 12 [1,3,0,8,10,9,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step185661 : Forces 13 101 12 [1,3,11,8,10,9,0,6,0,0,2,5] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step273950 : Forces 13 101 13 [1,3,0,8,10,9,11,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273951 : Forces 13 101 13 [1,3,12,8,10,9,11,6,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step273952 : Forces 13 101 13 [1,3,0,8,10,9,11,6,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step273953 : Forces 13 101 13 [1,3,0,8,10,9,11,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185662 : Forces 13 101 12 [1,3,0,8,10,9,11,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step273950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273952⟩, step273953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273954 : Forces 13 101 13 [1,3,0,8,10,9,0,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step273955 : Forces 13 101 13 [1,3,12,8,10,9,0,6,11,0,2,5] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c8),(2,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step273956 : Forces 13 101 13 [1,3,0,8,10,9,12,6,11,0,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step273957 : Forces 13 101 13 [1,3,0,8,10,9,0,6,11,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185663 : Forces 13 101 12 [1,3,0,8,10,9,0,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step273954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273956⟩, True.intro⟩, True.intro⟩, step273957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185664 : Forces 13 101 12 [1,3,0,8,10,9,0,6,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116441 : Forces 13 101 11 [1,3,0,8,10,9,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185662⟩, True.intro⟩, step185663⟩, step185664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185665 : Forces 13 101 12 [1,3,0,8,0,9,10,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185666 : Forces 13 101 12 [1,3,11,8,0,9,10,6,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step185667 : Forces 13 101 12 [1,3,0,8,11,9,10,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step273958 : Forces 13 101 13 [1,3,0,8,0,9,10,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273959 : Forces 13 101 13 [1,3,12,8,0,9,10,6,11,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step360490 : Forces 13 101 14 [1,3,0,8,12,9,10,6,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360491 : Forces 13 101 14 [1,3,13,8,12,9,10,6,11,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360492 : Forces 13 101 14 [1,3,0,8,12,9,10,6,11,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step273960 : Forces 13 101 13 [1,3,0,8,12,9,10,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step360490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273961 : Forces 13 101 13 [1,3,0,8,0,9,10,6,11,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step185668 : Forces 13 101 12 [1,3,0,8,0,9,10,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step273958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273959⟩, True.intro⟩, step273960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273962 : Forces 13 101 13 [1,3,0,8,0,9,10,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step273963 : Forces 13 101 13 [1,3,12,8,0,9,10,6,0,11,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step409687 : Forces 13 101 15 [1,3,0,8,12,9,10,6,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409688 : Forces 13 101 15 [1,3,14,8,12,9,10,6,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409689 : Forces 13 101 15 [1,3,0,8,12,9,10,6,14,11,2,5] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step360493 : Forces 13 101 14 [1,3,0,8,12,9,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step409687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273964 : Forces 13 101 13 [1,3,0,8,12,9,10,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360493
  decide +kernel

theorem step273965 : Forces 13 101 13 [1,3,0,8,0,9,10,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step185669 : Forces 13 101 12 [1,3,0,8,0,9,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step273962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273963⟩, True.intro⟩, step273964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116442 : Forces 13 101 11 [1,3,0,8,0,9,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185666⟩, True.intro⟩, step185667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185668⟩, step185669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185670 : Forces 13 101 12 [1,3,0,8,0,9,0,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step273966 : Forces 13 101 13 [1,3,11,8,0,9,0,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step273967 : Forces 13 101 13 [1,3,11,8,12,9,0,6,10,0,2,5] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730839439c8),(834,p 0x314a2239cc)] ?_
  decide +kernel

theorem step360494 : Forces 13 101 14 [1,3,11,8,0,9,12,6,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step360495 : Forces 13 101 14 [1,3,11,8,13,9,12,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step360496 : Forces 13 101 14 [1,3,11,8,0,9,12,6,10,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step273968 : Forces 13 101 13 [1,3,11,8,0,9,12,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step360494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273969 : Forces 13 101 13 [1,3,11,8,0,9,0,6,10,12,2,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step185671 : Forces 13 101 12 [1,3,11,8,0,9,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step273966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273967⟩, True.intro⟩, step273968⟩, True.intro⟩, True.intro⟩, step273969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273970 : Forces 13 101 13 [1,3,0,8,11,9,0,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step273971 : Forces 13 101 13 [1,3,12,8,11,9,0,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step273972 : Forces 13 101 13 [1,3,0,8,11,9,12,6,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273973 : Forces 13 101 13 [1,3,0,8,11,9,0,6,10,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185672 : Forces 13 101 12 [1,3,0,8,11,9,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step273970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273972⟩, True.intro⟩, True.intro⟩, step273973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273974 : Forces 13 101 13 [1,3,0,8,0,9,11,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273975 : Forces 13 101 13 [1,3,12,8,0,9,11,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step273976 : Forces 13 101 13 [1,3,0,8,12,9,11,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step273977 : Forces 13 101 13 [1,3,0,8,0,9,11,6,10,12,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step185673 : Forces 13 101 12 [1,3,0,8,0,9,11,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step273974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273975⟩, True.intro⟩, step273976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185674 : Forces 13 101 12 [1,3,0,8,0,9,0,6,10,11,2,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step116443 : Forces 13 101 11 [1,3,0,8,0,9,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step185670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185671⟩, True.intro⟩, step185672⟩, True.intro⟩, step185673⟩, True.intro⟩, True.intro⟩, step185674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185675 : Forces 13 101 12 [1,3,0,8,0,9,0,6,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step185676 : Forces 13 101 12 [1,3,11,8,0,9,0,6,0,10,2,5] [] Required := by
  refine priced 10 [(1,p 0xc9494111ce61a3148),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step360497 : Forces 13 101 14 [1,3,0,8,11,9,0,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360498 : Forces 13 101 14 [1,3,13,8,11,9,0,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step360499 : Forces 13 101 14 [1,3,0,8,11,9,13,6,0,10,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step360500 : Forces 13 101 14 [1,3,0,8,11,9,0,6,13,10,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step273978 : Forces 13 101 13 [1,3,0,8,11,9,0,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step360497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360499⟩, True.intro⟩, step360500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185677 : Forces 13 101 12 [1,3,0,8,11,9,0,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step273978
  decide +kernel

theorem step185678 : Forces 13 101 12 [1,3,0,8,0,9,11,6,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step185679 : Forces 13 101 12 [1,3,0,8,0,9,0,6,11,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step116444 : Forces 13 101 11 [1,3,0,8,0,9,0,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step185675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185676⟩, True.intro⟩, step185677⟩, True.intro⟩, step185678⟩, True.intro⟩, step185679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62897 : Forces 13 101 10 [1,3,0,8,0,9,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step116439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116440⟩, True.intro⟩, step116441⟩, True.intro⟩, step116442⟩, True.intro⟩, step116443⟩, step116444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116445 : Forces 13 101 11 [1,3,0,8,0,0,9,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step116446 : Forces 13 101 11 [1,3,10,8,0,0,9,6,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step185680 : Forces 13 101 12 [1,3,0,8,10,0,9,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step185681 : Forces 13 101 12 [1,3,11,8,10,0,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step273979 : Forces 13 101 13 [1,3,0,8,10,11,9,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273980 : Forces 13 101 13 [1,3,12,8,10,11,9,6,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step273981 : Forces 13 101 13 [1,3,0,8,10,11,9,6,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step360501 : Forces 13 101 14 [1,3,0,8,10,11,9,6,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step360502 : Forces 13 101 14 [1,3,13,8,10,11,9,6,0,12,2,5] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step360503 : Forces 13 101 14 [1,3,0,8,10,11,9,6,13,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step273982 : Forces 13 101 13 [1,3,0,8,10,11,9,6,0,12,2,5] [] Required := by
  refine splitGap ?_ step360501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185682 : Forces 13 101 12 [1,3,0,8,10,11,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step273979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273981⟩, step273982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273983 : Forces 13 101 13 [1,3,0,8,10,0,9,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step273984 : Forces 13 101 13 [1,3,12,8,10,0,9,6,11,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step360504 : Forces 13 101 14 [1,3,0,8,10,12,9,6,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360505 : Forces 13 101 14 [1,3,13,8,10,12,9,6,11,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360506 : Forces 13 101 14 [1,3,0,8,10,12,9,6,11,13,2,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step273985 : Forces 13 101 13 [1,3,0,8,10,12,9,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step360504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273986 : Forces 13 101 13 [1,3,0,8,10,0,9,6,11,12,2,5] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step185683 : Forces 13 101 12 [1,3,0,8,10,0,9,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step273983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273984⟩, True.intro⟩, True.intro⟩, step273985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185684 : Forces 13 101 12 [1,3,0,8,10,0,9,6,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116447 : Forces 13 101 11 [1,3,0,8,10,0,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185681⟩, True.intro⟩, True.intro⟩, step185682⟩, True.intro⟩, True.intro⟩, step185683⟩, step185684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185685 : Forces 13 101 12 [1,3,0,8,0,10,9,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185686 : Forces 13 101 12 [1,3,11,8,0,10,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step185687 : Forces 13 101 12 [1,3,0,8,11,10,9,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step273987 : Forces 13 101 13 [1,3,0,8,0,10,9,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step273988 : Forces 13 101 13 [1,3,12,8,0,10,9,6,11,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step360507 : Forces 13 101 14 [1,3,0,8,12,10,9,6,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360508 : Forces 13 101 14 [1,3,13,8,12,10,9,6,11,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360509 : Forces 13 101 14 [1,3,0,8,12,10,9,6,11,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step273989 : Forces 13 101 13 [1,3,0,8,12,10,9,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step360507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273990 : Forces 13 101 13 [1,3,0,8,0,10,9,6,11,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step185688 : Forces 13 101 12 [1,3,0,8,0,10,9,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step273987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273988⟩, True.intro⟩, step273989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273991 : Forces 13 101 13 [1,3,0,8,0,10,9,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step273992 : Forces 13 101 13 [1,3,12,8,0,10,9,6,0,11,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step409690 : Forces 13 101 15 [1,3,0,8,12,10,9,6,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409691 : Forces 13 101 15 [1,3,14,8,12,10,9,6,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409692 : Forces 13 101 15 [1,3,0,8,12,10,9,6,14,11,2,5] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step360510 : Forces 13 101 14 [1,3,0,8,12,10,9,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step409690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273993 : Forces 13 101 13 [1,3,0,8,12,10,9,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360510
  decide +kernel

theorem step273994 : Forces 13 101 13 [1,3,0,8,0,10,9,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step185689 : Forces 13 101 12 [1,3,0,8,0,10,9,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step273991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273992⟩, True.intro⟩, step273993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116448 : Forces 13 101 11 [1,3,0,8,0,10,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185686⟩, True.intro⟩, step185687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185688⟩, step185689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185690 : Forces 13 101 12 [1,3,0,8,0,0,9,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step185691 : Forces 13 101 12 [1,3,11,8,0,0,9,6,10,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step273995 : Forces 13 101 13 [1,3,0,8,11,0,9,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step273996 : Forces 13 101 13 [1,3,12,8,11,0,9,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step360511 : Forces 13 101 14 [1,3,0,8,11,12,9,6,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360512 : Forces 13 101 14 [1,3,13,8,11,12,9,6,10,0,2,5] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step360513 : Forces 13 101 14 [1,3,0,8,11,12,9,6,10,13,2,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step273997 : Forces 13 101 13 [1,3,0,8,11,12,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step360511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273998 : Forces 13 101 13 [1,3,0,8,11,0,9,6,10,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185692 : Forces 13 101 12 [1,3,0,8,11,0,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step273995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273996⟩, True.intro⟩, True.intro⟩, step273997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273999 : Forces 13 101 13 [1,3,0,8,0,11,9,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274000 : Forces 13 101 13 [1,3,12,8,0,11,9,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274001 : Forces 13 101 13 [1,3,0,8,12,11,9,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step274002 : Forces 13 101 13 [1,3,0,8,0,11,9,6,10,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step185693 : Forces 13 101 12 [1,3,0,8,0,11,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step273999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274000⟩, True.intro⟩, step274001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185694 : Forces 13 101 12 [1,3,0,8,0,0,9,6,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116449 : Forces 13 101 11 [1,3,0,8,0,0,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step185690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185691⟩, True.intro⟩, step185692⟩, step185693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185695 : Forces 13 101 12 [1,3,0,8,0,0,9,6,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step185696 : Forces 13 101 12 [1,3,11,8,0,0,9,6,0,10,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step360514 : Forces 13 101 14 [1,3,0,8,11,0,9,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360515 : Forces 13 101 14 [1,3,13,8,11,0,9,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409693 : Forces 13 101 15 [1,3,0,8,11,13,9,6,0,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409694 : Forces 13 101 15 [1,3,14,8,11,13,9,6,0,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409695 : Forces 13 101 15 [1,3,0,8,11,13,9,6,14,10,2,5] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step360516 : Forces 13 101 14 [1,3,0,8,11,13,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step409693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360517 : Forces 13 101 14 [1,3,0,8,11,0,9,6,13,10,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step274003 : Forces 13 101 13 [1,3,0,8,11,0,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step360514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360515⟩, True.intro⟩, True.intro⟩, step360516⟩, True.intro⟩, True.intro⟩, step360517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185697 : Forces 13 101 12 [1,3,0,8,11,0,9,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step274003
  decide +kernel

theorem step360518 : Forces 13 101 14 [1,3,0,8,0,11,9,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step360519 : Forces 13 101 14 [1,3,13,8,0,11,9,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409696 : Forces 13 101 15 [1,3,0,8,13,11,9,6,0,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409697 : Forces 13 101 15 [1,3,14,8,13,11,9,6,0,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409698 : Forces 13 101 15 [1,3,0,8,13,11,9,6,14,10,2,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step360520 : Forces 13 101 14 [1,3,0,8,13,11,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step409696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360521 : Forces 13 101 14 [1,3,0,8,0,11,9,6,13,10,2,5] [] Required := by
  refine priced 10000 [(667,p 0x2239482c518828c2),(666,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step274004 : Forces 13 101 13 [1,3,0,8,0,11,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step360518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360519⟩, True.intro⟩, step360520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185698 : Forces 13 101 12 [1,3,0,8,0,11,9,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step274004
  decide +kernel

theorem step185699 : Forces 13 101 12 [1,3,0,8,0,0,9,6,11,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step116450 : Forces 13 101 11 [1,3,0,8,0,0,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step185695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185696⟩, True.intro⟩, step185697⟩, step185698⟩, True.intro⟩, True.intro⟩, step185699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62898 : Forces 13 101 10 [1,3,0,8,0,0,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step116445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116446⟩, True.intro⟩, step116447⟩, step116448⟩, True.intro⟩, True.intro⟩, step116449⟩, step116450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116451 : Forces 13 101 11 [1,3,0,8,0,0,0,6,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step116452 : Forces 13 101 11 [1,3,10,8,0,0,0,6,9,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step185700 : Forces 13 101 12 [1,3,0,8,10,0,0,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step185701 : Forces 13 101 12 [1,3,11,8,10,0,0,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274005 : Forces 13 101 13 [1,3,0,8,10,11,0,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274006 : Forces 13 101 13 [1,3,12,8,10,11,0,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274007 : Forces 13 101 13 [1,3,0,8,10,11,12,6,9,0,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step274008 : Forces 13 101 13 [1,3,0,8,10,11,0,6,9,12,2,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step185702 : Forces 13 101 12 [1,3,0,8,10,11,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274007⟩, True.intro⟩, True.intro⟩, step274008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274009 : Forces 13 101 13 [1,3,0,8,10,0,11,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274010 : Forces 13 101 13 [1,3,12,8,10,0,11,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360522 : Forces 13 101 14 [1,3,0,8,10,12,11,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360523 : Forces 13 101 14 [1,3,13,8,10,12,11,6,9,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360524 : Forces 13 101 14 [1,3,0,8,10,12,11,6,9,13,2,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step274011 : Forces 13 101 13 [1,3,0,8,10,12,11,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274012 : Forces 13 101 13 [1,3,0,8,10,0,11,6,9,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step185703 : Forces 13 101 12 [1,3,0,8,10,0,11,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274010⟩, True.intro⟩, True.intro⟩, step274011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185704 : Forces 13 101 12 [1,3,0,8,10,0,0,6,9,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116453 : Forces 13 101 11 [1,3,0,8,10,0,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step185700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185701⟩, True.intro⟩, True.intro⟩, step185702⟩, step185703⟩, True.intro⟩, True.intro⟩, step185704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185705 : Forces 13 101 12 [1,3,0,8,0,10,0,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step185706 : Forces 13 101 12 [1,3,11,8,0,10,0,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274013 : Forces 13 101 13 [1,3,0,8,11,10,0,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274014 : Forces 13 101 13 [1,3,12,8,11,10,0,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360525 : Forces 13 101 14 [1,3,0,8,11,10,12,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360526 : Forces 13 101 14 [1,3,13,8,11,10,12,6,9,0,2,5] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step360527 : Forces 13 101 14 [1,3,0,8,11,10,12,6,9,13,2,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step274015 : Forces 13 101 13 [1,3,0,8,11,10,12,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274016 : Forces 13 101 13 [1,3,0,8,11,10,0,6,9,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185707 : Forces 13 101 12 [1,3,0,8,11,10,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274015⟩, True.intro⟩, True.intro⟩, step274016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274017 : Forces 13 101 13 [1,3,0,8,0,10,11,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274018 : Forces 13 101 13 [1,3,12,8,0,10,11,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360528 : Forces 13 101 14 [1,3,0,8,12,10,11,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360529 : Forces 13 101 14 [1,3,13,8,12,10,11,6,9,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360530 : Forces 13 101 14 [1,3,0,8,12,10,11,6,9,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274019 : Forces 13 101 13 [1,3,0,8,12,10,11,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274020 : Forces 13 101 13 [1,3,0,8,0,10,11,6,9,12,2,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step185708 : Forces 13 101 12 [1,3,0,8,0,10,11,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274018⟩, True.intro⟩, step274019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185709 : Forces 13 101 12 [1,3,0,8,0,10,0,6,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116454 : Forces 13 101 11 [1,3,0,8,0,10,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step185705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185706⟩, True.intro⟩, step185707⟩, True.intro⟩, step185708⟩, True.intro⟩, True.intro⟩, step185709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185710 : Forces 13 101 12 [1,3,0,8,0,0,10,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step185711 : Forces 13 101 12 [1,3,11,8,0,0,10,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274021 : Forces 13 101 13 [1,3,0,8,11,0,10,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274022 : Forces 13 101 13 [1,3,12,8,11,0,10,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360531 : Forces 13 101 14 [1,3,0,8,11,12,10,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360532 : Forces 13 101 14 [1,3,13,8,11,12,10,6,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step360533 : Forces 13 101 14 [1,3,0,8,11,12,10,6,9,13,2,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step274023 : Forces 13 101 13 [1,3,0,8,11,12,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274024 : Forces 13 101 13 [1,3,0,8,11,0,10,6,9,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185712 : Forces 13 101 12 [1,3,0,8,11,0,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274022⟩, True.intro⟩, True.intro⟩, step274023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274025 : Forces 13 101 13 [1,3,0,8,0,11,10,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274026 : Forces 13 101 13 [1,3,12,8,0,11,10,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360534 : Forces 13 101 14 [1,3,0,8,12,11,10,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360535 : Forces 13 101 14 [1,3,13,8,12,11,10,6,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step360536 : Forces 13 101 14 [1,3,0,8,12,11,10,6,9,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274027 : Forces 13 101 13 [1,3,0,8,12,11,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274028 : Forces 13 101 13 [1,3,0,8,0,11,10,6,9,12,2,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step185713 : Forces 13 101 12 [1,3,0,8,0,11,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274026⟩, True.intro⟩, step274027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185714 : Forces 13 101 12 [1,3,0,8,0,0,10,6,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step116455 : Forces 13 101 11 [1,3,0,8,0,0,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step185710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185711⟩, True.intro⟩, step185712⟩, step185713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116456 : Forces 13 101 11 [1,3,0,8,0,0,0,6,9,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step62899 : Forces 13 101 10 [1,3,0,8,0,0,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step116451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116452⟩, True.intro⟩, step116453⟩, step116454⟩, step116455⟩, True.intro⟩, True.intro⟩, step116456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116457 : Forces 13 101 11 [1,3,0,8,0,0,0,6,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step116458 : Forces 13 101 11 [1,3,10,8,0,0,0,6,0,9,2,5] [] Required := by
  refine priced 3 [(1,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step274029 : Forces 13 101 13 [1,3,0,8,10,0,0,6,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step274030 : Forces 13 101 13 [1,3,12,8,10,0,0,6,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step360537 : Forces 13 101 14 [1,3,0,8,10,12,0,6,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360538 : Forces 13 101 14 [1,3,13,8,10,12,0,6,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409699 : Forces 13 101 15 [1,3,0,8,10,12,13,6,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409700 : Forces 13 101 15 [1,3,14,8,10,12,13,6,0,9,2,5] [] Required := by
  refine collision 1 4 5 7 25 ?_
  decide +kernel

theorem step409701 : Forces 13 101 15 [1,3,0,8,10,12,13,6,14,9,2,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step360539 : Forces 13 101 14 [1,3,0,8,10,12,13,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step409699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360540 : Forces 13 101 14 [1,3,0,8,10,12,0,6,13,9,2,5] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step274031 : Forces 13 101 13 [1,3,0,8,10,12,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step360537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360539⟩, True.intro⟩, step360540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274032 : Forces 13 101 13 [1,3,0,8,10,0,12,6,0,9,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step274033 : Forces 13 101 13 [1,3,0,8,10,0,0,6,12,9,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step185715 : Forces 13 101 12 [1,3,0,8,10,0,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step274029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274030⟩, True.intro⟩, True.intro⟩, step274031⟩, step274032⟩, True.intro⟩, step274033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116459 : Forces 13 101 11 [1,3,0,8,10,0,0,6,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step185715
  decide +kernel

theorem step274034 : Forces 13 101 13 [1,3,0,8,0,10,0,6,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step274035 : Forces 13 101 13 [1,3,12,8,0,10,0,6,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step360541 : Forces 13 101 14 [1,3,0,8,12,10,0,6,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360542 : Forces 13 101 14 [1,3,13,8,12,10,0,6,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409702 : Forces 13 101 15 [1,3,0,8,12,10,13,6,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409703 : Forces 13 101 15 [1,3,14,8,12,10,13,6,0,9,2,5] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step409704 : Forces 13 101 15 [1,3,0,8,12,10,13,6,14,9,2,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step360543 : Forces 13 101 14 [1,3,0,8,12,10,13,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step409702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360544 : Forces 13 101 14 [1,3,0,8,12,10,0,6,13,9,2,5] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step274036 : Forces 13 101 13 [1,3,0,8,12,10,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step360541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360543⟩, True.intro⟩, step360544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360545 : Forces 13 101 14 [1,3,0,8,0,10,12,6,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step360546 : Forces 13 101 14 [1,3,13,8,0,10,12,6,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409705 : Forces 13 101 15 [1,3,0,8,13,10,12,6,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409706 : Forces 13 101 15 [1,3,14,8,13,10,12,6,0,9,2,5] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step409707 : Forces 13 101 15 [1,3,0,8,13,10,12,6,14,9,2,5] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step360547 : Forces 13 101 14 [1,3,0,8,13,10,12,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step409705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360548 : Forces 13 101 14 [1,3,0,8,0,10,12,6,13,9,2,5] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step274037 : Forces 13 101 13 [1,3,0,8,0,10,12,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step360545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360546⟩, True.intro⟩, step360547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274038 : Forces 13 101 13 [1,3,0,8,0,10,0,6,12,9,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step185716 : Forces 13 101 12 [1,3,0,8,0,10,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step274034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274035⟩, True.intro⟩, step274036⟩, True.intro⟩, step274037⟩, True.intro⟩, step274038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116460 : Forces 13 101 11 [1,3,0,8,0,10,0,6,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step185716
  decide +kernel

theorem step116461 : Forces 13 101 11 [1,3,0,8,0,0,10,6,0,9,2,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step116462 : Forces 13 101 11 [1,3,0,8,0,0,0,6,10,9,2,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step62900 : Forces 13 101 10 [1,3,0,8,0,0,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step116457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116458⟩, True.intro⟩, step116459⟩, step116460⟩, step116461⟩, True.intro⟩, step116462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29526 : Forces 13 101 9 [1,3,0,8,0,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step62894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62895⟩, True.intro⟩, step62896⟩, step62897⟩, step62898⟩, True.intro⟩, step62899⟩, step62900⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
