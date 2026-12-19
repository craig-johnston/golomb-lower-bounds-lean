import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44871 : Forces 13 101 9 [2,1,0,0,0,7,5,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step44872 : Forces 13 101 9 [2,1,8,0,0,7,5,0,0,0,6,4] [] Required := by
  refine priced 10001 [(588,p 0x32ca64a0e21061e68841842082102),(1177,p 0x32aa64a0e21061e58841842082102),(588,p 0x65321081a2108),(588,p 0x4c8420314a)] ?_
  decide +kernel

theorem step92483 : Forces 13 101 10 [2,1,0,8,0,7,5,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step92484 : Forces 13 101 10 [2,1,9,8,0,7,5,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92485 : Forces 13 101 10 [2,1,0,8,9,7,5,0,0,0,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x6574c941c420c24418820c2),(1666,p 0xaa64210)] ?_
  decide +kernel

theorem step237527 : Forces 13 101 12 [2,1,0,8,0,7,5,9,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237528 : Forces 13 101 12 [2,1,11,8,0,7,5,9,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step237529 : Forces 13 101 12 [2,1,0,8,11,7,5,9,0,0,6,4] [] Required := by
  refine priced 10005 [(667,p 0x659312818938a4984a4a3c718838c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step237530 : Forces 13 101 12 [2,1,0,8,0,7,5,9,11,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(417,p 0x1931491e314824418820c2),(417,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step237531 : Forces 13 101 12 [2,1,0,8,0,7,5,9,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155682 : Forces 13 101 11 [2,1,0,8,0,7,5,9,0,0,6,4] [] Required := by
  refine splitGap ?_ step237527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237528⟩, True.intro⟩, step237529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237530⟩, step237531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92486 : Forces 13 101 10 [2,1,0,8,0,7,5,9,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155682
  decide +kernel

theorem step92487 : Forces 13 101 10 [2,1,0,8,0,7,5,0,9,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step237532 : Forces 13 101 12 [2,1,0,8,0,7,5,0,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step237533 : Forces 13 101 12 [2,1,11,8,0,7,5,0,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step237534 : Forces 13 101 12 [2,1,0,8,11,7,5,0,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step395845 : Forces 13 101 14 [2,1,0,8,0,7,5,11,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395846 : Forces 13 101 14 [2,1,13,8,0,7,5,11,0,9,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step429027 : Forces 13 101 15 [2,1,0,8,13,7,5,11,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429028 : Forces 13 101 15 [2,1,14,8,13,7,5,11,0,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429029 : Forces 13 101 15 [2,1,0,8,13,7,5,11,14,9,6,4] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step395847 : Forces 13 101 14 [2,1,0,8,13,7,5,11,0,9,6,4] [] Required := by
  refine splitGap ?_ step429027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429030 : Forces 13 101 15 [2,1,0,8,0,7,5,11,13,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step429031 : Forces 13 101 15 [2,1,14,8,0,7,5,11,13,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429032 : Forces 13 101 15 [2,1,0,8,14,7,5,11,13,9,6,4] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step395848 : Forces 13 101 14 [2,1,0,8,0,7,5,11,13,9,6,4] [] Required := by
  refine splitGap ?_ step429030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429031⟩, True.intro⟩, step429032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332992 : Forces 13 101 13 [2,1,0,8,0,7,5,11,0,9,6,4] [] Required := by
  refine splitGap ?_ step395845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395846⟩, True.intro⟩, step395847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237535 : Forces 13 101 12 [2,1,0,8,0,7,5,11,0,9,6,4] [] Required := by
  refine advance 5 7 ?_ step332992
  decide +kernel

theorem step237536 : Forces 13 101 12 [2,1,0,8,0,7,5,0,11,9,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step155683 : Forces 13 101 11 [2,1,0,8,0,7,5,0,0,9,6,4] [] Required := by
  refine splitGap ?_ step237532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237533⟩, True.intro⟩, step237534⟩, True.intro⟩, True.intro⟩, step237535⟩, step237536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92488 : Forces 13 101 10 [2,1,0,8,0,7,5,0,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155683
  decide +kernel

theorem step44873 : Forces 13 101 9 [2,1,0,8,0,7,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step92483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92484⟩, True.intro⟩, step92485⟩, True.intro⟩, True.intro⟩, step92486⟩, step92487⟩, step92488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92489 : Forces 13 101 10 [2,1,0,0,8,7,5,0,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step92490 : Forces 13 101 10 [2,1,9,0,8,7,5,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92491 : Forces 13 101 10 [2,1,0,9,8,7,5,0,0,0,6,4] [] Required := by
  refine priced 6 [(1,p 0xcb29928388418420a24418820c2)] ?_
  decide +kernel

theorem step92492 : Forces 13 101 10 [2,1,0,0,8,7,5,9,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step237537 : Forces 13 101 12 [2,1,0,0,8,7,5,0,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237538 : Forces 13 101 12 [2,1,11,0,8,7,5,0,9,0,6,4] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step395849 : Forces 13 101 14 [2,1,0,11,8,7,5,0,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step395850 : Forces 13 101 14 [2,1,13,11,8,7,5,0,9,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step395851 : Forces 13 101 14 [2,1,0,11,8,7,5,13,9,0,6,4] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step395852 : Forces 13 101 14 [2,1,0,11,8,7,5,0,9,13,6,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step332993 : Forces 13 101 13 [2,1,0,11,8,7,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step395849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395851⟩, True.intro⟩, step395852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237539 : Forces 13 101 12 [2,1,0,11,8,7,5,0,9,0,6,4] [] Required := by
  refine advance 5 7 ?_ step332993
  decide +kernel

theorem step237540 : Forces 13 101 12 [2,1,0,0,8,7,5,11,9,0,6,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step237541 : Forces 13 101 12 [2,1,0,0,8,7,5,0,9,11,6,4] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step155684 : Forces 13 101 11 [2,1,0,0,8,7,5,0,9,0,6,4] [] Required := by
  refine splitGap ?_ step237537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237538⟩, step237539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237540⟩, True.intro⟩, step237541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92493 : Forces 13 101 10 [2,1,0,0,8,7,5,0,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155684
  decide +kernel

theorem step92494 : Forces 13 101 10 [2,1,0,0,8,7,5,0,0,9,6,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step44874 : Forces 13 101 9 [2,1,0,0,8,7,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step92489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92490⟩, step92491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92492⟩, step92493⟩, step92494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92495 : Forces 13 101 10 [2,1,0,0,0,7,5,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step92496 : Forces 13 101 10 [2,1,9,0,0,7,5,8,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237542 : Forces 13 101 12 [2,1,0,9,0,7,5,8,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237543 : Forces 13 101 12 [2,1,11,9,0,7,5,8,0,0,6,4] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step237544 : Forces 13 101 12 [2,1,0,9,11,7,5,8,0,0,6,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step237545 : Forces 13 101 12 [2,1,0,9,0,7,5,8,11,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x325a92294822394824418820c2),(834,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step429033 : Forces 13 101 15 [2,1,0,9,0,7,5,8,0,11,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step429034 : Forces 13 101 15 [2,1,14,9,0,7,5,8,0,11,6,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step429035 : Forces 13 101 15 [2,1,0,9,14,7,5,8,0,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step443231 : Forces 13 101 16 [2,1,0,9,0,7,5,8,14,11,6,4] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step443232 : Forces 13 101 16 [2,1,15,9,0,7,5,8,14,11,6,4] [] Required := by
  refine collision 1 4 8 10 25 ?_
  decide +kernel

theorem step443233 : Forces 13 101 16 [2,1,0,9,15,7,5,8,14,11,6,4] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step429036 : Forces 13 101 15 [2,1,0,9,0,7,5,8,14,11,6,4] [] Required := by
  refine splitGap ?_ step443231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443232⟩, True.intro⟩, step443233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395853 : Forces 13 101 14 [2,1,0,9,0,7,5,8,0,11,6,4] [] Required := by
  refine splitGap ?_ step429033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429034⟩, True.intro⟩, step429035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332994 : Forces 13 101 13 [2,1,0,9,0,7,5,8,0,11,6,4] [] Required := by
  refine advance 6 8 ?_ step395853
  decide +kernel

theorem step237546 : Forces 13 101 12 [2,1,0,9,0,7,5,8,0,11,6,4] [] Required := by
  refine advance 5 7 ?_ step332994
  decide +kernel

theorem step155685 : Forces 13 101 11 [2,1,0,9,0,7,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step237542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237543⟩, True.intro⟩, step237544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237545⟩, step237546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92497 : Forces 13 101 10 [2,1,0,9,0,7,5,8,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155685
  decide +kernel

theorem step92498 : Forces 13 101 10 [2,1,0,0,9,7,5,8,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92499 : Forces 13 101 10 [2,1,0,0,0,7,5,8,9,0,6,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92500 : Forces 13 101 10 [2,1,0,0,0,7,5,8,0,9,6,4] [] Required := by
  refine priced 10001 [(1667,p 0x2a4a503491c318818c2),(1666,p 0x4a523491c318818c2),(3334,p 0x2529162108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step44875 : Forces 13 101 9 [2,1,0,0,0,7,5,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step92495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92496⟩, step92497⟩, step92498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92499⟩, step92500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92501 : Forces 13 101 10 [2,1,0,0,0,7,5,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step92502 : Forces 13 101 10 [2,1,9,0,0,7,5,0,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92503 : Forces 13 101 10 [2,1,0,9,0,7,5,0,8,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step237547 : Forces 13 101 12 [2,1,0,0,9,7,5,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237548 : Forces 13 101 12 [2,1,11,0,9,7,5,0,8,0,6,4] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step395854 : Forces 13 101 14 [2,1,0,11,9,7,5,0,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step395855 : Forces 13 101 14 [2,1,13,11,9,7,5,0,8,0,6,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step395856 : Forces 13 101 14 [2,1,0,11,9,7,5,13,8,0,6,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step395857 : Forces 13 101 14 [2,1,0,11,9,7,5,0,8,13,6,4] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step332995 : Forces 13 101 13 [2,1,0,11,9,7,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step395854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395856⟩, True.intro⟩, step395857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237549 : Forces 13 101 12 [2,1,0,11,9,7,5,0,8,0,6,4] [] Required := by
  refine advance 5 7 ?_ step332995
  decide +kernel

theorem step237550 : Forces 13 101 12 [2,1,0,0,9,7,5,11,8,0,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step237551 : Forces 13 101 12 [2,1,0,0,9,7,5,0,8,11,6,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step155686 : Forces 13 101 11 [2,1,0,0,9,7,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step237547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237548⟩, step237549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237550⟩, True.intro⟩, step237551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92504 : Forces 13 101 10 [2,1,0,0,9,7,5,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155686
  decide +kernel

theorem step92505 : Forces 13 101 10 [2,1,0,0,0,7,5,9,8,0,6,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92506 : Forces 13 101 10 [2,1,0,0,0,7,5,0,8,9,6,4] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step44876 : Forces 13 101 9 [2,1,0,0,0,7,5,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step92501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92502⟩, step92503⟩, step92504⟩, True.intro⟩, True.intro⟩, step92505⟩, True.intro⟩, step92506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92507 : Forces 13 101 10 [2,1,0,0,0,7,5,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step92508 : Forces 13 101 10 [2,1,9,0,0,7,5,0,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237552 : Forces 13 101 12 [2,1,0,9,0,7,5,0,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step237553 : Forces 13 101 12 [2,1,11,9,0,7,5,0,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step237554 : Forces 13 101 12 [2,1,0,9,11,7,5,0,0,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step395858 : Forces 13 101 14 [2,1,0,9,0,7,5,11,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395859 : Forces 13 101 14 [2,1,13,9,0,7,5,11,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step443234 : Forces 13 101 16 [2,1,0,9,13,7,5,11,0,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443235 : Forces 13 101 16 [2,1,15,9,13,7,5,11,0,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step443236 : Forces 13 101 16 [2,1,0,9,13,7,5,11,15,8,6,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step429037 : Forces 13 101 15 [2,1,0,9,13,7,5,11,0,8,6,4] [] Required := by
  refine splitGap ?_ step443234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395860 : Forces 13 101 14 [2,1,0,9,13,7,5,11,0,8,6,4] [] Required := by
  refine advance 9 11 ?_ step429037
  decide +kernel

theorem step395861 : Forces 13 101 14 [2,1,0,9,0,7,5,11,13,8,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step332996 : Forces 13 101 13 [2,1,0,9,0,7,5,11,0,8,6,4] [] Required := by
  refine splitGap ?_ step395858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395859⟩, True.intro⟩, step395860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237555 : Forces 13 101 12 [2,1,0,9,0,7,5,11,0,8,6,4] [] Required := by
  refine advance 5 7 ?_ step332996
  decide +kernel

theorem step237556 : Forces 13 101 12 [2,1,0,9,0,7,5,0,11,8,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step155687 : Forces 13 101 11 [2,1,0,9,0,7,5,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step237552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237553⟩, True.intro⟩, step237554⟩, True.intro⟩, True.intro⟩, step237555⟩, step237556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92509 : Forces 13 101 10 [2,1,0,9,0,7,5,0,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155687
  decide +kernel

theorem step92510 : Forces 13 101 10 [2,1,0,0,9,7,5,0,0,8,6,4] [] Required := by
  refine priced 10000 [(1667,p 0x5d3210710830d1c318818c2),(1666,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step92511 : Forces 13 101 10 [2,1,0,0,0,7,5,9,0,8,6,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step92512 : Forces 13 101 10 [2,1,0,0,0,7,5,0,9,8,6,4] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step44877 : Forces 13 101 9 [2,1,0,0,0,7,5,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step92507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92508⟩, step92509⟩, step92510⟩, True.intro⟩, True.intro⟩, step92511⟩, step92512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19900 : Forces 13 101 8 [2,1,0,0,0,7,5,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step44871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44872⟩, step44873⟩, step44874⟩, True.intro⟩, True.intro⟩, step44875⟩, step44876⟩, step44877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44878 : Forces 13 101 9 [2,1,0,0,0,0,5,7,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step44879 : Forces 13 101 9 [2,1,8,0,0,0,5,7,0,0,6,4] [] Required := by
  refine priced 5 [(1,p 0x32b92940949c89e58841842082102)] ?_
  decide +kernel

theorem step92513 : Forces 13 101 10 [2,1,0,8,0,0,5,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step92514 : Forces 13 101 10 [2,1,9,8,0,0,5,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237557 : Forces 13 101 12 [2,1,0,8,9,0,5,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step237558 : Forces 13 101 12 [2,1,11,8,9,0,5,7,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step237559 : Forces 13 101 12 [2,1,0,8,9,11,5,7,0,0,6,4] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c4a4c2c518828c2),(278,p 0x195ca4a04a4e2c518828c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step237560 : Forces 13 101 12 [2,1,0,8,9,0,5,7,11,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step237561 : Forces 13 101 12 [2,1,0,8,9,0,5,7,0,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155688 : Forces 13 101 11 [2,1,0,8,9,0,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step237557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237558⟩, True.intro⟩, True.intro⟩, step237559⟩, True.intro⟩, True.intro⟩, step237560⟩, step237561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92515 : Forces 13 101 10 [2,1,0,8,9,0,5,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155688
  decide +kernel

theorem step237562 : Forces 13 101 12 [2,1,0,8,0,9,5,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237563 : Forces 13 101 12 [2,1,11,8,0,9,5,7,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step395862 : Forces 13 101 14 [2,1,0,8,11,9,5,7,0,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step395863 : Forces 13 101 14 [2,1,13,8,11,9,5,7,0,0,6,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step395864 : Forces 13 101 14 [2,1,0,8,11,9,5,7,13,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step395865 : Forces 13 101 14 [2,1,0,8,11,9,5,7,0,13,6,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step332997 : Forces 13 101 13 [2,1,0,8,11,9,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step395862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395864⟩, step395865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237564 : Forces 13 101 12 [2,1,0,8,11,9,5,7,0,0,6,4] [] Required := by
  refine advance 6 8 ?_ step332997
  decide +kernel

theorem step395866 : Forces 13 101 14 [2,1,0,8,0,9,5,7,11,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step395867 : Forces 13 101 14 [2,1,13,8,0,9,5,7,11,0,6,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step395868 : Forces 13 101 14 [2,1,0,8,13,9,5,7,11,0,6,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step395869 : Forces 13 101 14 [2,1,0,8,0,9,5,7,11,13,6,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step332998 : Forces 13 101 13 [2,1,0,8,0,9,5,7,11,0,6,4] [] Required := by
  refine splitGap ?_ step395866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395867⟩, True.intro⟩, step395868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237565 : Forces 13 101 12 [2,1,0,8,0,9,5,7,11,0,6,4] [] Required := by
  refine advance 6 8 ?_ step332998
  decide +kernel

theorem step237566 : Forces 13 101 12 [2,1,0,8,0,9,5,7,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step155689 : Forces 13 101 11 [2,1,0,8,0,9,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step237562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237563⟩, True.intro⟩, step237564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237565⟩, step237566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92516 : Forces 13 101 10 [2,1,0,8,0,9,5,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155689
  decide +kernel

theorem step92517 : Forces 13 101 10 [2,1,0,8,0,0,5,7,9,0,6,4] [] Required := by
  refine priced 10002 [(159,p 0x19314918a40b51c9a239482c518828c2),(635,p 0x19314916a40a51c9a239482c518828c2),(317,p 0xc96a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step237567 : Forces 13 101 12 [2,1,0,8,0,0,5,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step237568 : Forces 13 101 12 [2,1,11,8,0,0,5,7,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step237569 : Forces 13 101 12 [2,1,0,8,11,0,5,7,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step395870 : Forces 13 101 14 [2,1,0,8,0,11,5,7,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395871 : Forces 13 101 14 [2,1,13,8,0,11,5,7,0,9,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step429038 : Forces 13 101 15 [2,1,0,8,13,11,5,7,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429039 : Forces 13 101 15 [2,1,14,8,13,11,5,7,0,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429040 : Forces 13 101 15 [2,1,0,8,13,11,5,7,14,9,6,4] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step395872 : Forces 13 101 14 [2,1,0,8,13,11,5,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step429038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395873 : Forces 13 101 14 [2,1,0,8,0,11,5,7,13,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step332999 : Forces 13 101 13 [2,1,0,8,0,11,5,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step395870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395871⟩, True.intro⟩, step395872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237570 : Forces 13 101 12 [2,1,0,8,0,11,5,7,0,9,6,4] [] Required := by
  refine advance 6 8 ?_ step332999
  decide +kernel

theorem step237571 : Forces 13 101 12 [2,1,0,8,0,0,5,7,11,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step155690 : Forces 13 101 11 [2,1,0,8,0,0,5,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step237567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237568⟩, True.intro⟩, step237569⟩, step237570⟩, True.intro⟩, True.intro⟩, step237571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92518 : Forces 13 101 10 [2,1,0,8,0,0,5,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155690
  decide +kernel

theorem step44880 : Forces 13 101 9 [2,1,0,8,0,0,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step92513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92514⟩, True.intro⟩, step92515⟩, step92516⟩, True.intro⟩, True.intro⟩, step92517⟩, step92518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92519 : Forces 13 101 10 [2,1,0,0,8,0,5,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92520 : Forces 13 101 10 [2,1,9,0,8,0,5,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237572 : Forces 13 101 12 [2,1,0,9,8,0,5,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step237573 : Forces 13 101 12 [2,1,11,9,8,0,5,7,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step237574 : Forces 13 101 12 [2,1,0,9,8,11,5,7,0,0,6,4] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c4a4c2c518828c2),(278,p 0x195ca4a04a4e2c518828c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step237575 : Forces 13 101 12 [2,1,0,9,8,0,5,7,11,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step237576 : Forces 13 101 12 [2,1,0,9,8,0,5,7,0,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155691 : Forces 13 101 11 [2,1,0,9,8,0,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step237572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237573⟩, True.intro⟩, True.intro⟩, step237574⟩, True.intro⟩, True.intro⟩, step237575⟩, step237576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92521 : Forces 13 101 10 [2,1,0,9,8,0,5,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155691
  decide +kernel

theorem step92522 : Forces 13 101 10 [2,1,0,0,8,9,5,7,0,0,6,4] [] Required := by
  refine priced 9997 [(133,p 0x1964c4a0624e29261292913c718838c2),(267,p 0x1964c4a0624e292612929134618830c2),(133,p 0x1964c4a05a4e292612929134618830c2),(1067,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92523 : Forces 13 101 10 [2,1,0,0,8,0,5,7,9,0,6,4] [] Required := by
  refine priced 9999 [(635,p 0x19314918a40b51c992628f2c518828c2),(317,p 0x19314916a40a51c990628f2c518828c2),(159,p 0xa52878c62891c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step237577 : Forces 13 101 12 [2,1,0,0,8,0,5,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step237578 : Forces 13 101 12 [2,1,11,0,8,0,5,7,0,9,6,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step237579 : Forces 13 101 12 [2,1,0,11,8,0,5,7,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step237580 : Forces 13 101 12 [2,1,0,0,8,11,5,7,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step237581 : Forces 13 101 12 [2,1,0,0,8,0,5,7,11,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step155692 : Forces 13 101 11 [2,1,0,0,8,0,5,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step237577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237578⟩, step237579⟩, True.intro⟩, step237580⟩, True.intro⟩, True.intro⟩, step237581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92524 : Forces 13 101 10 [2,1,0,0,8,0,5,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155692
  decide +kernel

theorem step44881 : Forces 13 101 9 [2,1,0,0,8,0,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step92519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92520⟩, step92521⟩, True.intro⟩, step92522⟩, True.intro⟩, True.intro⟩, step92523⟩, step92524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92525 : Forces 13 101 10 [2,1,0,0,0,8,5,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step92526 : Forces 13 101 10 [2,1,9,0,0,8,5,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237582 : Forces 13 101 12 [2,1,0,9,0,8,5,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237583 : Forces 13 101 12 [2,1,11,9,0,8,5,7,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step237584 : Forces 13 101 12 [2,1,0,9,11,8,5,7,0,0,6,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step237585 : Forces 13 101 12 [2,1,0,9,0,8,5,7,11,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x325a92294822394824418820c2),(834,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step429041 : Forces 13 101 15 [2,1,0,9,0,8,5,7,0,11,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step429042 : Forces 13 101 15 [2,1,14,9,0,8,5,7,0,11,6,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step443237 : Forces 13 101 16 [2,1,0,9,14,8,5,7,0,11,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443238 : Forces 13 101 16 [2,1,15,9,14,8,5,7,0,11,6,4] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step443239 : Forces 13 101 16 [2,1,0,9,14,8,5,7,15,11,6,4] [] Required := by
  refine collision 3 7 8 12 36 ?_
  decide +kernel

theorem step429043 : Forces 13 101 15 [2,1,0,9,14,8,5,7,0,11,6,4] [] Required := by
  refine splitGap ?_ step443237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429044 : Forces 13 101 15 [2,1,0,9,0,8,5,7,14,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step395874 : Forces 13 101 14 [2,1,0,9,0,8,5,7,0,11,6,4] [] Required := by
  refine splitGap ?_ step429041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429042⟩, True.intro⟩, step429043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333000 : Forces 13 101 13 [2,1,0,9,0,8,5,7,0,11,6,4] [] Required := by
  refine advance 5 7 ?_ step395874
  decide +kernel

theorem step237586 : Forces 13 101 12 [2,1,0,9,0,8,5,7,0,11,6,4] [] Required := by
  refine advance 6 8 ?_ step333000
  decide +kernel

theorem step155693 : Forces 13 101 11 [2,1,0,9,0,8,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step237582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237583⟩, True.intro⟩, step237584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237585⟩, step237586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92527 : Forces 13 101 10 [2,1,0,9,0,8,5,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155693
  decide +kernel

theorem step92528 : Forces 13 101 10 [2,1,0,0,9,8,5,7,0,0,6,4] [] Required := by
  refine priced 9997 [(133,p 0x1964c4a0624e29261292913c718838c2),(267,p 0x1964c4a0624e292612929134618830c2),(133,p 0x1964c4a05a4e292612929134618830c2),(1067,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92529 : Forces 13 101 10 [2,1,0,0,0,8,5,7,9,0,6,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92530 : Forces 13 101 10 [2,1,0,0,0,8,5,7,0,9,6,4] [] Required := by
  refine priced 10001 [(1667,p 0x2a4a503491c318818c2),(1666,p 0x4a523491c318818c2),(3334,p 0x2529162108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step44882 : Forces 13 101 9 [2,1,0,0,0,8,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step92525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92526⟩, step92527⟩, step92528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92529⟩, step92530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44883 : Forces 13 101 9 [2,1,0,0,0,0,5,7,8,0,6,4] [] Required := by
  refine priced 9999 [(500,p 0x326292314816a3934cf2c518828c2),(333,p 0x326292314816a39344f2c518828c2),(167,p 0xc96a4933cb24418820c2),(500,p 0xf2c91c318818c2),(333,p 0x2108)] ?_
  decide +kernel

theorem step92531 : Forces 13 101 10 [2,1,0,0,0,0,5,7,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step92532 : Forces 13 101 10 [2,1,9,0,0,0,5,7,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237587 : Forces 13 101 12 [2,1,0,9,0,0,5,7,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step237588 : Forces 13 101 12 [2,1,11,9,0,0,5,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step395875 : Forces 13 101 14 [2,1,0,9,11,0,5,7,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step395876 : Forces 13 101 14 [2,1,13,9,11,0,5,7,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395877 : Forces 13 101 14 [2,1,0,9,11,13,5,7,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step395878 : Forces 13 101 14 [2,1,0,9,11,0,5,7,13,8,6,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step333001 : Forces 13 101 13 [2,1,0,9,11,0,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step395875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395876⟩, True.intro⟩, True.intro⟩, step395877⟩, True.intro⟩, True.intro⟩, step395878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237589 : Forces 13 101 12 [2,1,0,9,11,0,5,7,0,8,6,4] [] Required := by
  refine advance 6 8 ?_ step333001
  decide +kernel

theorem step395879 : Forces 13 101 14 [2,1,0,9,0,11,5,7,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395880 : Forces 13 101 14 [2,1,13,9,0,11,5,7,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step443240 : Forces 13 101 16 [2,1,0,9,13,11,5,7,0,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443241 : Forces 13 101 16 [2,1,15,9,13,11,5,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step443242 : Forces 13 101 16 [2,1,0,9,13,11,5,7,15,8,6,4] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step429045 : Forces 13 101 15 [2,1,0,9,13,11,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step443240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395881 : Forces 13 101 14 [2,1,0,9,13,11,5,7,0,8,6,4] [] Required := by
  refine advance 9 11 ?_ step429045
  decide +kernel

theorem step395882 : Forces 13 101 14 [2,1,0,9,0,11,5,7,13,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step333002 : Forces 13 101 13 [2,1,0,9,0,11,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step395879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395880⟩, True.intro⟩, step395881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237590 : Forces 13 101 12 [2,1,0,9,0,11,5,7,0,8,6,4] [] Required := by
  refine advance 6 8 ?_ step333002
  decide +kernel

theorem step237591 : Forces 13 101 12 [2,1,0,9,0,0,5,7,11,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step155694 : Forces 13 101 11 [2,1,0,9,0,0,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step237587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237588⟩, True.intro⟩, step237589⟩, step237590⟩, True.intro⟩, True.intro⟩, step237591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92533 : Forces 13 101 10 [2,1,0,9,0,0,5,7,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155694
  decide +kernel

theorem step237592 : Forces 13 101 12 [2,1,0,0,9,0,5,7,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step237593 : Forces 13 101 12 [2,1,11,0,9,0,5,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step395883 : Forces 13 101 14 [2,1,0,11,9,0,5,7,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step395884 : Forces 13 101 14 [2,1,13,11,9,0,5,7,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395885 : Forces 13 101 14 [2,1,0,11,9,13,5,7,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step395886 : Forces 13 101 14 [2,1,0,11,9,0,5,7,13,8,6,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step333003 : Forces 13 101 13 [2,1,0,11,9,0,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step395883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395884⟩, True.intro⟩, True.intro⟩, step395885⟩, True.intro⟩, True.intro⟩, step395886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237594 : Forces 13 101 12 [2,1,0,11,9,0,5,7,0,8,6,4] [] Required := by
  refine advance 6 8 ?_ step333003
  decide +kernel

theorem step237595 : Forces 13 101 12 [2,1,0,0,9,11,5,7,0,8,6,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step237596 : Forces 13 101 12 [2,1,0,0,9,0,5,7,11,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step155695 : Forces 13 101 11 [2,1,0,0,9,0,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step237592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237593⟩, step237594⟩, True.intro⟩, step237595⟩, True.intro⟩, True.intro⟩, step237596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92534 : Forces 13 101 10 [2,1,0,0,9,0,5,7,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155695
  decide +kernel

theorem step92535 : Forces 13 101 10 [2,1,0,0,0,9,5,7,0,8,6,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step92536 : Forces 13 101 10 [2,1,0,0,0,0,5,7,9,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step44884 : Forces 13 101 9 [2,1,0,0,0,0,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step92531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92532⟩, step92533⟩, step92534⟩, step92535⟩, True.intro⟩, True.intro⟩, step92536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19901 : Forces 13 101 8 [2,1,0,0,0,0,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step44878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44879⟩, step44880⟩, step44881⟩, step44882⟩, True.intro⟩, True.intro⟩, step44883⟩, step44884⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
