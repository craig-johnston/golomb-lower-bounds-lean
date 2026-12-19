import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96969 : Forces 13 101 10 [3,1,0,0,0,6,0,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step96970 : Forces 13 101 10 [3,1,9,0,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5111ce7162108)] ?_
  decide +kernel

theorem step162318 : Forces 13 101 11 [3,1,0,9,0,6,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162319 : Forces 13 101 11 [3,1,10,9,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step248023 : Forces 13 101 12 [3,1,0,9,10,6,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step248024 : Forces 13 101 12 [3,1,11,9,10,6,0,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step344735 : Forces 13 101 13 [3,1,0,9,10,6,11,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344736 : Forces 13 101 13 [3,1,12,9,10,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step401876 : Forces 13 101 14 [3,1,0,9,10,6,11,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401877 : Forces 13 101 14 [3,1,13,9,10,6,11,12,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step401878 : Forces 13 101 14 [3,1,0,9,10,6,11,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step344737 : Forces 13 101 13 [3,1,0,9,10,6,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step401876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344738 : Forces 13 101 13 [3,1,0,9,10,6,11,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248025 : Forces 13 101 12 [3,1,0,9,10,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step344735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344737⟩, True.intro⟩, step344738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248026 : Forces 13 101 12 [3,1,0,9,10,6,0,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step248027 : Forces 13 101 12 [3,1,0,9,10,6,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162320 : Forces 13 101 11 [3,1,0,9,10,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step248023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248025⟩, step248026⟩, True.intro⟩, step248027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248028 : Forces 13 101 12 [3,1,0,9,0,6,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step401879 : Forces 13 101 14 [3,1,11,9,0,6,10,0,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step431195 : Forces 13 101 15 [3,1,11,9,13,6,10,0,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431196 : Forces 13 101 15 [3,1,11,9,13,6,10,14,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step431197 : Forces 13 101 15 [3,1,11,9,13,6,10,0,8,14,5,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step401880 : Forces 13 101 14 [3,1,11,9,13,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step431195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431196⟩, True.intro⟩, step431197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401881 : Forces 13 101 14 [3,1,11,9,0,6,10,13,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step401882 : Forces 13 101 14 [3,1,11,9,0,6,10,0,8,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step344739 : Forces 13 101 13 [3,1,11,9,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step401879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401880⟩, True.intro⟩, True.intro⟩, step401881⟩, True.intro⟩, step401882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248029 : Forces 13 101 12 [3,1,11,9,0,6,10,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344739
  decide +kernel

theorem step344740 : Forces 13 101 13 [3,1,0,9,11,6,10,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344741 : Forces 13 101 13 [3,1,12,9,11,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step344742 : Forces 13 101 13 [3,1,0,9,11,6,10,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step344743 : Forces 13 101 13 [3,1,0,9,11,6,10,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step248030 : Forces 13 101 12 [3,1,0,9,11,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step344740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344742⟩, True.intro⟩, step344743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344744 : Forces 13 101 13 [3,1,0,9,0,6,10,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344745 : Forces 13 101 13 [3,1,12,9,0,6,10,11,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step344746 : Forces 13 101 13 [3,1,0,9,12,6,10,11,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step344747 : Forces 13 101 13 [3,1,0,9,0,6,10,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step248031 : Forces 13 101 12 [3,1,0,9,0,6,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step344744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344745⟩, True.intro⟩, step344746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248032 : Forces 13 101 12 [3,1,0,9,0,6,10,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162321 : Forces 13 101 11 [3,1,0,9,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step248028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248029⟩, True.intro⟩, step248030⟩, True.intro⟩, True.intro⟩, step248031⟩, True.intro⟩, step248032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248033 : Forces 13 101 12 [3,1,0,9,0,6,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step401883 : Forces 13 101 14 [3,1,11,9,0,6,0,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step431198 : Forces 13 101 15 [3,1,11,9,13,6,0,10,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431199 : Forces 13 101 15 [3,1,11,9,13,6,14,10,8,0,5,2] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step431200 : Forces 13 101 15 [3,1,11,9,13,6,0,10,8,14,5,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step401884 : Forces 13 101 14 [3,1,11,9,13,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step431198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431199⟩, True.intro⟩, True.intro⟩, step431200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431201 : Forces 13 101 15 [3,1,11,9,0,6,13,10,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step431202 : Forces 13 101 15 [3,1,11,9,14,6,13,10,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step431203 : Forces 13 101 15 [3,1,11,9,0,6,13,10,8,14,5,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step401885 : Forces 13 101 14 [3,1,11,9,0,6,13,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step431201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401886 : Forces 13 101 14 [3,1,11,9,0,6,0,10,8,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step344748 : Forces 13 101 13 [3,1,11,9,0,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step401883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401884⟩, True.intro⟩, step401885⟩, True.intro⟩, True.intro⟩, step401886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248034 : Forces 13 101 12 [3,1,11,9,0,6,0,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344748
  decide +kernel

theorem step344749 : Forces 13 101 13 [3,1,0,9,11,6,0,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344750 : Forces 13 101 13 [3,1,12,9,11,6,0,10,8,0,5,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step344751 : Forces 13 101 13 [3,1,0,9,11,6,12,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step344752 : Forces 13 101 13 [3,1,0,9,11,6,0,10,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step248035 : Forces 13 101 12 [3,1,0,9,11,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step344749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344751⟩, True.intro⟩, True.intro⟩, step344752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344753 : Forces 13 101 13 [3,1,0,9,0,6,11,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344754 : Forces 13 101 13 [3,1,12,9,0,6,11,10,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step344755 : Forces 13 101 13 [3,1,0,9,12,6,11,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step344756 : Forces 13 101 13 [3,1,0,9,0,6,11,10,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step248036 : Forces 13 101 12 [3,1,0,9,0,6,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step344753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344754⟩, True.intro⟩, step344755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248037 : Forces 13 101 12 [3,1,0,9,0,6,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162322 : Forces 13 101 11 [3,1,0,9,0,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step248033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248034⟩, True.intro⟩, step248035⟩, True.intro⟩, step248036⟩, True.intro⟩, True.intro⟩, step248037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248038 : Forces 13 101 12 [3,1,0,9,0,6,0,0,8,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248039 : Forces 13 101 12 [3,1,11,9,0,6,0,0,8,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step248040 : Forces 13 101 12 [3,1,0,9,11,6,0,0,8,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step248041 : Forces 13 101 12 [3,1,0,9,0,6,11,0,8,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step344757 : Forces 13 101 13 [3,1,0,9,0,6,0,11,8,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step344758 : Forces 13 101 13 [3,1,12,9,0,6,0,11,8,10,5,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step344759 : Forces 13 101 13 [3,1,0,9,12,6,0,11,8,10,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step344760 : Forces 13 101 13 [3,1,0,9,0,6,12,11,8,10,5,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step248042 : Forces 13 101 12 [3,1,0,9,0,6,0,11,8,10,5,2] [] Required := by
  refine splitGap ?_ step344757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344758⟩, True.intro⟩, step344759⟩, True.intro⟩, step344760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162323 : Forces 13 101 11 [3,1,0,9,0,6,0,0,8,10,5,2] [] Required := by
  refine splitGap ?_ step248038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248039⟩, True.intro⟩, step248040⟩, True.intro⟩, step248041⟩, step248042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96971 : Forces 13 101 10 [3,1,0,9,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step162318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162319⟩, True.intro⟩, step162320⟩, True.intro⟩, step162321⟩, step162322⟩, True.intro⟩, step162323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162324 : Forces 13 101 11 [3,1,0,0,9,6,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step162325 : Forces 13 101 11 [3,1,10,0,9,6,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step248043 : Forces 13 101 12 [3,1,0,10,9,6,0,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step248044 : Forces 13 101 12 [3,1,11,10,9,6,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step344761 : Forces 13 101 13 [3,1,0,10,9,6,11,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344762 : Forces 13 101 13 [3,1,12,10,9,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step401887 : Forces 13 101 14 [3,1,0,10,9,6,11,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401888 : Forces 13 101 14 [3,1,13,10,9,6,11,12,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step401889 : Forces 13 101 14 [3,1,0,10,9,6,11,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step344763 : Forces 13 101 13 [3,1,0,10,9,6,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step401887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344764 : Forces 13 101 13 [3,1,0,10,9,6,11,0,8,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step248045 : Forces 13 101 12 [3,1,0,10,9,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step344761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344763⟩, True.intro⟩, step344764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248046 : Forces 13 101 12 [3,1,0,10,9,6,0,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step248047 : Forces 13 101 12 [3,1,0,10,9,6,0,0,8,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step162326 : Forces 13 101 11 [3,1,0,10,9,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step248043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248045⟩, step248046⟩, True.intro⟩, step248047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248048 : Forces 13 101 12 [3,1,0,0,9,6,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step248049 : Forces 13 101 12 [3,1,11,0,9,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step344765 : Forces 13 101 13 [3,1,0,11,9,6,10,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344766 : Forces 13 101 13 [3,1,12,11,9,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step344767 : Forces 13 101 13 [3,1,0,11,9,6,10,12,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step344768 : Forces 13 101 13 [3,1,0,11,9,6,10,0,8,12,5,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step248050 : Forces 13 101 12 [3,1,0,11,9,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step344765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344767⟩, True.intro⟩, step344768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344769 : Forces 13 101 13 [3,1,0,0,9,6,10,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344770 : Forces 13 101 13 [3,1,12,0,9,6,10,11,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step344771 : Forces 13 101 13 [3,1,0,12,9,6,10,11,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step344772 : Forces 13 101 13 [3,1,0,0,9,6,10,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step248051 : Forces 13 101 12 [3,1,0,0,9,6,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step344769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344770⟩, step344771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248052 : Forces 13 101 12 [3,1,0,0,9,6,10,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162327 : Forces 13 101 11 [3,1,0,0,9,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step248048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248049⟩, step248050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248051⟩, True.intro⟩, step248052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248053 : Forces 13 101 12 [3,1,0,0,9,6,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step248054 : Forces 13 101 12 [3,1,11,0,9,6,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step344773 : Forces 13 101 13 [3,1,0,11,9,6,0,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344774 : Forces 13 101 13 [3,1,12,11,9,6,0,10,8,0,5,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step344775 : Forces 13 101 13 [3,1,0,11,9,6,12,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step344776 : Forces 13 101 13 [3,1,0,11,9,6,0,10,8,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step248055 : Forces 13 101 12 [3,1,0,11,9,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step344773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344775⟩, True.intro⟩, True.intro⟩, step344776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344777 : Forces 13 101 13 [3,1,0,0,9,6,11,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431204 : Forces 13 101 15 [3,1,12,0,9,6,11,10,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431205 : Forces 13 101 15 [3,1,12,14,9,6,11,10,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step431206 : Forces 13 101 15 [3,1,12,0,9,6,11,10,8,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step401890 : Forces 13 101 14 [3,1,12,0,9,6,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step431204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344778 : Forces 13 101 13 [3,1,12,0,9,6,11,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step401890
  decide +kernel

theorem step344779 : Forces 13 101 13 [3,1,0,12,9,6,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step344780 : Forces 13 101 13 [3,1,0,0,9,6,11,10,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step248056 : Forces 13 101 12 [3,1,0,0,9,6,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step344777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344778⟩, step344779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248057 : Forces 13 101 12 [3,1,0,0,9,6,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162328 : Forces 13 101 11 [3,1,0,0,9,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step248053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248054⟩, step248055⟩, True.intro⟩, True.intro⟩, step248056⟩, True.intro⟩, True.intro⟩, step248057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162329 : Forces 13 101 11 [3,1,0,0,9,6,0,0,8,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step96972 : Forces 13 101 10 [3,1,0,0,9,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step162324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162325⟩, step162326⟩, True.intro⟩, True.intro⟩, step162327⟩, step162328⟩, True.intro⟩, step162329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162330 : Forces 13 101 11 [3,1,0,0,0,6,9,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step162331 : Forces 13 101 11 [3,1,10,0,0,6,9,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step248058 : Forces 13 101 12 [3,1,0,10,0,6,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step248059 : Forces 13 101 12 [3,1,11,10,0,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step344781 : Forces 13 101 13 [3,1,0,10,11,6,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344782 : Forces 13 101 13 [3,1,12,10,11,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step344783 : Forces 13 101 13 [3,1,0,10,11,6,9,12,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step344784 : Forces 13 101 13 [3,1,0,10,11,6,9,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step248060 : Forces 13 101 12 [3,1,0,10,11,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step344781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344783⟩, True.intro⟩, step344784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344785 : Forces 13 101 13 [3,1,0,10,0,6,9,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344786 : Forces 13 101 13 [3,1,12,10,0,6,9,11,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step344787 : Forces 13 101 13 [3,1,0,10,12,6,9,11,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344788 : Forces 13 101 13 [3,1,0,10,0,6,9,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step248061 : Forces 13 101 12 [3,1,0,10,0,6,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step344785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344786⟩, True.intro⟩, step344787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344789 : Forces 13 101 13 [3,1,0,10,0,6,9,0,8,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step344790 : Forces 13 101 13 [3,1,12,10,0,6,9,0,8,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step344791 : Forces 13 101 13 [3,1,0,10,12,6,9,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step401891 : Forces 13 101 14 [3,1,0,10,0,6,9,12,8,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step401892 : Forces 13 101 14 [3,1,13,10,0,6,9,12,8,11,5,2] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step401893 : Forces 13 101 14 [3,1,0,10,13,6,9,12,8,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step344792 : Forces 13 101 13 [3,1,0,10,0,6,9,12,8,11,5,2] [] Required := by
  refine splitGap ?_ step401891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401892⟩, True.intro⟩, step401893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248062 : Forces 13 101 12 [3,1,0,10,0,6,9,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step344789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344790⟩, True.intro⟩, step344791⟩, True.intro⟩, True.intro⟩, step344792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162332 : Forces 13 101 11 [3,1,0,10,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step248058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248059⟩, True.intro⟩, step248060⟩, True.intro⟩, True.intro⟩, step248061⟩, True.intro⟩, step248062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248063 : Forces 13 101 12 [3,1,0,0,10,6,9,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step248064 : Forces 13 101 12 [3,1,11,0,10,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step344793 : Forces 13 101 13 [3,1,0,11,10,6,9,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step344794 : Forces 13 101 13 [3,1,12,11,10,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step344795 : Forces 13 101 13 [3,1,0,11,10,6,9,12,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step344796 : Forces 13 101 13 [3,1,0,11,10,6,9,0,8,12,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step248065 : Forces 13 101 12 [3,1,0,11,10,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step344793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344795⟩, True.intro⟩, step344796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344797 : Forces 13 101 13 [3,1,0,0,10,6,9,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344798 : Forces 13 101 13 [3,1,12,0,10,6,9,11,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step344799 : Forces 13 101 13 [3,1,0,12,10,6,9,11,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step344800 : Forces 13 101 13 [3,1,0,0,10,6,9,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step248066 : Forces 13 101 12 [3,1,0,0,10,6,9,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step344797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344798⟩, step344799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248067 : Forces 13 101 12 [3,1,0,0,10,6,9,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162333 : Forces 13 101 11 [3,1,0,0,10,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step248063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248064⟩, step248065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248066⟩, True.intro⟩, step248067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248068 : Forces 13 101 12 [3,1,0,0,0,6,9,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step248069 : Forces 13 101 12 [3,1,11,0,0,6,9,10,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step344801 : Forces 13 101 13 [3,1,0,11,0,6,9,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344802 : Forces 13 101 13 [3,1,12,11,0,6,9,10,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step344803 : Forces 13 101 13 [3,1,0,11,12,6,9,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step344804 : Forces 13 101 13 [3,1,0,11,0,6,9,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step248070 : Forces 13 101 12 [3,1,0,11,0,6,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step344801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344802⟩, True.intro⟩, step344803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344805 : Forces 13 101 13 [3,1,0,0,11,6,9,10,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step344806 : Forces 13 101 13 [3,1,12,0,11,6,9,10,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step401894 : Forces 13 101 14 [3,1,0,12,11,6,9,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401895 : Forces 13 101 14 [3,1,13,12,11,6,9,10,8,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step401896 : Forces 13 101 14 [3,1,0,12,11,6,9,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step344807 : Forces 13 101 13 [3,1,0,12,11,6,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step401894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344808 : Forces 13 101 13 [3,1,0,0,11,6,9,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step248071 : Forces 13 101 12 [3,1,0,0,11,6,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step344805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344806⟩, step344807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248072 : Forces 13 101 12 [3,1,0,0,0,6,9,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step162334 : Forces 13 101 11 [3,1,0,0,0,6,9,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step248068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248069⟩, step248070⟩, step248071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162335 : Forces 13 101 11 [3,1,0,0,0,6,9,0,8,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step96973 : Forces 13 101 10 [3,1,0,0,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step162330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162331⟩, step162332⟩, step162333⟩, True.intro⟩, True.intro⟩, step162334⟩, True.intro⟩, step162335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162336 : Forces 13 101 11 [3,1,0,0,0,6,0,9,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step344809 : Forces 13 101 13 [3,1,10,0,0,6,0,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step401897 : Forces 13 101 14 [3,1,10,12,0,6,0,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step444084 : Forces 13 101 16 [3,1,10,12,13,6,0,9,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step449096 : Forces 13 101 17 [3,1,10,12,13,6,15,9,8,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449097 : Forces 13 101 17 [3,1,10,12,13,6,15,9,8,16,5,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step444085 : Forces 13 101 16 [3,1,10,12,13,6,15,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step449096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444086 : Forces 13 101 16 [3,1,10,12,13,6,0,9,8,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step431207 : Forces 13 101 15 [3,1,10,12,13,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step444084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444085⟩, True.intro⟩, True.intro⟩, step444086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401898 : Forces 13 101 14 [3,1,10,12,13,6,0,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431207
  decide +kernel

theorem step401899 : Forces 13 101 14 [3,1,10,12,0,6,13,9,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step401900 : Forces 13 101 14 [3,1,10,12,0,6,0,9,8,13,5,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step344810 : Forces 13 101 13 [3,1,10,12,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step401897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401898⟩, True.intro⟩, step401899⟩, True.intro⟩, True.intro⟩, step401900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401901 : Forces 13 101 14 [3,1,10,0,12,6,0,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step444087 : Forces 13 101 16 [3,1,10,13,12,6,0,9,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444088 : Forces 13 101 16 [3,1,10,13,12,6,15,9,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step444089 : Forces 13 101 16 [3,1,10,13,12,6,0,9,8,15,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step431208 : Forces 13 101 15 [3,1,10,13,12,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step444087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444088⟩, True.intro⟩, True.intro⟩, step444089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401902 : Forces 13 101 14 [3,1,10,13,12,6,0,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431208
  decide +kernel

theorem step444090 : Forces 13 101 16 [3,1,10,0,12,6,13,9,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449098 : Forces 13 101 17 [3,1,10,15,12,6,13,9,8,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449099 : Forces 13 101 17 [3,1,10,15,12,6,13,9,8,16,5,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step444091 : Forces 13 101 16 [3,1,10,15,12,6,13,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step449098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444092 : Forces 13 101 16 [3,1,10,0,12,6,13,9,8,15,5,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step431209 : Forces 13 101 15 [3,1,10,0,12,6,13,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step444090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401903 : Forces 13 101 14 [3,1,10,0,12,6,13,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431209
  decide +kernel

theorem step401904 : Forces 13 101 14 [3,1,10,0,12,6,0,9,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step344811 : Forces 13 101 13 [3,1,10,0,12,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step401901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401902⟩, True.intro⟩, True.intro⟩, step401903⟩, True.intro⟩, True.intro⟩, step401904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401905 : Forces 13 101 14 [3,1,10,0,0,6,12,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step401906 : Forces 13 101 14 [3,1,10,13,0,6,12,9,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step444093 : Forces 13 101 16 [3,1,10,0,13,6,12,9,8,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444094 : Forces 13 101 16 [3,1,10,15,13,6,12,9,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step449100 : Forces 13 101 17 [3,1,10,0,13,6,12,9,8,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449101 : Forces 13 101 17 [3,1,10,16,13,6,12,9,8,15,5,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step444095 : Forces 13 101 16 [3,1,10,0,13,6,12,9,8,15,5,2] [] Required := by
  refine splitGap ?_ step449100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431210 : Forces 13 101 15 [3,1,10,0,13,6,12,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step444093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401907 : Forces 13 101 14 [3,1,10,0,13,6,12,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431210
  decide +kernel

theorem step401908 : Forces 13 101 14 [3,1,10,0,0,6,12,9,8,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step344812 : Forces 13 101 13 [3,1,10,0,0,6,12,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step401905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401906⟩, step401907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344813 : Forces 13 101 13 [3,1,10,0,0,6,0,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248073 : Forces 13 101 12 [3,1,10,0,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step344809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step344810⟩, step344811⟩, True.intro⟩, step344812⟩, True.intro⟩, True.intro⟩, step344813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162337 : Forces 13 101 11 [3,1,10,0,0,6,0,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step248073
  decide +kernel

theorem step248074 : Forces 13 101 12 [3,1,0,10,0,6,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step401909 : Forces 13 101 14 [3,1,11,10,0,6,0,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step431211 : Forces 13 101 15 [3,1,11,10,13,6,0,9,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431212 : Forces 13 101 15 [3,1,11,10,13,6,14,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step431213 : Forces 13 101 15 [3,1,11,10,13,6,0,9,8,14,5,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step401910 : Forces 13 101 14 [3,1,11,10,13,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step431211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431212⟩, True.intro⟩, True.intro⟩, step431213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401911 : Forces 13 101 14 [3,1,11,10,0,6,13,9,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step401912 : Forces 13 101 14 [3,1,11,10,0,6,0,9,8,13,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step344814 : Forces 13 101 13 [3,1,11,10,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step401909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401910⟩, True.intro⟩, step401911⟩, True.intro⟩, True.intro⟩, step401912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248075 : Forces 13 101 12 [3,1,11,10,0,6,0,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344814
  decide +kernel

theorem step248076 : Forces 13 101 12 [3,1,0,10,11,6,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step248077 : Forces 13 101 12 [3,1,0,10,0,6,11,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step248078 : Forces 13 101 12 [3,1,0,10,0,6,0,9,8,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162338 : Forces 13 101 11 [3,1,0,10,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step248074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248075⟩, True.intro⟩, step248076⟩, True.intro⟩, step248077⟩, True.intro⟩, True.intro⟩, step248078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248079 : Forces 13 101 12 [3,1,0,0,10,6,0,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step401913 : Forces 13 101 14 [3,1,11,0,10,6,0,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step431214 : Forces 13 101 15 [3,1,11,13,10,6,0,9,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431215 : Forces 13 101 15 [3,1,11,13,10,6,14,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step431216 : Forces 13 101 15 [3,1,11,13,10,6,0,9,8,14,5,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step401914 : Forces 13 101 14 [3,1,11,13,10,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step431214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431215⟩, True.intro⟩, True.intro⟩, step431216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431217 : Forces 13 101 15 [3,1,11,0,10,6,13,9,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431218 : Forces 13 101 15 [3,1,11,14,10,6,13,9,8,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step431219 : Forces 13 101 15 [3,1,11,0,10,6,13,9,8,14,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step401915 : Forces 13 101 14 [3,1,11,0,10,6,13,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step431217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step401916 : Forces 13 101 14 [3,1,11,0,10,6,0,9,8,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step344815 : Forces 13 101 13 [3,1,11,0,10,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step401913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401914⟩, True.intro⟩, True.intro⟩, step401915⟩, True.intro⟩, True.intro⟩, step401916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248080 : Forces 13 101 12 [3,1,11,0,10,6,0,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344815
  decide +kernel

theorem step344816 : Forces 13 101 13 [3,1,0,11,10,6,0,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step344817 : Forces 13 101 13 [3,1,12,11,10,6,0,9,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step344818 : Forces 13 101 13 [3,1,0,11,10,6,12,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step344819 : Forces 13 101 13 [3,1,0,11,10,6,0,9,8,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step248081 : Forces 13 101 12 [3,1,0,11,10,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step344816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344818⟩, True.intro⟩, True.intro⟩, step344819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248082 : Forces 13 101 12 [3,1,0,0,10,6,11,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step248083 : Forces 13 101 12 [3,1,0,0,10,6,0,9,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step162339 : Forces 13 101 11 [3,1,0,0,10,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step248079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248080⟩, step248081⟩, True.intro⟩, True.intro⟩, step248082⟩, True.intro⟩, True.intro⟩, step248083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248084 : Forces 13 101 12 [3,1,0,0,0,6,10,9,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step401917 : Forces 13 101 14 [3,1,11,0,0,6,10,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step401918 : Forces 13 101 14 [3,1,11,13,0,6,10,9,8,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step401919 : Forces 13 101 14 [3,1,11,0,13,6,10,9,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step401920 : Forces 13 101 14 [3,1,11,0,0,6,10,9,8,13,5,2] [] Required := by
  refine priced 2 [(2,p 0x162108)] ?_
  decide +kernel

theorem step344820 : Forces 13 101 13 [3,1,11,0,0,6,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step401917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step401918⟩, step401919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248085 : Forces 13 101 12 [3,1,11,0,0,6,10,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step344820
  decide +kernel

theorem step344821 : Forces 13 101 13 [3,1,0,11,0,6,10,9,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step344822 : Forces 13 101 13 [3,1,12,11,0,6,10,9,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step401921 : Forces 13 101 14 [3,1,0,11,12,6,10,9,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step401922 : Forces 13 101 14 [3,1,13,11,12,6,10,9,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step401923 : Forces 13 101 14 [3,1,0,11,12,6,10,9,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step344823 : Forces 13 101 13 [3,1,0,11,12,6,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step401921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step401922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step401923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step344824 : Forces 13 101 13 [3,1,0,11,0,6,10,9,8,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step248086 : Forces 13 101 12 [3,1,0,11,0,6,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step344821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step344822⟩, True.intro⟩, step344823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step344824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248087 : Forces 13 101 12 [3,1,0,0,11,6,10,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step248088 : Forces 13 101 12 [3,1,0,0,0,6,10,9,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step162340 : Forces 13 101 11 [3,1,0,0,0,6,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step248084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248085⟩, step248086⟩, step248087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162341 : Forces 13 101 11 [3,1,0,0,0,6,0,9,8,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step96974 : Forces 13 101 10 [3,1,0,0,0,6,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step162336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162337⟩, step162338⟩, step162339⟩, True.intro⟩, step162340⟩, True.intro⟩, True.intro⟩, step162341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162342 : Forces 13 101 11 [3,1,0,0,0,6,0,0,8,9,5,2] [10] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step162343 : Forces 13 101 11 [3,1,10,0,0,6,0,0,8,9,5,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step248089 : Forces 13 101 12 [3,1,0,10,0,6,0,0,8,9,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step248090 : Forces 13 101 12 [3,1,11,10,0,6,0,0,8,9,5,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step248091 : Forces 13 101 12 [3,1,0,10,11,6,0,0,8,9,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step248092 : Forces 13 101 12 [3,1,0,10,0,6,11,0,8,9,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step248093 : Forces 13 101 12 [3,1,0,10,0,6,0,11,8,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162344 : Forces 13 101 11 [3,1,0,10,0,6,0,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step248089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248090⟩, True.intro⟩, step248091⟩, True.intro⟩, step248092⟩, step248093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162345 : Forces 13 101 11 [3,1,0,0,10,6,0,0,8,9,5,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step162346 : Forces 13 101 11 [3,1,0,0,0,6,10,0,8,9,5,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step162347 : Forces 13 101 11 [3,1,0,0,0,6,0,10,8,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step96975 : Forces 13 101 10 [3,1,0,0,0,6,0,0,8,9,5,2] [] Required := by
  refine splitGap ?_ step162342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162343⟩, step162344⟩, step162345⟩, True.intro⟩, step162346⟩, step162347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47213 : Forces 13 101 9 [3,1,0,0,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step96969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96970⟩, step96971⟩, step96972⟩, True.intro⟩, step96973⟩, step96974⟩, True.intro⟩, step96975⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
