import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step95236 : Forces 13 101 10 [3,1,0,0,0,5,0,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step95237 : Forces 13 101 10 [3,1,9,0,0,5,0,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5111ce7162108)] ?_
  decide +kernel

theorem step159697 : Forces 13 101 11 [3,1,0,9,0,5,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159698 : Forces 13 101 11 [3,1,10,9,0,5,0,0,7,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step243912 : Forces 13 101 12 [3,1,0,9,10,5,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step243913 : Forces 13 101 12 [3,1,11,9,10,5,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step339743 : Forces 13 101 13 [3,1,0,9,10,5,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339744 : Forces 13 101 13 [3,1,12,9,10,5,11,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339745 : Forces 13 101 13 [3,1,0,9,10,5,11,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step339746 : Forces 13 101 13 [3,1,0,9,10,5,11,0,7,12,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step243914 : Forces 13 101 12 [3,1,0,9,10,5,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step339743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339745⟩, True.intro⟩, step339746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339747 : Forces 13 101 13 [3,1,0,9,10,5,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339748 : Forces 13 101 13 [3,1,12,9,10,5,0,11,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step398999 : Forces 13 101 14 [3,1,0,9,10,5,12,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399000 : Forces 13 101 14 [3,1,13,9,10,5,12,11,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step399001 : Forces 13 101 14 [3,1,0,9,10,5,12,11,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step339749 : Forces 13 101 13 [3,1,0,9,10,5,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step398999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339750 : Forces 13 101 13 [3,1,0,9,10,5,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243915 : Forces 13 101 12 [3,1,0,9,10,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step339747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339749⟩, True.intro⟩, True.intro⟩, step339750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243916 : Forces 13 101 12 [3,1,0,9,10,5,0,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step159699 : Forces 13 101 11 [3,1,0,9,10,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step243912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243914⟩, step243915⟩, True.intro⟩, step243916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243917 : Forces 13 101 12 [3,1,0,9,0,5,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step243918 : Forces 13 101 12 [3,1,11,9,0,5,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step339751 : Forces 13 101 13 [3,1,0,9,11,5,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339752 : Forces 13 101 13 [3,1,12,9,11,5,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step399002 : Forces 13 101 14 [3,1,0,9,11,5,10,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399003 : Forces 13 101 14 [3,1,13,9,11,5,10,12,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step399004 : Forces 13 101 14 [3,1,0,9,11,5,10,12,7,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step339753 : Forces 13 101 13 [3,1,0,9,11,5,10,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step399002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339754 : Forces 13 101 13 [3,1,0,9,11,5,10,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step243919 : Forces 13 101 12 [3,1,0,9,11,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step339751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339753⟩, True.intro⟩, step339754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339755 : Forces 13 101 13 [3,1,0,9,0,5,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339756 : Forces 13 101 13 [3,1,12,9,0,5,10,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step339757 : Forces 13 101 13 [3,1,0,9,12,5,10,11,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step339758 : Forces 13 101 13 [3,1,0,9,0,5,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243920 : Forces 13 101 12 [3,1,0,9,0,5,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step339755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339756⟩, True.intro⟩, step339757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339759 : Forces 13 101 13 [3,1,0,9,0,5,10,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step339760 : Forces 13 101 13 [3,1,12,9,0,5,10,0,7,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x44841c314a)] ?_
  decide +kernel

theorem step339761 : Forces 13 101 13 [3,1,0,9,12,5,10,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step339762 : Forces 13 101 13 [3,1,0,9,0,5,10,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step243921 : Forces 13 101 12 [3,1,0,9,0,5,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step339759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339760⟩, True.intro⟩, step339761⟩, True.intro⟩, True.intro⟩, step339762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159700 : Forces 13 101 11 [3,1,0,9,0,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step243917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243918⟩, True.intro⟩, step243919⟩, True.intro⟩, True.intro⟩, step243920⟩, True.intro⟩, step243921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243922 : Forces 13 101 12 [3,1,0,9,0,5,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step399005 : Forces 13 101 14 [3,1,11,9,0,5,0,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step399006 : Forces 13 101 14 [3,1,11,9,13,5,0,10,7,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step430223 : Forces 13 101 15 [3,1,11,9,0,5,13,10,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step430224 : Forces 13 101 15 [3,1,11,9,14,5,13,10,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step430225 : Forces 13 101 15 [3,1,11,9,0,5,13,10,7,14,6,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step399007 : Forces 13 101 14 [3,1,11,9,0,5,13,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step430223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399008 : Forces 13 101 14 [3,1,11,9,0,5,0,10,7,13,6,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step339763 : Forces 13 101 13 [3,1,11,9,0,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step399005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399006⟩, True.intro⟩, step399007⟩, True.intro⟩, True.intro⟩, step399008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243923 : Forces 13 101 12 [3,1,11,9,0,5,0,10,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step339763
  decide +kernel

theorem step339764 : Forces 13 101 13 [3,1,0,9,11,5,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339765 : Forces 13 101 13 [3,1,12,9,11,5,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step339766 : Forces 13 101 13 [3,1,0,9,11,5,12,10,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step339767 : Forces 13 101 13 [3,1,0,9,11,5,0,10,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step243924 : Forces 13 101 12 [3,1,0,9,11,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step339764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339766⟩, True.intro⟩, True.intro⟩, step339767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339768 : Forces 13 101 13 [3,1,0,9,0,5,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339769 : Forces 13 101 13 [3,1,12,9,0,5,11,10,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step339770 : Forces 13 101 13 [3,1,0,9,12,5,11,10,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step339771 : Forces 13 101 13 [3,1,0,9,0,5,11,10,7,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step243925 : Forces 13 101 12 [3,1,0,9,0,5,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step339768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339769⟩, True.intro⟩, step339770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243926 : Forces 13 101 12 [3,1,0,9,0,5,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159701 : Forces 13 101 11 [3,1,0,9,0,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step243922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243923⟩, True.intro⟩, step243924⟩, True.intro⟩, step243925⟩, True.intro⟩, True.intro⟩, step243926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243927 : Forces 13 101 12 [3,1,0,9,0,5,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243928 : Forces 13 101 12 [3,1,11,9,0,5,0,0,7,10,6,2] [] Required := by
  refine priced 3 [(1,p 0x4d11ce61a2948)] ?_
  decide +kernel

theorem step243929 : Forces 13 101 12 [3,1,0,9,11,5,0,0,7,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step243930 : Forces 13 101 12 [3,1,0,9,0,5,11,0,7,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step243931 : Forces 13 101 12 [3,1,0,9,0,5,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step159702 : Forces 13 101 11 [3,1,0,9,0,5,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step243927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243928⟩, True.intro⟩, step243929⟩, True.intro⟩, step243930⟩, step243931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95238 : Forces 13 101 10 [3,1,0,9,0,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step159697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159698⟩, True.intro⟩, step159699⟩, True.intro⟩, step159700⟩, step159701⟩, True.intro⟩, step159702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159703 : Forces 13 101 11 [3,1,0,0,9,5,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step159704 : Forces 13 101 11 [3,1,10,0,9,5,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step243932 : Forces 13 101 12 [3,1,0,10,9,5,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step243933 : Forces 13 101 12 [3,1,11,10,9,5,0,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step339772 : Forces 13 101 13 [3,1,0,10,9,5,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339773 : Forces 13 101 13 [3,1,12,10,9,5,11,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339774 : Forces 13 101 13 [3,1,0,10,9,5,11,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step339775 : Forces 13 101 13 [3,1,0,10,9,5,11,0,7,12,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step243934 : Forces 13 101 12 [3,1,0,10,9,5,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step339772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339774⟩, True.intro⟩, step339775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339776 : Forces 13 101 13 [3,1,0,10,9,5,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339777 : Forces 13 101 13 [3,1,12,10,9,5,0,11,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step399009 : Forces 13 101 14 [3,1,0,10,9,5,12,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399010 : Forces 13 101 14 [3,1,13,10,9,5,12,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step399011 : Forces 13 101 14 [3,1,0,10,9,5,12,11,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step339778 : Forces 13 101 13 [3,1,0,10,9,5,12,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step399009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339779 : Forces 13 101 13 [3,1,0,10,9,5,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243935 : Forces 13 101 12 [3,1,0,10,9,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step339776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339778⟩, True.intro⟩, True.intro⟩, step339779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243936 : Forces 13 101 12 [3,1,0,10,9,5,0,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step159705 : Forces 13 101 11 [3,1,0,10,9,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step243932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243934⟩, step243935⟩, True.intro⟩, step243936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243937 : Forces 13 101 12 [3,1,0,0,9,5,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step243938 : Forces 13 101 12 [3,1,11,0,9,5,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step339780 : Forces 13 101 13 [3,1,0,11,9,5,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339781 : Forces 13 101 13 [3,1,12,11,9,5,10,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step399012 : Forces 13 101 14 [3,1,0,11,9,5,10,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399013 : Forces 13 101 14 [3,1,13,11,9,5,10,12,7,0,6,2] [] Required := by
  refine collision 1 5 5 9 34 ?_
  decide +kernel

theorem step399014 : Forces 13 101 14 [3,1,0,11,9,5,10,12,7,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step339782 : Forces 13 101 13 [3,1,0,11,9,5,10,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step399012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339783 : Forces 13 101 13 [3,1,0,11,9,5,10,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step243939 : Forces 13 101 12 [3,1,0,11,9,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step339780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339782⟩, True.intro⟩, step339783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339784 : Forces 13 101 13 [3,1,0,0,9,5,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step339785 : Forces 13 101 13 [3,1,12,0,9,5,10,11,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step339786 : Forces 13 101 13 [3,1,0,12,9,5,10,11,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step339787 : Forces 13 101 13 [3,1,0,0,9,5,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step243940 : Forces 13 101 12 [3,1,0,0,9,5,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step339784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339785⟩, step339786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243941 : Forces 13 101 12 [3,1,0,0,9,5,10,0,7,11,6,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step159706 : Forces 13 101 11 [3,1,0,0,9,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step243937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243938⟩, step243939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243940⟩, True.intro⟩, step243941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243942 : Forces 13 101 12 [3,1,0,0,9,5,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243943 : Forces 13 101 12 [3,1,11,0,9,5,0,10,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step339788 : Forces 13 101 13 [3,1,0,11,9,5,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339789 : Forces 13 101 13 [3,1,12,11,9,5,0,10,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step339790 : Forces 13 101 13 [3,1,0,11,9,5,12,10,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step339791 : Forces 13 101 13 [3,1,0,11,9,5,0,10,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step243944 : Forces 13 101 12 [3,1,0,11,9,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step339788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339790⟩, True.intro⟩, True.intro⟩, step339791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339792 : Forces 13 101 13 [3,1,0,0,9,5,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step339793 : Forces 13 101 13 [3,1,12,0,9,5,11,10,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339794 : Forces 13 101 13 [3,1,0,12,9,5,11,10,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step339795 : Forces 13 101 13 [3,1,0,0,9,5,11,10,7,12,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step243945 : Forces 13 101 12 [3,1,0,0,9,5,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step339792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339793⟩, step339794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243946 : Forces 13 101 12 [3,1,0,0,9,5,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159707 : Forces 13 101 11 [3,1,0,0,9,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step243942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243943⟩, step243944⟩, True.intro⟩, True.intro⟩, step243945⟩, True.intro⟩, True.intro⟩, step243946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243947 : Forces 13 101 12 [3,1,0,0,9,5,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step243948 : Forces 13 101 12 [3,1,11,0,9,5,0,0,7,10,6,2] [] Required := by
  refine priced 9999 [(714,p 0x1344739868841842082102),(2143,p 0x134473982908),(714,p 0x133c73982908)] ?_
  decide +kernel

theorem step243949 : Forces 13 101 12 [3,1,0,11,9,5,0,0,7,10,6,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step243950 : Forces 13 101 12 [3,1,0,0,9,5,11,0,7,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step243951 : Forces 13 101 12 [3,1,0,0,9,5,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step159708 : Forces 13 101 11 [3,1,0,0,9,5,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step243947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243948⟩, step243949⟩, True.intro⟩, True.intro⟩, step243950⟩, step243951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95239 : Forces 13 101 10 [3,1,0,0,9,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step159703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159704⟩, step159705⟩, True.intro⟩, True.intro⟩, step159706⟩, step159707⟩, True.intro⟩, step159708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159709 : Forces 13 101 11 [3,1,0,0,0,5,9,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step159710 : Forces 13 101 11 [3,1,10,0,0,5,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step243952 : Forces 13 101 12 [3,1,0,10,0,5,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step399015 : Forces 13 101 14 [3,1,11,10,0,5,9,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step449000 : Forces 13 101 17 [3,1,11,10,13,5,9,0,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449001 : Forces 13 101 17 [3,1,11,10,13,5,9,16,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step449002 : Forces 13 101 17 [3,1,11,10,13,5,9,0,7,16,6,2] [] Required := by
  refine collision 1 4 9 11 22 ?_
  decide +kernel

theorem step443618 : Forces 13 101 16 [3,1,11,10,13,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step449000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449001⟩, True.intro⟩, step449002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430226 : Forces 13 101 15 [3,1,11,10,13,5,9,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step443618
  decide +kernel

theorem step399016 : Forces 13 101 14 [3,1,11,10,13,5,9,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step430226
  decide +kernel

theorem step399017 : Forces 13 101 14 [3,1,11,10,0,5,9,13,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step399018 : Forces 13 101 14 [3,1,11,10,0,5,9,0,7,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step339796 : Forces 13 101 13 [3,1,11,10,0,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step399015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399016⟩, True.intro⟩, True.intro⟩, step399017⟩, True.intro⟩, step399018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243953 : Forces 13 101 12 [3,1,11,10,0,5,9,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step339796
  decide +kernel

theorem step339797 : Forces 13 101 13 [3,1,0,10,11,5,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339798 : Forces 13 101 13 [3,1,12,10,11,5,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step339799 : Forces 13 101 13 [3,1,0,10,11,5,9,12,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step339800 : Forces 13 101 13 [3,1,0,10,11,5,9,0,7,12,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step243954 : Forces 13 101 12 [3,1,0,10,11,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step339797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339799⟩, True.intro⟩, step339800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339801 : Forces 13 101 13 [3,1,0,10,0,5,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step443619 : Forces 13 101 16 [3,1,12,10,0,5,9,11,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step443620 : Forces 13 101 16 [3,1,12,10,15,5,9,11,7,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step443621 : Forces 13 101 16 [3,1,12,10,0,5,9,11,7,15,6,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step430227 : Forces 13 101 15 [3,1,12,10,0,5,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step443619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399019 : Forces 13 101 14 [3,1,12,10,0,5,9,11,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step430227
  decide +kernel

theorem step339802 : Forces 13 101 13 [3,1,12,10,0,5,9,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step399019
  decide +kernel

theorem step339803 : Forces 13 101 13 [3,1,0,10,12,5,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step339804 : Forces 13 101 13 [3,1,0,10,0,5,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step243955 : Forces 13 101 12 [3,1,0,10,0,5,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step339801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339802⟩, True.intro⟩, step339803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339805 : Forces 13 101 13 [3,1,0,10,0,5,9,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step339806 : Forces 13 101 13 [3,1,12,10,0,5,9,0,7,11,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step339807 : Forces 13 101 13 [3,1,0,10,12,5,9,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step339808 : Forces 13 101 13 [3,1,0,10,0,5,9,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step243956 : Forces 13 101 12 [3,1,0,10,0,5,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step339805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339806⟩, True.intro⟩, step339807⟩, True.intro⟩, True.intro⟩, step339808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159711 : Forces 13 101 11 [3,1,0,10,0,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step243952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243953⟩, True.intro⟩, step243954⟩, True.intro⟩, True.intro⟩, step243955⟩, True.intro⟩, step243956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243957 : Forces 13 101 12 [3,1,0,0,10,5,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step243958 : Forces 13 101 12 [3,1,11,0,10,5,9,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step339809 : Forces 13 101 13 [3,1,0,11,10,5,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339810 : Forces 13 101 13 [3,1,12,11,10,5,9,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step339811 : Forces 13 101 13 [3,1,0,11,10,5,9,12,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step399020 : Forces 13 101 14 [3,1,0,11,10,5,9,0,7,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step399021 : Forces 13 101 14 [3,1,13,11,10,5,9,0,7,12,6,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step399022 : Forces 13 101 14 [3,1,0,11,10,5,9,13,7,12,6,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step339812 : Forces 13 101 13 [3,1,0,11,10,5,9,0,7,12,6,2] [] Required := by
  refine splitGap ?_ step399020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243959 : Forces 13 101 12 [3,1,0,11,10,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step339809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339811⟩, True.intro⟩, step339812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339813 : Forces 13 101 13 [3,1,0,0,10,5,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step339814 : Forces 13 101 13 [3,1,12,0,10,5,9,11,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step339815 : Forces 13 101 13 [3,1,0,12,10,5,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step339816 : Forces 13 101 13 [3,1,0,0,10,5,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step243960 : Forces 13 101 12 [3,1,0,0,10,5,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step339813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339814⟩, step339815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243961 : Forces 13 101 12 [3,1,0,0,10,5,9,0,7,11,6,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step159712 : Forces 13 101 11 [3,1,0,0,10,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step243957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243958⟩, step243959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243960⟩, True.intro⟩, step243961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243962 : Forces 13 101 12 [3,1,0,0,0,5,9,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step243963 : Forces 13 101 12 [3,1,11,0,0,5,9,10,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step339817 : Forces 13 101 13 [3,1,0,11,0,5,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339818 : Forces 13 101 13 [3,1,12,11,0,5,9,10,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step339819 : Forces 13 101 13 [3,1,0,11,12,5,9,10,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step339820 : Forces 13 101 13 [3,1,0,11,0,5,9,10,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step243964 : Forces 13 101 12 [3,1,0,11,0,5,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step339817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339818⟩, True.intro⟩, step339819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339821 : Forces 13 101 13 [3,1,0,0,11,5,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step339822 : Forces 13 101 13 [3,1,12,0,11,5,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step399023 : Forces 13 101 14 [3,1,0,12,11,5,9,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399024 : Forces 13 101 14 [3,1,13,12,11,5,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step399025 : Forces 13 101 14 [3,1,0,12,11,5,9,10,7,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step339823 : Forces 13 101 13 [3,1,0,12,11,5,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step399023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339824 : Forces 13 101 13 [3,1,0,0,11,5,9,10,7,12,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step243965 : Forces 13 101 12 [3,1,0,0,11,5,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step339821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339822⟩, step339823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243966 : Forces 13 101 12 [3,1,0,0,0,5,9,10,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step159713 : Forces 13 101 11 [3,1,0,0,0,5,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step243962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243963⟩, step243964⟩, step243965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243967 : Forces 13 101 12 [3,1,0,0,0,5,9,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step243968 : Forces 13 101 12 [3,1,11,0,0,5,9,0,7,10,6,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step339825 : Forces 13 101 13 [3,1,0,11,0,5,9,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step339826 : Forces 13 101 13 [3,1,12,11,0,5,9,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step339827 : Forces 13 101 13 [3,1,0,11,12,5,9,0,7,10,6,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step339828 : Forces 13 101 13 [3,1,0,11,0,5,9,12,7,10,6,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step243969 : Forces 13 101 12 [3,1,0,11,0,5,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step339825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339826⟩, True.intro⟩, step339827⟩, True.intro⟩, True.intro⟩, step339828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243970 : Forces 13 101 12 [3,1,0,0,11,5,9,0,7,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step243971 : Forces 13 101 12 [3,1,0,0,0,5,9,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step159714 : Forces 13 101 11 [3,1,0,0,0,5,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step243967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243968⟩, step243969⟩, step243970⟩, True.intro⟩, True.intro⟩, step243971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95240 : Forces 13 101 10 [3,1,0,0,0,5,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step159709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159710⟩, step159711⟩, step159712⟩, True.intro⟩, True.intro⟩, step159713⟩, True.intro⟩, step159714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159715 : Forces 13 101 11 [3,1,0,0,0,5,0,9,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step339829 : Forces 13 101 13 [3,1,10,0,0,5,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step399026 : Forces 13 101 14 [3,1,10,12,0,5,0,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step443622 : Forces 13 101 16 [3,1,10,12,13,5,0,9,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step443623 : Forces 13 101 16 [3,1,10,12,13,5,15,9,7,0,6,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step443624 : Forces 13 101 16 [3,1,10,12,13,5,0,9,7,15,6,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step430228 : Forces 13 101 15 [3,1,10,12,13,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step443622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443623⟩, True.intro⟩, True.intro⟩, step443624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399027 : Forces 13 101 14 [3,1,10,12,13,5,0,9,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430228
  decide +kernel

theorem step399028 : Forces 13 101 14 [3,1,10,12,0,5,13,9,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step399029 : Forces 13 101 14 [3,1,10,12,0,5,0,9,7,13,6,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step339830 : Forces 13 101 13 [3,1,10,12,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step399026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399027⟩, True.intro⟩, step399028⟩, True.intro⟩, True.intro⟩, step399029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339831 : Forces 13 101 13 [3,1,10,0,12,5,0,9,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step339832 : Forces 13 101 13 [3,1,10,0,0,5,12,9,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step339833 : Forces 13 101 13 [3,1,10,0,0,5,0,9,7,12,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61a58841842082102),(1428,p 0xf1ce61a2108),(1429,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step243972 : Forces 13 101 12 [3,1,10,0,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step339829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step339830⟩, step339831⟩, True.intro⟩, step339832⟩, True.intro⟩, True.intro⟩, step339833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159716 : Forces 13 101 11 [3,1,10,0,0,5,0,9,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step243972
  decide +kernel

theorem step243973 : Forces 13 101 12 [3,1,0,10,0,5,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step399030 : Forces 13 101 14 [3,1,11,10,0,5,0,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step399031 : Forces 13 101 14 [3,1,11,10,13,5,0,9,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step399032 : Forces 13 101 14 [3,1,11,10,0,5,13,9,7,0,6,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step399033 : Forces 13 101 14 [3,1,11,10,0,5,0,9,7,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step339834 : Forces 13 101 13 [3,1,11,10,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step399030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399031⟩, True.intro⟩, step399032⟩, True.intro⟩, True.intro⟩, step399033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243974 : Forces 13 101 12 [3,1,11,10,0,5,0,9,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step339834
  decide +kernel

theorem step243975 : Forces 13 101 12 [3,1,0,10,11,5,0,9,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step243976 : Forces 13 101 12 [3,1,0,10,0,5,11,9,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step243977 : Forces 13 101 12 [3,1,0,10,0,5,0,9,7,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159717 : Forces 13 101 11 [3,1,0,10,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step243973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243974⟩, True.intro⟩, step243975⟩, True.intro⟩, step243976⟩, True.intro⟩, True.intro⟩, step243977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243978 : Forces 13 101 12 [3,1,0,0,10,5,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243979 : Forces 13 101 12 [3,1,11,0,10,5,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step339835 : Forces 13 101 13 [3,1,0,11,10,5,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step339836 : Forces 13 101 13 [3,1,12,11,10,5,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step339837 : Forces 13 101 13 [3,1,0,11,10,5,12,9,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step399034 : Forces 13 101 14 [3,1,0,11,10,5,0,9,7,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step399035 : Forces 13 101 14 [3,1,13,11,10,5,0,9,7,12,6,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step399036 : Forces 13 101 14 [3,1,0,11,10,5,13,9,7,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step339838 : Forces 13 101 13 [3,1,0,11,10,5,0,9,7,12,6,2] [] Required := by
  refine splitGap ?_ step399034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243980 : Forces 13 101 12 [3,1,0,11,10,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step339835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339837⟩, True.intro⟩, True.intro⟩, step339838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243981 : Forces 13 101 12 [3,1,0,0,10,5,11,9,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step339839 : Forces 13 101 13 [3,1,0,0,10,5,0,9,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step339840 : Forces 13 101 13 [3,1,12,0,10,5,0,9,7,11,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step339841 : Forces 13 101 13 [3,1,0,12,10,5,0,9,7,11,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step339842 : Forces 13 101 13 [3,1,0,0,10,5,12,9,7,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step243982 : Forces 13 101 12 [3,1,0,0,10,5,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step339839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339840⟩, step339841⟩, True.intro⟩, True.intro⟩, step339842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159718 : Forces 13 101 11 [3,1,0,0,10,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step243978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243979⟩, step243980⟩, True.intro⟩, True.intro⟩, step243981⟩, True.intro⟩, True.intro⟩, step243982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243983 : Forces 13 101 12 [3,1,0,0,0,5,10,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step243984 : Forces 13 101 12 [3,1,11,0,0,5,10,9,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step339843 : Forces 13 101 13 [3,1,0,11,0,5,10,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339844 : Forces 13 101 13 [3,1,12,11,0,5,10,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step399037 : Forces 13 101 14 [3,1,0,11,12,5,10,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399038 : Forces 13 101 14 [3,1,13,11,12,5,10,9,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step399039 : Forces 13 101 14 [3,1,0,11,12,5,10,9,7,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step339845 : Forces 13 101 13 [3,1,0,11,12,5,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step399037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339846 : Forces 13 101 13 [3,1,0,11,0,5,10,9,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step243985 : Forces 13 101 12 [3,1,0,11,0,5,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step339843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339844⟩, True.intro⟩, step339845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243986 : Forces 13 101 12 [3,1,0,0,11,5,10,9,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step243987 : Forces 13 101 12 [3,1,0,0,0,5,10,9,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step159719 : Forces 13 101 11 [3,1,0,0,0,5,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step243983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243984⟩, step243985⟩, step243986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159720 : Forces 13 101 11 [3,1,0,0,0,5,0,9,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step95241 : Forces 13 101 10 [3,1,0,0,0,5,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step159715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159716⟩, step159717⟩, step159718⟩, True.intro⟩, step159719⟩, True.intro⟩, True.intro⟩, step159720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159721 : Forces 13 101 11 [3,1,0,0,0,5,0,0,7,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step159722 : Forces 13 101 11 [3,1,10,0,0,5,0,0,7,9,6,2] [] Required := by
  refine priced 10000 [(385,p 0x55320e61e68841842082102),(384,p 0x4d320e61e68841842082102),(385,p 0x4d11ce61a68841842082102),(1154,p 0x4d11ce61a2908),(384,p 0x4cf1ce61a2908)] ?_
  decide +kernel

theorem step243988 : Forces 13 101 12 [3,1,0,10,0,5,0,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243989 : Forces 13 101 12 [3,1,11,10,0,5,0,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step243990 : Forces 13 101 12 [3,1,0,10,11,5,0,0,7,9,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step243991 : Forces 13 101 12 [3,1,0,10,0,5,11,0,7,9,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step243992 : Forces 13 101 12 [3,1,0,10,0,5,0,11,7,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159723 : Forces 13 101 11 [3,1,0,10,0,5,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step243988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243989⟩, True.intro⟩, step243990⟩, True.intro⟩, step243991⟩, step243992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159724 : Forces 13 101 11 [3,1,0,0,10,5,0,0,7,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step159725 : Forces 13 101 11 [3,1,0,0,0,5,10,0,7,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step159726 : Forces 13 101 11 [3,1,0,0,0,5,0,10,7,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step95242 : Forces 13 101 10 [3,1,0,0,0,5,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step159721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159722⟩, step159723⟩, step159724⟩, True.intro⟩, step159725⟩, step159726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46421 : Forces 13 101 9 [3,1,0,0,0,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step95236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95237⟩, step95238⟩, step95239⟩, True.intro⟩, step95240⟩, step95241⟩, True.intro⟩, step95242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20345 : Forces 13 101 8 [3,1,0,0,0,5,0,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46421
  decide +kernel

end Pure13L101
