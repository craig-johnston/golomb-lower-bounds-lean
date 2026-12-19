import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93956 : Forces 13 101 10 [3,1,0,0,0,0,6,0,8,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step93957 : Forces 13 101 10 [3,1,9,0,0,0,6,0,8,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58841842082102),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step157953 : Forces 13 101 11 [3,1,0,9,0,0,6,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step157954 : Forces 13 101 11 [3,1,10,9,0,0,6,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step241131 : Forces 13 101 12 [3,1,0,9,10,0,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step241132 : Forces 13 101 12 [3,1,11,9,10,0,6,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step336680 : Forces 13 101 13 [3,1,0,9,10,11,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336681 : Forces 13 101 13 [3,1,12,9,10,11,6,0,8,0,2,5] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step397446 : Forces 13 101 14 [3,1,0,9,10,11,6,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397447 : Forces 13 101 14 [3,1,13,9,10,11,6,12,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step397448 : Forces 13 101 14 [3,1,0,9,10,11,6,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step336682 : Forces 13 101 13 [3,1,0,9,10,11,6,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step397446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336683 : Forces 13 101 13 [3,1,0,9,10,11,6,0,8,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step241133 : Forces 13 101 12 [3,1,0,9,10,11,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step336680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336682⟩, True.intro⟩, step336683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241134 : Forces 13 101 12 [3,1,0,9,10,0,6,11,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step241135 : Forces 13 101 12 [3,1,0,9,10,0,6,0,8,11,2,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step157955 : Forces 13 101 11 [3,1,0,9,10,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step241131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241132⟩, True.intro⟩, True.intro⟩, step241133⟩, True.intro⟩, step241134⟩, True.intro⟩, step241135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241136 : Forces 13 101 12 [3,1,0,9,0,10,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241137 : Forces 13 101 12 [3,1,11,9,0,10,6,0,8,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step336684 : Forces 13 101 13 [3,1,0,9,11,10,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336685 : Forces 13 101 13 [3,1,12,9,11,10,6,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336686 : Forces 13 101 13 [3,1,0,9,11,10,6,12,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step336687 : Forces 13 101 13 [3,1,0,9,11,10,6,0,8,12,2,5] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step241138 : Forces 13 101 12 [3,1,0,9,11,10,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step336684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336686⟩, True.intro⟩, step336687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336688 : Forces 13 101 13 [3,1,0,9,0,10,6,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336689 : Forces 13 101 13 [3,1,12,9,0,10,6,11,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step397449 : Forces 13 101 14 [3,1,0,9,12,10,6,11,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397450 : Forces 13 101 14 [3,1,13,9,12,10,6,11,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step397451 : Forces 13 101 14 [3,1,0,9,12,10,6,11,8,13,2,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step336690 : Forces 13 101 13 [3,1,0,9,12,10,6,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step397449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336691 : Forces 13 101 13 [3,1,0,9,0,10,6,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step241139 : Forces 13 101 12 [3,1,0,9,0,10,6,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step336688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336689⟩, True.intro⟩, step336690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241140 : Forces 13 101 12 [3,1,0,9,0,10,6,0,8,11,2,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step157956 : Forces 13 101 11 [3,1,0,9,0,10,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step241136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241137⟩, True.intro⟩, step241138⟩, True.intro⟩, True.intro⟩, step241139⟩, True.intro⟩, step241140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241141 : Forces 13 101 12 [3,1,0,9,0,0,6,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step241142 : Forces 13 101 12 [3,1,11,9,0,0,6,10,8,0,2,5] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step241143 : Forces 13 101 12 [3,1,0,9,11,0,6,10,8,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step336692 : Forces 13 101 13 [3,1,0,9,0,11,6,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336693 : Forces 13 101 13 [3,1,12,9,0,11,6,10,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step397452 : Forces 13 101 14 [3,1,0,9,12,11,6,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397453 : Forces 13 101 14 [3,1,13,9,12,11,6,10,8,0,2,5] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step397454 : Forces 13 101 14 [3,1,0,9,12,11,6,10,8,13,2,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step336694 : Forces 13 101 13 [3,1,0,9,12,11,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step397452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336695 : Forces 13 101 13 [3,1,0,9,0,11,6,10,8,12,2,5] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step241144 : Forces 13 101 12 [3,1,0,9,0,11,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step336692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336693⟩, True.intro⟩, step336694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241145 : Forces 13 101 12 [3,1,0,9,0,0,6,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157957 : Forces 13 101 11 [3,1,0,9,0,0,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step241141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241142⟩, True.intro⟩, step241143⟩, step241144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157958 : Forces 13 101 11 [3,1,0,9,0,0,6,0,8,10,2,5] [] Required := by
  refine priced 9999 [(121,p 0x64c41caa641482c518828c2),(182,p 0x64c41c89e39482c518828c2),(1212,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step93958 : Forces 13 101 10 [3,1,0,9,0,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step157953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157954⟩, True.intro⟩, step157955⟩, step157956⟩, True.intro⟩, step157957⟩, True.intro⟩, step157958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157959 : Forces 13 101 11 [3,1,0,0,9,0,6,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step157960 : Forces 13 101 11 [3,1,10,0,9,0,6,0,8,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e44731458841842082102),(1666,p 0x1084063182108)] ?_
  decide +kernel

theorem step241146 : Forces 13 101 12 [3,1,0,10,9,0,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step241147 : Forces 13 101 12 [3,1,11,10,9,0,6,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step336696 : Forces 13 101 13 [3,1,0,10,9,11,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336697 : Forces 13 101 13 [3,1,12,10,9,11,6,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step336698 : Forces 13 101 13 [3,1,0,10,9,11,6,12,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step336699 : Forces 13 101 13 [3,1,0,10,9,11,6,0,8,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step241148 : Forces 13 101 12 [3,1,0,10,9,11,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step336696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336698⟩, True.intro⟩, step336699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241149 : Forces 13 101 12 [3,1,0,10,9,0,6,11,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step241150 : Forces 13 101 12 [3,1,0,10,9,0,6,0,8,11,2,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step157961 : Forces 13 101 11 [3,1,0,10,9,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step241146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241147⟩, True.intro⟩, True.intro⟩, step241148⟩, True.intro⟩, step241149⟩, True.intro⟩, step241150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241151 : Forces 13 101 12 [3,1,0,0,9,10,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step397455 : Forces 13 101 14 [3,1,11,0,9,10,6,0,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397456 : Forces 13 101 14 [3,1,11,13,9,10,6,0,8,0,2,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step397457 : Forces 13 101 14 [3,1,11,0,9,10,6,13,8,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step397458 : Forces 13 101 14 [3,1,11,0,9,10,6,0,8,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step336700 : Forces 13 101 13 [3,1,11,0,9,10,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step397455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397457⟩, True.intro⟩, step397458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241152 : Forces 13 101 12 [3,1,11,0,9,10,6,0,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step336700
  decide +kernel

theorem step336701 : Forces 13 101 13 [3,1,0,11,9,10,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336702 : Forces 13 101 13 [3,1,12,11,9,10,6,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336703 : Forces 13 101 13 [3,1,0,11,9,10,6,12,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step336704 : Forces 13 101 13 [3,1,0,11,9,10,6,0,8,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241153 : Forces 13 101 12 [3,1,0,11,9,10,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step336701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336703⟩, True.intro⟩, step336704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241154 : Forces 13 101 12 [3,1,0,0,9,10,6,11,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step241155 : Forces 13 101 12 [3,1,0,0,9,10,6,0,8,11,2,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step157962 : Forces 13 101 11 [3,1,0,0,9,10,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step241151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241152⟩, step241153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241154⟩, True.intro⟩, step241155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241156 : Forces 13 101 12 [3,1,0,0,9,0,6,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step397459 : Forces 13 101 14 [3,1,11,0,9,0,6,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step397460 : Forces 13 101 14 [3,1,11,13,9,0,6,10,8,0,2,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step429653 : Forces 13 101 15 [3,1,11,0,9,13,6,10,8,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429654 : Forces 13 101 15 [3,1,11,14,9,13,6,10,8,0,2,5] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step429655 : Forces 13 101 15 [3,1,11,0,9,13,6,10,8,14,2,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step397461 : Forces 13 101 14 [3,1,11,0,9,13,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step429653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397462 : Forces 13 101 14 [3,1,11,0,9,0,6,10,8,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step336705 : Forces 13 101 13 [3,1,11,0,9,0,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step397459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397460⟩, True.intro⟩, step397461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241157 : Forces 13 101 12 [3,1,11,0,9,0,6,10,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step336705
  decide +kernel

theorem step241158 : Forces 13 101 12 [3,1,0,11,9,0,6,10,8,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step336706 : Forces 13 101 13 [3,1,0,0,9,11,6,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336707 : Forces 13 101 13 [3,1,12,0,9,11,6,10,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step336708 : Forces 13 101 13 [3,1,0,12,9,11,6,10,8,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step336709 : Forces 13 101 13 [3,1,0,0,9,11,6,10,8,12,2,5] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step241159 : Forces 13 101 12 [3,1,0,0,9,11,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step336706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336707⟩, step336708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241160 : Forces 13 101 12 [3,1,0,0,9,0,6,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157963 : Forces 13 101 11 [3,1,0,0,9,0,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step241156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241157⟩, step241158⟩, True.intro⟩, step241159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157964 : Forces 13 101 11 [3,1,0,0,9,0,6,0,8,10,2,5] [] Required := by
  refine priced 33 [(1,p 0x64b41c990628f2c518828c2),(3,p 0x4c941c78e628b24418818c2),(3,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step93959 : Forces 13 101 10 [3,1,0,0,9,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step157959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157960⟩, step157961⟩, True.intro⟩, step157962⟩, True.intro⟩, step157963⟩, True.intro⟩, step157964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157965 : Forces 13 101 11 [3,1,0,0,0,9,6,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step157966 : Forces 13 101 11 [3,1,10,0,0,9,6,0,8,0,2,5] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(1428,p 0x52942108162108),(1429,p 0x8420294a)] ?_
  decide +kernel

theorem step241161 : Forces 13 101 12 [3,1,0,10,0,9,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241162 : Forces 13 101 12 [3,1,11,10,0,9,6,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336710 : Forces 13 101 13 [3,1,0,10,11,9,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336711 : Forces 13 101 13 [3,1,12,10,11,9,6,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step336712 : Forces 13 101 13 [3,1,0,10,11,9,6,12,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step336713 : Forces 13 101 13 [3,1,0,10,11,9,6,0,8,12,2,5] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step241163 : Forces 13 101 12 [3,1,0,10,11,9,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step336710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336712⟩, True.intro⟩, step336713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336714 : Forces 13 101 13 [3,1,0,10,0,9,6,11,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336715 : Forces 13 101 13 [3,1,12,10,0,9,6,11,8,0,2,5] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step397463 : Forces 13 101 14 [3,1,0,10,12,9,6,11,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397464 : Forces 13 101 14 [3,1,13,10,12,9,6,11,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step397465 : Forces 13 101 14 [3,1,0,10,12,9,6,11,8,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step336716 : Forces 13 101 13 [3,1,0,10,12,9,6,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step397463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336717 : Forces 13 101 13 [3,1,0,10,0,9,6,11,8,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step241164 : Forces 13 101 12 [3,1,0,10,0,9,6,11,8,0,2,5] [] Required := by
  refine splitGap ?_ step336714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336715⟩, True.intro⟩, step336716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241165 : Forces 13 101 12 [3,1,0,10,0,9,6,0,8,11,2,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step157967 : Forces 13 101 11 [3,1,0,10,0,9,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step241161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241162⟩, True.intro⟩, step241163⟩, True.intro⟩, True.intro⟩, step241164⟩, True.intro⟩, step241165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241166 : Forces 13 101 12 [3,1,0,0,10,9,6,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step241167 : Forces 13 101 12 [3,1,11,0,10,9,6,0,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336718 : Forces 13 101 13 [3,1,0,11,10,9,6,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336719 : Forces 13 101 13 [3,1,12,11,10,9,6,0,8,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(833,p 0x22420e)] ?_
  decide +kernel

theorem step397466 : Forces 13 101 14 [3,1,0,11,10,9,6,12,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397467 : Forces 13 101 14 [3,1,13,11,10,9,6,12,8,0,2,5] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step397468 : Forces 13 101 14 [3,1,0,11,10,9,6,12,8,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step336720 : Forces 13 101 13 [3,1,0,11,10,9,6,12,8,0,2,5] [] Required := by
  refine splitGap ?_ step397466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336721 : Forces 13 101 13 [3,1,0,11,10,9,6,0,8,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241168 : Forces 13 101 12 [3,1,0,11,10,9,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step336718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336720⟩, True.intro⟩, step336721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241169 : Forces 13 101 12 [3,1,0,0,10,9,6,11,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step241170 : Forces 13 101 12 [3,1,0,0,10,9,6,0,8,11,2,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step157968 : Forces 13 101 11 [3,1,0,0,10,9,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step241166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241167⟩, step241168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241169⟩, True.intro⟩, step241170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241171 : Forces 13 101 12 [3,1,0,0,0,9,6,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step241172 : Forces 13 101 12 [3,1,11,0,0,9,6,10,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336722 : Forces 13 101 13 [3,1,0,11,0,9,6,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336723 : Forces 13 101 13 [3,1,12,11,0,9,6,10,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step397469 : Forces 13 101 14 [3,1,0,11,12,9,6,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397470 : Forces 13 101 14 [3,1,13,11,12,9,6,10,8,0,2,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step397471 : Forces 13 101 14 [3,1,0,11,12,9,6,10,8,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step336724 : Forces 13 101 13 [3,1,0,11,12,9,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step397469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336725 : Forces 13 101 13 [3,1,0,11,0,9,6,10,8,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step241173 : Forces 13 101 12 [3,1,0,11,0,9,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step336722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336723⟩, True.intro⟩, step336724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336726 : Forces 13 101 13 [3,1,0,0,11,9,6,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336727 : Forces 13 101 13 [3,1,12,0,11,9,6,10,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step397472 : Forces 13 101 14 [3,1,0,12,11,9,6,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397473 : Forces 13 101 14 [3,1,13,12,11,9,6,10,8,0,2,5] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step397474 : Forces 13 101 14 [3,1,0,12,11,9,6,10,8,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step336728 : Forces 13 101 13 [3,1,0,12,11,9,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step397472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336729 : Forces 13 101 13 [3,1,0,0,11,9,6,10,8,12,2,5] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step241174 : Forces 13 101 12 [3,1,0,0,11,9,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step336726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336727⟩, step336728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241175 : Forces 13 101 12 [3,1,0,0,0,9,6,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157969 : Forces 13 101 11 [3,1,0,0,0,9,6,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step241171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241172⟩, step241173⟩, step241174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157970 : Forces 13 101 11 [3,1,0,0,0,9,6,0,8,10,2,5] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step93960 : Forces 13 101 10 [3,1,0,0,0,9,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step157965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157966⟩, step157967⟩, step157968⟩, True.intro⟩, True.intro⟩, step157969⟩, True.intro⟩, step157970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157971 : Forces 13 101 11 [3,1,0,0,0,0,6,9,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step157972 : Forces 13 101 11 [3,1,10,0,0,0,6,9,8,0,2,5] [] Required := by
  refine priced 10001 [(1667,p 0x64b52489a58841842082102),(1666,p 0xa5287962108)] ?_
  decide +kernel

theorem step241176 : Forces 13 101 12 [3,1,0,10,0,0,6,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step241177 : Forces 13 101 12 [3,1,11,10,0,0,6,9,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step241178 : Forces 13 101 12 [3,1,0,10,11,0,6,9,8,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step241179 : Forces 13 101 12 [3,1,0,10,0,11,6,9,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step241180 : Forces 13 101 12 [3,1,0,10,0,0,6,9,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157973 : Forces 13 101 11 [3,1,0,10,0,0,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step241176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241177⟩, True.intro⟩, step241178⟩, step241179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241181 : Forces 13 101 12 [3,1,0,0,10,0,6,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step241182 : Forces 13 101 12 [3,1,11,0,10,0,6,9,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step241183 : Forces 13 101 12 [3,1,0,11,10,0,6,9,8,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step241184 : Forces 13 101 12 [3,1,0,0,10,11,6,9,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step241185 : Forces 13 101 12 [3,1,0,0,10,0,6,9,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157974 : Forces 13 101 11 [3,1,0,0,10,0,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step241181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241182⟩, step241183⟩, True.intro⟩, step241184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241186 : Forces 13 101 12 [3,1,0,0,0,10,6,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step241187 : Forces 13 101 12 [3,1,11,0,0,10,6,9,8,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step336730 : Forces 13 101 13 [3,1,0,11,0,10,6,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336731 : Forces 13 101 13 [3,1,12,11,0,10,6,9,8,0,2,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step336732 : Forces 13 101 13 [3,1,0,11,12,10,6,9,8,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step336733 : Forces 13 101 13 [3,1,0,11,0,10,6,9,8,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step241188 : Forces 13 101 12 [3,1,0,11,0,10,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step336730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336731⟩, True.intro⟩, step336732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336734 : Forces 13 101 13 [3,1,0,0,11,10,6,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336735 : Forces 13 101 13 [3,1,12,0,11,10,6,9,8,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336736 : Forces 13 101 13 [3,1,0,12,11,10,6,9,8,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step336737 : Forces 13 101 13 [3,1,0,0,11,10,6,9,8,12,2,5] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step241189 : Forces 13 101 12 [3,1,0,0,11,10,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step336734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336735⟩, step336736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241190 : Forces 13 101 12 [3,1,0,0,0,10,6,9,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step157975 : Forces 13 101 11 [3,1,0,0,0,10,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step241186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241187⟩, step241188⟩, step241189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157976 : Forces 13 101 11 [3,1,0,0,0,0,6,9,8,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93961 : Forces 13 101 10 [3,1,0,0,0,0,6,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step157971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157972⟩, step157973⟩, step157974⟩, step157975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93962 : Forces 13 101 10 [3,1,0,0,0,0,6,0,8,9,2,5] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step45795 : Forces 13 101 9 [3,1,0,0,0,0,6,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step93956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93957⟩, step93958⟩, step93959⟩, step93960⟩, True.intro⟩, step93961⟩, True.intro⟩, step93962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45796 : Forces 13 101 9 [3,1,0,0,0,0,6,0,0,8,2,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838f2cb1c318818c2),(3334,p 0x4c84206962108)] ?_
  decide +kernel

theorem step45797 : Forces 13 101 9 [3,1,0,0,0,0,0,6,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step45798 : Forces 13 101 9 [3,1,8,0,0,0,0,6,0,0,2,5] [] Required := by
  refine priced 10003 [(690,p 0x6593128269a268a41852082902),(459,p 0x65325282279a58841842082102),(575,p 0x65325282279a2908),(345,p 0x5d32528227962108),(345,p 0x94a479a294a)] ?_
  decide +kernel

end Pure13L101
