import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89961 : Forces 13 101 10 [1,6,0,8,0,0,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step152895 : Forces 13 101 11 [1,6,9,8,0,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534d11ca40a51852882942),(1,p 0x64c5249a689e3148),(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step233806 : Forces 13 101 12 [1,6,9,8,10,0,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step328954 : Forces 13 101 13 [1,6,9,8,10,11,0,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step328955 : Forces 13 101 13 [1,6,9,8,10,11,12,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step328956 : Forces 13 101 13 [1,6,9,8,10,11,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step328957 : Forces 13 101 13 [1,6,9,8,10,11,0,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233807 : Forces 13 101 12 [1,6,9,8,10,11,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328955⟩, step328956⟩, True.intro⟩, step328957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328958 : Forces 13 101 13 [1,6,9,8,10,0,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step328959 : Forces 13 101 13 [1,6,9,8,10,12,11,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step328960 : Forces 13 101 13 [1,6,9,8,10,0,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step328961 : Forces 13 101 13 [1,6,9,8,10,0,11,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233808 : Forces 13 101 12 [1,6,9,8,10,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328959⟩, True.intro⟩, step328960⟩, True.intro⟩, step328961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233809 : Forces 13 101 12 [1,6,9,8,10,0,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step233810 : Forces 13 101 12 [1,6,9,8,10,0,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152896 : Forces 13 101 11 [1,6,9,8,10,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233807⟩, step233808⟩, step233809⟩, True.intro⟩, step233810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233811 : Forces 13 101 12 [1,6,9,8,0,10,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step328962 : Forces 13 101 13 [1,6,9,8,11,10,0,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step394545 : Forces 13 101 14 [1,6,9,8,11,10,12,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394546 : Forces 13 101 14 [1,6,9,8,11,10,12,13,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step394547 : Forces 13 101 14 [1,6,9,8,11,10,12,0,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step328963 : Forces 13 101 13 [1,6,9,8,11,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394546⟩, True.intro⟩, step394547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328964 : Forces 13 101 13 [1,6,9,8,11,10,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step328965 : Forces 13 101 13 [1,6,9,8,11,10,0,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233812 : Forces 13 101 12 [1,6,9,8,11,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328963⟩, step328964⟩, True.intro⟩, step328965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328966 : Forces 13 101 13 [1,6,9,8,0,10,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step394548 : Forces 13 101 14 [1,6,9,8,12,10,11,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394549 : Forces 13 101 14 [1,6,9,8,12,10,11,13,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step394550 : Forces 13 101 14 [1,6,9,8,12,10,11,0,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step328967 : Forces 13 101 13 [1,6,9,8,12,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394549⟩, True.intro⟩, step394550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328968 : Forces 13 101 13 [1,6,9,8,0,10,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step328969 : Forces 13 101 13 [1,6,9,8,0,10,11,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233813 : Forces 13 101 12 [1,6,9,8,0,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328967⟩, True.intro⟩, True.intro⟩, step328968⟩, True.intro⟩, step328969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233814 : Forces 13 101 12 [1,6,9,8,0,10,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step233815 : Forces 13 101 12 [1,6,9,8,0,10,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152897 : Forces 13 101 11 [1,6,9,8,0,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233812⟩, True.intro⟩, step233813⟩, step233814⟩, True.intro⟩, step233815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233816 : Forces 13 101 12 [1,6,9,8,0,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step328970 : Forces 13 101 13 [1,6,9,8,11,0,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step328971 : Forces 13 101 13 [1,6,9,8,11,12,10,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step328972 : Forces 13 101 13 [1,6,9,8,11,0,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step328973 : Forces 13 101 13 [1,6,9,8,11,0,10,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233817 : Forces 13 101 12 [1,6,9,8,11,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328971⟩, True.intro⟩, step328972⟩, True.intro⟩, step328973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328974 : Forces 13 101 13 [1,6,9,8,0,11,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step328975 : Forces 13 101 13 [1,6,9,8,12,11,10,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step328976 : Forces 13 101 13 [1,6,9,8,0,11,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step328977 : Forces 13 101 13 [1,6,9,8,0,11,10,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233818 : Forces 13 101 12 [1,6,9,8,0,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328975⟩, True.intro⟩, True.intro⟩, step328976⟩, True.intro⟩, step328977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233819 : Forces 13 101 12 [1,6,9,8,0,0,10,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step233820 : Forces 13 101 12 [1,6,9,8,0,0,10,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152898 : Forces 13 101 11 [1,6,9,8,0,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233817⟩, step233818⟩, True.intro⟩, step233819⟩, True.intro⟩, step233820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233821 : Forces 13 101 12 [1,6,9,8,0,0,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step328978 : Forces 13 101 13 [1,6,9,8,11,0,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step328979 : Forces 13 101 13 [1,6,9,8,11,12,0,10,4,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step394551 : Forces 13 101 14 [1,6,9,8,11,0,12,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step394552 : Forces 13 101 14 [1,6,9,8,11,13,12,10,4,0,3,2] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step394553 : Forces 13 101 14 [1,6,9,8,11,0,12,10,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step328980 : Forces 13 101 13 [1,6,9,8,11,0,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328981 : Forces 13 101 13 [1,6,9,8,11,0,0,10,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233822 : Forces 13 101 12 [1,6,9,8,11,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step328978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328979⟩, step328980⟩, True.intro⟩, True.intro⟩, step328981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328982 : Forces 13 101 13 [1,6,9,8,0,11,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step328983 : Forces 13 101 13 [1,6,9,8,12,11,0,10,4,0,3,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step328984 : Forces 13 101 13 [1,6,9,8,0,11,12,10,4,0,3,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step328985 : Forces 13 101 13 [1,6,9,8,0,11,0,10,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233823 : Forces 13 101 12 [1,6,9,8,0,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step328982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328983⟩, True.intro⟩, step328984⟩, True.intro⟩, True.intro⟩, step328985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328986 : Forces 13 101 13 [1,6,9,8,0,0,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step394554 : Forces 13 101 14 [1,6,9,8,12,0,11,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step394555 : Forces 13 101 14 [1,6,9,8,12,13,11,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step394556 : Forces 13 101 14 [1,6,9,8,12,0,11,10,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step328987 : Forces 13 101 13 [1,6,9,8,12,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328988 : Forces 13 101 13 [1,6,9,8,0,12,11,10,4,0,3,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step328989 : Forces 13 101 13 [1,6,9,8,0,0,11,10,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step233824 : Forces 13 101 12 [1,6,9,8,0,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step328986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328987⟩, step328988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233825 : Forces 13 101 12 [1,6,9,8,0,0,0,10,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152899 : Forces 13 101 11 [1,6,9,8,0,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step233821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233822⟩, step233823⟩, step233824⟩, True.intro⟩, True.intro⟩, step233825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152900 : Forces 13 101 11 [1,6,9,8,0,0,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89962 : Forces 13 101 10 [1,6,9,8,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152896⟩, step152897⟩, step152898⟩, step152899⟩, True.intro⟩, step152900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152901 : Forces 13 101 11 [1,6,0,8,9,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step152902 : Forces 13 101 11 [1,6,10,8,9,0,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step233826 : Forces 13 101 12 [1,6,0,8,9,10,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step233827 : Forces 13 101 12 [1,6,11,8,9,10,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step328990 : Forces 13 101 13 [1,6,0,8,9,10,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step328991 : Forces 13 101 13 [1,6,12,8,9,10,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step328992 : Forces 13 101 13 [1,6,0,8,9,10,11,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step328993 : Forces 13 101 13 [1,6,0,8,9,10,11,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233828 : Forces 13 101 12 [1,6,0,8,9,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328992⟩, True.intro⟩, step328993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328994 : Forces 13 101 13 [1,6,0,8,9,10,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step328995 : Forces 13 101 13 [1,6,12,8,9,10,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step328996 : Forces 13 101 13 [1,6,0,8,9,10,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step328997 : Forces 13 101 13 [1,6,0,8,9,10,0,11,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233829 : Forces 13 101 12 [1,6,0,8,9,10,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step328994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328996⟩, True.intro⟩, True.intro⟩, step328997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233830 : Forces 13 101 12 [1,6,0,8,9,10,0,0,4,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x133c739820c6)] ?_
  decide +kernel

theorem step152903 : Forces 13 101 11 [1,6,0,8,9,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233828⟩, step233829⟩, True.intro⟩, step233830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233831 : Forces 13 101 12 [1,6,0,8,9,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step233832 : Forces 13 101 12 [1,6,11,8,9,0,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step328998 : Forces 13 101 13 [1,6,0,8,9,11,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step328999 : Forces 13 101 13 [1,6,12,8,9,11,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step394557 : Forces 13 101 14 [1,6,0,8,9,11,10,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394558 : Forces 13 101 14 [1,6,13,8,9,11,10,12,4,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step394559 : Forces 13 101 14 [1,6,0,8,9,11,10,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step329000 : Forces 13 101 13 [1,6,0,8,9,11,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329001 : Forces 13 101 13 [1,6,0,8,9,11,10,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233833 : Forces 13 101 12 [1,6,0,8,9,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step328998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329000⟩, True.intro⟩, step329001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329002 : Forces 13 101 13 [1,6,0,8,9,0,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step394560 : Forces 13 101 14 [1,6,12,8,9,0,10,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428414 : Forces 13 101 15 [1,6,12,8,9,13,10,11,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step428415 : Forces 13 101 15 [1,6,12,8,9,13,10,11,4,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step394561 : Forces 13 101 14 [1,6,12,8,9,13,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step428414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394562 : Forces 13 101 14 [1,6,12,8,9,0,10,11,4,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step329003 : Forces 13 101 13 [1,6,12,8,9,0,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329004 : Forces 13 101 13 [1,6,0,8,9,12,10,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329005 : Forces 13 101 13 [1,6,0,8,9,0,10,11,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233834 : Forces 13 101 12 [1,6,0,8,9,0,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329003⟩, True.intro⟩, True.intro⟩, step329004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233835 : Forces 13 101 12 [1,6,0,8,9,0,10,0,4,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step152904 : Forces 13 101 11 [1,6,0,8,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233832⟩, True.intro⟩, True.intro⟩, step233833⟩, True.intro⟩, step233834⟩, True.intro⟩, step233835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233836 : Forces 13 101 12 [1,6,0,8,9,0,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step233837 : Forces 13 101 12 [1,6,11,8,9,0,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step329006 : Forces 13 101 13 [1,6,0,8,9,11,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329007 : Forces 13 101 13 [1,6,12,8,9,11,0,10,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step394563 : Forces 13 101 14 [1,6,0,8,9,11,12,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394564 : Forces 13 101 14 [1,6,13,8,9,11,12,10,4,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step394565 : Forces 13 101 14 [1,6,0,8,9,11,12,10,4,13,3,2] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step329008 : Forces 13 101 13 [1,6,0,8,9,11,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329009 : Forces 13 101 13 [1,6,0,8,9,11,0,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233838 : Forces 13 101 12 [1,6,0,8,9,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329008⟩, True.intro⟩, True.intro⟩, step329009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329010 : Forces 13 101 13 [1,6,0,8,9,0,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step394566 : Forces 13 101 14 [1,6,12,8,9,0,11,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step443044 : Forces 13 101 16 [1,6,12,8,9,13,11,10,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step443045 : Forces 13 101 16 [1,6,12,8,9,13,11,10,4,15,3,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step428416 : Forces 13 101 15 [1,6,12,8,9,13,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step443044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394567 : Forces 13 101 14 [1,6,12,8,9,13,11,10,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step428416
  decide +kernel

theorem step394568 : Forces 13 101 14 [1,6,12,8,9,0,11,10,4,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step329011 : Forces 13 101 13 [1,6,12,8,9,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329012 : Forces 13 101 13 [1,6,0,8,9,12,11,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329013 : Forces 13 101 13 [1,6,0,8,9,0,11,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233839 : Forces 13 101 12 [1,6,0,8,9,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329011⟩, True.intro⟩, True.intro⟩, step329012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233840 : Forces 13 101 12 [1,6,0,8,9,0,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152905 : Forces 13 101 11 [1,6,0,8,9,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step233836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233837⟩, True.intro⟩, True.intro⟩, step233838⟩, step233839⟩, True.intro⟩, True.intro⟩, step233840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152906 : Forces 13 101 11 [1,6,0,8,9,0,0,0,4,10,3,2] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step89963 : Forces 13 101 10 [1,6,0,8,9,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152902⟩, True.intro⟩, True.intro⟩, step152903⟩, step152904⟩, step152905⟩, True.intro⟩, step152906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152907 : Forces 13 101 11 [1,6,0,8,0,9,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step233841 : Forces 13 101 12 [1,6,10,8,0,9,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step329014 : Forces 13 101 13 [1,6,10,8,11,9,0,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step394569 : Forces 13 101 14 [1,6,10,8,11,9,12,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394570 : Forces 13 101 14 [1,6,10,8,11,9,12,13,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step394571 : Forces 13 101 14 [1,6,10,8,11,9,12,0,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step329015 : Forces 13 101 13 [1,6,10,8,11,9,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394570⟩, True.intro⟩, step394571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329016 : Forces 13 101 13 [1,6,10,8,11,9,0,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step329017 : Forces 13 101 13 [1,6,10,8,11,9,0,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233842 : Forces 13 101 12 [1,6,10,8,11,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329015⟩, step329016⟩, True.intro⟩, step329017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329018 : Forces 13 101 13 [1,6,10,8,0,9,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329019 : Forces 13 101 13 [1,6,10,8,12,9,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step329020 : Forces 13 101 13 [1,6,10,8,0,9,11,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step329021 : Forces 13 101 13 [1,6,10,8,0,9,11,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233843 : Forces 13 101 12 [1,6,10,8,0,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329019⟩, True.intro⟩, True.intro⟩, step329020⟩, True.intro⟩, step329021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329022 : Forces 13 101 13 [1,6,10,8,0,9,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step394572 : Forces 13 101 14 [1,6,10,8,12,9,0,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step394573 : Forces 13 101 14 [1,6,10,8,12,9,13,11,4,0,3,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step394574 : Forces 13 101 14 [1,6,10,8,12,9,0,11,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step329023 : Forces 13 101 13 [1,6,10,8,12,9,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394573⟩, True.intro⟩, True.intro⟩, step394574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394575 : Forces 13 101 14 [1,6,10,8,0,9,12,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step394576 : Forces 13 101 14 [1,6,10,8,13,9,12,11,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step394577 : Forces 13 101 14 [1,6,10,8,0,9,12,11,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step329024 : Forces 13 101 13 [1,6,10,8,0,9,12,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329025 : Forces 13 101 13 [1,6,10,8,0,9,0,11,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233844 : Forces 13 101 12 [1,6,10,8,0,9,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329023⟩, True.intro⟩, step329024⟩, True.intro⟩, True.intro⟩, step329025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233845 : Forces 13 101 12 [1,6,10,8,0,9,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152908 : Forces 13 101 11 [1,6,10,8,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233842⟩, True.intro⟩, step233843⟩, step233844⟩, True.intro⟩, step233845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233846 : Forces 13 101 12 [1,6,0,8,10,9,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step233847 : Forces 13 101 12 [1,6,11,8,10,9,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step329026 : Forces 13 101 13 [1,6,0,8,10,9,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329027 : Forces 13 101 13 [1,6,12,8,10,9,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step329028 : Forces 13 101 13 [1,6,0,8,10,9,11,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step329029 : Forces 13 101 13 [1,6,0,8,10,9,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step233848 : Forces 13 101 12 [1,6,0,8,10,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329028⟩, True.intro⟩, step329029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329030 : Forces 13 101 13 [1,6,0,8,10,9,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329031 : Forces 13 101 13 [1,6,12,8,10,9,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step329032 : Forces 13 101 13 [1,6,0,8,10,9,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step329033 : Forces 13 101 13 [1,6,0,8,10,9,0,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233849 : Forces 13 101 12 [1,6,0,8,10,9,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329032⟩, True.intro⟩, True.intro⟩, step329033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233850 : Forces 13 101 12 [1,6,0,8,10,9,0,0,4,11,3,2] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step152909 : Forces 13 101 11 [1,6,0,8,10,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233848⟩, step233849⟩, True.intro⟩, step233850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233851 : Forces 13 101 12 [1,6,0,8,0,9,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step233852 : Forces 13 101 12 [1,6,11,8,0,9,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step233853 : Forces 13 101 12 [1,6,0,8,11,9,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step329034 : Forces 13 101 13 [1,6,0,8,0,9,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329035 : Forces 13 101 13 [1,6,12,8,0,9,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step329036 : Forces 13 101 13 [1,6,0,8,12,9,10,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329037 : Forces 13 101 13 [1,6,0,8,0,9,10,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233854 : Forces 13 101 12 [1,6,0,8,0,9,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329035⟩, True.intro⟩, step329036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233855 : Forces 13 101 12 [1,6,0,8,0,9,10,0,4,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step152910 : Forces 13 101 11 [1,6,0,8,0,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233852⟩, True.intro⟩, step233853⟩, True.intro⟩, True.intro⟩, step233854⟩, True.intro⟩, step233855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233856 : Forces 13 101 12 [1,6,0,8,0,9,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step329038 : Forces 13 101 13 [1,6,11,8,0,9,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step394578 : Forces 13 101 14 [1,6,11,8,12,9,0,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step443046 : Forces 13 101 16 [1,6,11,8,12,9,13,10,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step443047 : Forces 13 101 16 [1,6,11,8,12,9,13,10,4,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step428417 : Forces 13 101 15 [1,6,11,8,12,9,13,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step443046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394579 : Forces 13 101 14 [1,6,11,8,12,9,13,10,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step428417
  decide +kernel

theorem step394580 : Forces 13 101 14 [1,6,11,8,12,9,0,10,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step329039 : Forces 13 101 13 [1,6,11,8,12,9,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394579⟩, True.intro⟩, True.intro⟩, step394580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329040 : Forces 13 101 13 [1,6,11,8,0,9,12,10,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step329041 : Forces 13 101 13 [1,6,11,8,0,9,0,10,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233857 : Forces 13 101 12 [1,6,11,8,0,9,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329039⟩, True.intro⟩, step329040⟩, True.intro⟩, True.intro⟩, step329041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329042 : Forces 13 101 13 [1,6,0,8,11,9,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329043 : Forces 13 101 13 [1,6,12,8,11,9,0,10,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step394581 : Forces 13 101 14 [1,6,0,8,11,9,12,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394582 : Forces 13 101 14 [1,6,13,8,11,9,12,10,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step394583 : Forces 13 101 14 [1,6,0,8,11,9,12,10,4,13,3,2] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step329044 : Forces 13 101 13 [1,6,0,8,11,9,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329045 : Forces 13 101 13 [1,6,0,8,11,9,0,10,4,12,3,2] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step233858 : Forces 13 101 12 [1,6,0,8,11,9,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329044⟩, True.intro⟩, True.intro⟩, step329045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329046 : Forces 13 101 13 [1,6,0,8,0,9,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329047 : Forces 13 101 13 [1,6,12,8,0,9,11,10,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step329048 : Forces 13 101 13 [1,6,0,8,12,9,11,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329049 : Forces 13 101 13 [1,6,0,8,0,9,11,10,4,12,3,2] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step233859 : Forces 13 101 12 [1,6,0,8,0,9,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329047⟩, True.intro⟩, step329048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233860 : Forces 13 101 12 [1,6,0,8,0,9,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152911 : Forces 13 101 11 [1,6,0,8,0,9,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step233856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233857⟩, True.intro⟩, step233858⟩, True.intro⟩, step233859⟩, True.intro⟩, True.intro⟩, step233860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152912 : Forces 13 101 11 [1,6,0,8,0,9,0,0,4,10,3,2] [] Required := by
  refine priced 33 [(2,p 0x65320e61e314824418820c2),(5,p 0x4d11ce61a314824318818c2),(1,p 0x99e39cc34529018c6)] ?_
  decide +kernel

theorem step89964 : Forces 13 101 10 [1,6,0,8,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152908⟩, True.intro⟩, step152909⟩, True.intro⟩, step152910⟩, step152911⟩, True.intro⟩, step152912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152913 : Forces 13 101 11 [1,6,0,8,0,0,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step233861 : Forces 13 101 12 [1,6,10,8,0,0,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step329050 : Forces 13 101 13 [1,6,10,8,11,0,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step394584 : Forces 13 101 14 [1,6,10,8,11,12,9,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394585 : Forces 13 101 14 [1,6,10,8,11,12,9,13,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step394586 : Forces 13 101 14 [1,6,10,8,11,12,9,0,4,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step329051 : Forces 13 101 13 [1,6,10,8,11,12,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394585⟩, True.intro⟩, step394586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329052 : Forces 13 101 13 [1,6,10,8,11,0,9,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step329053 : Forces 13 101 13 [1,6,10,8,11,0,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233862 : Forces 13 101 12 [1,6,10,8,11,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329051⟩, True.intro⟩, step329052⟩, True.intro⟩, step329053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329054 : Forces 13 101 13 [1,6,10,8,0,11,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329055 : Forces 13 101 13 [1,6,10,8,12,11,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step329056 : Forces 13 101 13 [1,6,10,8,0,11,9,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step329057 : Forces 13 101 13 [1,6,10,8,0,11,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233863 : Forces 13 101 12 [1,6,10,8,0,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329055⟩, True.intro⟩, True.intro⟩, step329056⟩, True.intro⟩, step329057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233864 : Forces 13 101 12 [1,6,10,8,0,0,9,11,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step233865 : Forces 13 101 12 [1,6,10,8,0,0,9,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152914 : Forces 13 101 11 [1,6,10,8,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233862⟩, step233863⟩, True.intro⟩, step233864⟩, True.intro⟩, step233865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233866 : Forces 13 101 12 [1,6,0,8,10,0,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step233867 : Forces 13 101 12 [1,6,11,8,10,0,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step329058 : Forces 13 101 13 [1,6,0,8,10,11,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329059 : Forces 13 101 13 [1,6,12,8,10,11,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step329060 : Forces 13 101 13 [1,6,0,8,10,11,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329061 : Forces 13 101 13 [1,6,0,8,10,11,9,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step233868 : Forces 13 101 12 [1,6,0,8,10,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329060⟩, True.intro⟩, step329061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329062 : Forces 13 101 13 [1,6,0,8,10,0,9,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329063 : Forces 13 101 13 [1,6,12,8,10,0,9,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step394587 : Forces 13 101 14 [1,6,0,8,10,12,9,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394588 : Forces 13 101 14 [1,6,13,8,10,12,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step394589 : Forces 13 101 14 [1,6,0,8,10,12,9,11,4,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step329064 : Forces 13 101 13 [1,6,0,8,10,12,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329065 : Forces 13 101 13 [1,6,0,8,10,0,9,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233869 : Forces 13 101 12 [1,6,0,8,10,0,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329063⟩, True.intro⟩, True.intro⟩, step329064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233870 : Forces 13 101 12 [1,6,0,8,10,0,9,0,4,11,3,2] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step152915 : Forces 13 101 11 [1,6,0,8,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233867⟩, True.intro⟩, True.intro⟩, step233868⟩, True.intro⟩, step233869⟩, True.intro⟩, step233870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233871 : Forces 13 101 12 [1,6,0,8,0,10,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step233872 : Forces 13 101 12 [1,6,11,8,0,10,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step233873 : Forces 13 101 12 [1,6,0,8,11,10,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step329066 : Forces 13 101 13 [1,6,0,8,0,10,9,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329067 : Forces 13 101 13 [1,6,12,8,0,10,9,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step329068 : Forces 13 101 13 [1,6,0,8,12,10,9,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step329069 : Forces 13 101 13 [1,6,0,8,0,10,9,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233874 : Forces 13 101 12 [1,6,0,8,0,10,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329067⟩, True.intro⟩, step329068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233875 : Forces 13 101 12 [1,6,0,8,0,10,9,0,4,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step152916 : Forces 13 101 11 [1,6,0,8,0,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233872⟩, True.intro⟩, step233873⟩, True.intro⟩, True.intro⟩, step233874⟩, True.intro⟩, step233875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233876 : Forces 13 101 12 [1,6,0,8,0,0,9,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step233877 : Forces 13 101 12 [1,6,11,8,0,0,9,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step233878 : Forces 13 101 12 [1,6,0,8,11,0,9,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step329070 : Forces 13 101 13 [1,6,0,8,0,11,9,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329071 : Forces 13 101 13 [1,6,12,8,0,11,9,10,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step329072 : Forces 13 101 13 [1,6,0,8,12,11,9,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step329073 : Forces 13 101 13 [1,6,0,8,0,11,9,10,4,12,3,2] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step233879 : Forces 13 101 12 [1,6,0,8,0,11,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329071⟩, True.intro⟩, step329072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233880 : Forces 13 101 12 [1,6,0,8,0,0,9,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152917 : Forces 13 101 11 [1,6,0,8,0,0,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step233876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233877⟩, True.intro⟩, step233878⟩, step233879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152918 : Forces 13 101 11 [1,6,0,8,0,0,9,0,4,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c79a294824318818c2),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step89965 : Forces 13 101 10 [1,6,0,8,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152914⟩, True.intro⟩, step152915⟩, step152916⟩, True.intro⟩, step152917⟩, True.intro⟩, step152918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152919 : Forces 13 101 11 [1,6,0,8,0,0,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step233881 : Forces 13 101 12 [1,6,10,8,0,0,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step329074 : Forces 13 101 13 [1,6,10,8,11,0,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step428418 : Forces 13 101 15 [1,6,10,8,11,12,0,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428419 : Forces 13 101 15 [1,6,10,8,11,12,14,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step428420 : Forces 13 101 15 [1,6,10,8,11,12,0,9,4,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step394590 : Forces 13 101 14 [1,6,10,8,11,12,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428419⟩, True.intro⟩, True.intro⟩, step428420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329075 : Forces 13 101 13 [1,6,10,8,11,12,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394590
  decide +kernel

theorem step329076 : Forces 13 101 13 [1,6,10,8,11,0,12,9,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step329077 : Forces 13 101 13 [1,6,10,8,11,0,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233882 : Forces 13 101 12 [1,6,10,8,11,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329075⟩, step329076⟩, True.intro⟩, True.intro⟩, step329077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329078 : Forces 13 101 13 [1,6,10,8,0,11,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428421 : Forces 13 101 15 [1,6,10,8,12,11,0,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428422 : Forces 13 101 15 [1,6,10,8,12,11,14,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step428423 : Forces 13 101 15 [1,6,10,8,12,11,0,9,4,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step394591 : Forces 13 101 14 [1,6,10,8,12,11,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428422⟩, True.intro⟩, True.intro⟩, step428423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329079 : Forces 13 101 13 [1,6,10,8,12,11,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394591
  decide +kernel

theorem step329080 : Forces 13 101 13 [1,6,10,8,0,11,12,9,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step329081 : Forces 13 101 13 [1,6,10,8,0,11,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233883 : Forces 13 101 12 [1,6,10,8,0,11,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329079⟩, True.intro⟩, step329080⟩, True.intro⟩, True.intro⟩, step329081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233884 : Forces 13 101 12 [1,6,10,8,0,0,11,9,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step233885 : Forces 13 101 12 [1,6,10,8,0,0,0,9,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152920 : Forces 13 101 11 [1,6,10,8,0,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step233881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233882⟩, step233883⟩, step233884⟩, True.intro⟩, True.intro⟩, step233885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233886 : Forces 13 101 12 [1,6,0,8,10,0,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step233887 : Forces 13 101 12 [1,6,11,8,10,0,0,9,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step329082 : Forces 13 101 13 [1,6,0,8,10,11,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329083 : Forces 13 101 13 [1,6,12,8,10,11,0,9,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step329084 : Forces 13 101 13 [1,6,0,8,10,11,12,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329085 : Forces 13 101 13 [1,6,0,8,10,11,0,9,4,12,3,2] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step233888 : Forces 13 101 12 [1,6,0,8,10,11,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329084⟩, True.intro⟩, True.intro⟩, step329085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329086 : Forces 13 101 13 [1,6,0,8,10,0,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329087 : Forces 13 101 13 [1,6,12,8,10,0,11,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step428424 : Forces 13 101 15 [1,6,0,8,10,12,11,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428425 : Forces 13 101 15 [1,6,14,8,10,12,11,9,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step428426 : Forces 13 101 15 [1,6,0,8,10,12,11,9,4,14,3,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step394592 : Forces 13 101 14 [1,6,0,8,10,12,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329088 : Forces 13 101 13 [1,6,0,8,10,12,11,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394592
  decide +kernel

theorem step329089 : Forces 13 101 13 [1,6,0,8,10,0,11,9,4,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step233889 : Forces 13 101 12 [1,6,0,8,10,0,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329087⟩, True.intro⟩, True.intro⟩, step329088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233890 : Forces 13 101 12 [1,6,0,8,10,0,0,9,4,11,3,2] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step152921 : Forces 13 101 11 [1,6,0,8,10,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step233886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233887⟩, True.intro⟩, True.intro⟩, step233888⟩, step233889⟩, True.intro⟩, True.intro⟩, step233890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233891 : Forces 13 101 12 [1,6,0,8,0,10,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step329090 : Forces 13 101 13 [1,6,11,8,0,10,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428427 : Forces 13 101 15 [1,6,11,8,12,10,0,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428428 : Forces 13 101 15 [1,6,11,8,12,10,14,9,4,0,3,2] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step428429 : Forces 13 101 15 [1,6,11,8,12,10,0,9,4,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step394593 : Forces 13 101 14 [1,6,11,8,12,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428428⟩, True.intro⟩, True.intro⟩, step428429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329091 : Forces 13 101 13 [1,6,11,8,12,10,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394593
  decide +kernel

theorem step329092 : Forces 13 101 13 [1,6,11,8,0,10,12,9,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step329093 : Forces 13 101 13 [1,6,11,8,0,10,0,9,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233892 : Forces 13 101 12 [1,6,11,8,0,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329091⟩, True.intro⟩, step329092⟩, True.intro⟩, True.intro⟩, step329093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329094 : Forces 13 101 13 [1,6,0,8,11,10,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329095 : Forces 13 101 13 [1,6,12,8,11,10,0,9,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step329096 : Forces 13 101 13 [1,6,0,8,11,10,12,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329097 : Forces 13 101 13 [1,6,0,8,11,10,0,9,4,12,3,2] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step233893 : Forces 13 101 12 [1,6,0,8,11,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329096⟩, True.intro⟩, True.intro⟩, step329097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329098 : Forces 13 101 13 [1,6,0,8,0,10,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329099 : Forces 13 101 13 [1,6,12,8,0,10,11,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step329100 : Forces 13 101 13 [1,6,0,8,12,10,11,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step329101 : Forces 13 101 13 [1,6,0,8,0,10,11,9,4,12,3,2] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step233894 : Forces 13 101 12 [1,6,0,8,0,10,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329099⟩, True.intro⟩, step329100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233895 : Forces 13 101 12 [1,6,0,8,0,10,0,9,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step152922 : Forces 13 101 11 [1,6,0,8,0,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step233891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233892⟩, True.intro⟩, step233893⟩, True.intro⟩, step233894⟩, True.intro⟩, True.intro⟩, step233895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233896 : Forces 13 101 12 [1,6,0,8,0,0,10,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step233897 : Forces 13 101 12 [1,6,11,8,0,0,10,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step233898 : Forces 13 101 12 [1,6,0,8,11,0,10,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step329102 : Forces 13 101 13 [1,6,0,8,0,11,10,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step329103 : Forces 13 101 13 [1,6,12,8,0,11,10,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step329104 : Forces 13 101 13 [1,6,0,8,12,11,10,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step329105 : Forces 13 101 13 [1,6,0,8,0,11,10,9,4,12,3,2] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step233899 : Forces 13 101 12 [1,6,0,8,0,11,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329103⟩, True.intro⟩, step329104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233900 : Forces 13 101 12 [1,6,0,8,0,0,10,9,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step152923 : Forces 13 101 11 [1,6,0,8,0,0,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step233896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233897⟩, True.intro⟩, step233898⟩, step233899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152924 : Forces 13 101 11 [1,6,0,8,0,0,0,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89966 : Forces 13 101 10 [1,6,0,8,0,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step152919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152920⟩, True.intro⟩, step152921⟩, step152922⟩, step152923⟩, True.intro⟩, True.intro⟩, step152924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89967 : Forces 13 101 10 [1,6,0,8,0,0,0,0,4,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0xca689e31482c418820c2),(1053,p 0x9a279a314824418820c2),(2632,p 0x2279a294a)] ?_
  decide +kernel

theorem step43298 : Forces 13 101 9 [1,6,0,8,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step89961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89962⟩, True.intro⟩, step89963⟩, step89964⟩, step89965⟩, step89966⟩, True.intro⟩, step89967⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
