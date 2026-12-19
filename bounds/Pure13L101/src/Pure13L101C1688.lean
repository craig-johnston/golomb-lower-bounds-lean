import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43110 : Forces 13 101 9 [1,0,0,6,0,0,7,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step152497 : Forces 13 101 11 [1,8,0,6,0,0,7,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step327958 : Forces 13 101 13 [1,8,10,6,0,0,7,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step327959 : Forces 13 101 13 [1,8,10,6,12,0,7,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step327960 : Forces 13 101 13 [1,8,10,6,0,12,7,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step327961 : Forces 13 101 13 [1,8,10,6,0,0,7,4,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step327962 : Forces 13 101 13 [1,8,10,6,0,0,7,4,0,12,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c94a08962948),(1,p 0x4c94a06962948)] ?_
  decide +kernel

theorem step233104 : Forces 13 101 12 [1,8,10,6,0,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327959⟩, step327960⟩, True.intro⟩, True.intro⟩, step327961⟩, step327962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152498 : Forces 13 101 11 [1,8,10,6,0,0,7,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step233104
  decide +kernel

theorem step327963 : Forces 13 101 13 [1,8,0,6,10,0,7,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step393808 : Forces 13 101 14 [1,8,12,6,10,0,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step393809 : Forces 13 101 14 [1,8,12,6,10,13,7,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step428027 : Forces 13 101 15 [1,8,12,6,10,0,7,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428028 : Forces 13 101 15 [1,8,12,6,10,14,7,4,13,0,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step428029 : Forces 13 101 15 [1,8,12,6,10,0,7,4,13,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step393810 : Forces 13 101 14 [1,8,12,6,10,0,7,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step428027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393811 : Forces 13 101 14 [1,8,12,6,10,0,7,4,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step327964 : Forces 13 101 13 [1,8,12,6,10,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393809⟩, True.intro⟩, True.intro⟩, step393810⟩, step393811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393812 : Forces 13 101 14 [1,8,0,6,10,12,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step393813 : Forces 13 101 14 [1,8,13,6,10,12,7,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step428030 : Forces 13 101 15 [1,8,0,6,10,12,7,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428031 : Forces 13 101 15 [1,8,14,6,10,12,7,4,13,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step428032 : Forces 13 101 15 [1,8,0,6,10,12,7,4,13,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step393814 : Forces 13 101 14 [1,8,0,6,10,12,7,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step428030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393815 : Forces 13 101 14 [1,8,0,6,10,12,7,4,0,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step327965 : Forces 13 101 13 [1,8,0,6,10,12,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393814⟩, step393815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327966 : Forces 13 101 13 [1,8,0,6,10,0,7,4,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step393816 : Forces 13 101 14 [1,8,0,6,10,0,7,4,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step428033 : Forces 13 101 15 [1,8,13,6,10,0,7,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step428034 : Forces 13 101 15 [1,8,13,6,10,14,7,4,0,12,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step428035 : Forces 13 101 15 [1,8,13,6,10,0,7,4,14,12,3,2] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step393817 : Forces 13 101 14 [1,8,13,6,10,0,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step428033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428034⟩, True.intro⟩, True.intro⟩, step428035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428036 : Forces 13 101 15 [1,8,0,6,10,13,7,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428037 : Forces 13 101 15 [1,8,14,6,10,13,7,4,0,12,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step428038 : Forces 13 101 15 [1,8,0,6,10,13,7,4,14,12,3,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step393818 : Forces 13 101 14 [1,8,0,6,10,13,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step428036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393819 : Forces 13 101 14 [1,8,0,6,10,0,7,4,13,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step327967 : Forces 13 101 13 [1,8,0,6,10,0,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step393816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393817⟩, True.intro⟩, True.intro⟩, step393818⟩, True.intro⟩, True.intro⟩, step393819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233105 : Forces 13 101 12 [1,8,0,6,10,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327964⟩, True.intro⟩, True.intro⟩, step327965⟩, True.intro⟩, True.intro⟩, step327966⟩, step327967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152499 : Forces 13 101 11 [1,8,0,6,10,0,7,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step233105
  decide +kernel

theorem step327968 : Forces 13 101 13 [1,8,0,6,0,10,7,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step327969 : Forces 13 101 13 [1,8,12,6,0,10,7,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step393820 : Forces 13 101 14 [1,8,0,6,12,10,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step393821 : Forces 13 101 14 [1,8,13,6,12,10,7,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step393822 : Forces 13 101 14 [1,8,0,6,12,10,7,4,13,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step393823 : Forces 13 101 14 [1,8,0,6,12,10,7,4,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step327970 : Forces 13 101 13 [1,8,0,6,12,10,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393822⟩, step393823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393824 : Forces 13 101 14 [1,8,0,6,0,10,7,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393825 : Forces 13 101 14 [1,8,13,6,0,10,7,4,12,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step393826 : Forces 13 101 14 [1,8,0,6,13,10,7,4,12,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step393827 : Forces 13 101 14 [1,8,0,6,0,10,7,4,12,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step327971 : Forces 13 101 13 [1,8,0,6,0,10,7,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step393824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393825⟩, True.intro⟩, step393826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327972 : Forces 13 101 13 [1,8,0,6,0,10,7,4,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233106 : Forces 13 101 12 [1,8,0,6,0,10,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327969⟩, True.intro⟩, step327970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327971⟩, step327972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152500 : Forces 13 101 11 [1,8,0,6,0,10,7,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step233106
  decide +kernel

theorem step327973 : Forces 13 101 13 [1,8,0,6,0,0,7,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step327974 : Forces 13 101 13 [1,8,12,6,0,0,7,4,10,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step327975 : Forces 13 101 13 [1,8,0,6,12,0,7,4,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step393828 : Forces 13 101 14 [1,8,0,6,0,12,7,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393829 : Forces 13 101 14 [1,8,13,6,0,12,7,4,10,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step393830 : Forces 13 101 14 [1,8,0,6,13,12,7,4,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step393831 : Forces 13 101 14 [1,8,0,6,0,12,7,4,10,13,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step327976 : Forces 13 101 13 [1,8,0,6,0,12,7,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393829⟩, True.intro⟩, step393830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327977 : Forces 13 101 13 [1,8,0,6,0,0,7,4,10,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step233107 : Forces 13 101 12 [1,8,0,6,0,0,7,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327974⟩, True.intro⟩, step327975⟩, step327976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152501 : Forces 13 101 11 [1,8,0,6,0,0,7,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step233107
  decide +kernel

theorem step327978 : Forces 13 101 13 [1,8,0,6,0,0,7,4,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step428039 : Forces 13 101 15 [1,8,12,6,0,0,7,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step428040 : Forces 13 101 15 [1,8,12,6,14,0,7,4,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step428041 : Forces 13 101 15 [1,8,12,6,0,14,7,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step428042 : Forces 13 101 15 [1,8,12,6,0,0,7,4,14,10,3,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step393832 : Forces 13 101 14 [1,8,12,6,0,0,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step428039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428040⟩, step428041⟩, True.intro⟩, True.intro⟩, step428042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327979 : Forces 13 101 13 [1,8,12,6,0,0,7,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393832
  decide +kernel

theorem step428043 : Forces 13 101 15 [1,8,0,6,12,0,7,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448809 : Forces 13 101 17 [1,8,14,6,12,0,7,4,0,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448810 : Forces 13 101 17 [1,8,14,6,12,16,7,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step448811 : Forces 13 101 17 [1,8,14,6,12,0,7,4,16,10,3,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step442889 : Forces 13 101 16 [1,8,14,6,12,0,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step448809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448810⟩, True.intro⟩, True.intro⟩, step448811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428044 : Forces 13 101 15 [1,8,14,6,12,0,7,4,0,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442889
  decide +kernel

theorem step448812 : Forces 13 101 17 [1,8,0,6,12,14,7,4,0,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448813 : Forces 13 101 17 [1,8,16,6,12,14,7,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 8 25 ?_
  decide +kernel

theorem step448814 : Forces 13 101 17 [1,8,0,6,12,14,7,4,16,10,3,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step442890 : Forces 13 101 16 [1,8,0,6,12,14,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step448812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428045 : Forces 13 101 15 [1,8,0,6,12,14,7,4,0,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442890
  decide +kernel

theorem step428046 : Forces 13 101 15 [1,8,0,6,12,0,7,4,14,10,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step393833 : Forces 13 101 14 [1,8,0,6,12,0,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step428043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428044⟩, True.intro⟩, True.intro⟩, step428045⟩, True.intro⟩, True.intro⟩, step428046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327980 : Forces 13 101 13 [1,8,0,6,12,0,7,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393833
  decide +kernel

theorem step428047 : Forces 13 101 15 [1,8,0,6,0,12,7,4,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step428048 : Forces 13 101 15 [1,8,14,6,0,12,7,4,0,10,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step448815 : Forces 13 101 17 [1,8,0,6,14,12,7,4,0,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450422 : Forces 13 101 18 [1,8,16,6,14,12,7,4,0,10,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450423 : Forces 13 101 18 [1,8,16,6,14,12,7,4,17,10,3,2] [] Required := by
  refine collision 3 6 8 12 32 ?_
  decide +kernel

theorem step448816 : Forces 13 101 17 [1,8,16,6,14,12,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step450422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448817 : Forces 13 101 17 [1,8,0,6,14,12,7,4,16,10,3,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step442891 : Forces 13 101 16 [1,8,0,6,14,12,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step448815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428049 : Forces 13 101 15 [1,8,0,6,14,12,7,4,0,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442891
  decide +kernel

theorem step428050 : Forces 13 101 15 [1,8,0,6,0,12,7,4,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x2241482c418820c2)] ?_
  decide +kernel

theorem step393834 : Forces 13 101 14 [1,8,0,6,0,12,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step428047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428048⟩, True.intro⟩, step428049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327981 : Forces 13 101 13 [1,8,0,6,0,12,7,4,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step393834
  decide +kernel

theorem step327982 : Forces 13 101 13 [1,8,0,6,0,0,7,4,12,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step233108 : Forces 13 101 12 [1,8,0,6,0,0,7,4,0,10,3,2] [] Required := by
  refine splitGap ?_ step327978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327979⟩, True.intro⟩, step327980⟩, step327981⟩, True.intro⟩, True.intro⟩, step327982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152502 : Forces 13 101 11 [1,8,0,6,0,0,7,4,0,10,3,2] [] Required := by
  refine advance 6 8 ?_ step233108
  decide +kernel

theorem step89629 : Forces 13 101 10 [1,8,0,6,0,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152498⟩, True.intro⟩, step152499⟩, step152500⟩, True.intro⟩, True.intro⟩, step152501⟩, step152502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43111 : Forces 13 101 9 [1,8,0,6,0,0,7,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89629
  decide +kernel

theorem step89630 : Forces 13 101 10 [1,0,8,6,0,0,7,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step89631 : Forces 13 101 10 [1,9,8,6,0,0,7,4,0,0,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x32992940949c7962948)] ?_
  decide +kernel

theorem step152503 : Forces 13 101 11 [1,0,8,6,9,0,7,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step152504 : Forces 13 101 11 [1,10,8,6,9,0,7,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step152505 : Forces 13 101 11 [1,0,8,6,9,10,7,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step152506 : Forces 13 101 11 [1,0,8,6,9,0,7,4,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step152507 : Forces 13 101 11 [1,0,8,6,9,0,7,4,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step89632 : Forces 13 101 10 [1,0,8,6,9,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152505⟩, True.intro⟩, True.intro⟩, step152506⟩, step152507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152508 : Forces 13 101 11 [1,0,8,6,0,9,7,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step152509 : Forces 13 101 11 [1,10,8,6,0,9,7,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step152510 : Forces 13 101 11 [1,0,8,6,10,9,7,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step152511 : Forces 13 101 11 [1,0,8,6,0,9,7,4,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step152512 : Forces 13 101 11 [1,0,8,6,0,9,7,4,0,10,3,2] [] Required := by
  refine priced 10007 [(455,p 0x64c4a0624e312622414820a31a3082),(2727,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step89633 : Forces 13 101 10 [1,0,8,6,0,9,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152509⟩, True.intro⟩, True.intro⟩, step152510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152511⟩, step152512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89634 : Forces 13 101 10 [1,0,8,6,0,0,7,4,9,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c9a2394818a3162882),(834,p 0xd14a50a1082),(833,p 0x18c60a1082)] ?_
  decide +kernel

theorem step89635 : Forces 13 101 10 [1,0,8,6,0,0,7,4,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step43112 : Forces 13 101 9 [1,0,8,6,0,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89631⟩, True.intro⟩, True.intro⟩, step89632⟩, step89633⟩, True.intro⟩, True.intro⟩, step89634⟩, step89635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89636 : Forces 13 101 10 [1,0,0,6,8,0,7,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step327983 : Forces 13 101 13 [1,9,0,6,8,0,7,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step393835 : Forces 13 101 14 [1,9,12,6,8,0,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step393836 : Forces 13 101 14 [1,9,12,6,8,13,7,4,0,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step393837 : Forces 13 101 14 [1,9,12,6,8,0,7,4,13,0,3,2] [] Required := by
  refine priced 10004 [(217,p 0x19314918a40c51c99262883103986),(435,p 0x19314918a40c51c99062883103186),(218,p 0x19314918a40a51c99062883103186)] ?_
  decide +kernel

theorem step393838 : Forces 13 101 14 [1,9,12,6,8,0,7,4,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step327984 : Forces 13 101 13 [1,9,12,6,8,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393836⟩, True.intro⟩, True.intro⟩, step393837⟩, step393838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393839 : Forces 13 101 14 [1,9,0,6,8,12,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step393840 : Forces 13 101 14 [1,9,13,6,8,12,7,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step393841 : Forces 13 101 14 [1,9,0,6,8,12,7,4,13,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step442892 : Forces 13 101 16 [1,9,0,6,8,12,7,4,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442893 : Forces 13 101 16 [1,9,15,6,8,12,7,4,0,13,3,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step442894 : Forces 13 101 16 [1,9,0,6,8,12,7,4,15,13,3,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step428051 : Forces 13 101 15 [1,9,0,6,8,12,7,4,0,13,3,2] [] Required := by
  refine splitGap ?_ step442892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393842 : Forces 13 101 14 [1,9,0,6,8,12,7,4,0,13,3,2] [] Required := by
  refine advance 3 5 ?_ step428051
  decide +kernel

theorem step327985 : Forces 13 101 13 [1,9,0,6,8,12,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393841⟩, step393842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327986 : Forces 13 101 13 [1,9,0,6,8,0,7,4,12,0,3,2] [] Required := by
  refine priced 9999 [(286,p 0xc98a48c520628e4c931441883c518828c2),(285,p 0xc98a48c520628e4c931441882c518828c2),(286,p 0xc98a48c5205a8e4c931441882c518828c2)] ?_
  decide +kernel

theorem step393843 : Forces 13 101 14 [1,9,0,6,8,0,7,4,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448818 : Forces 13 101 17 [1,9,13,6,8,0,7,4,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448819 : Forces 13 101 17 [1,9,13,6,8,16,7,4,0,12,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step448820 : Forces 13 101 17 [1,9,13,6,8,0,7,4,16,12,3,2] [] Required := by
  refine collision 1 4 8 10 28 ?_
  decide +kernel

theorem step442895 : Forces 13 101 16 [1,9,13,6,8,0,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step448818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448819⟩, True.intro⟩, True.intro⟩, step448820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428052 : Forces 13 101 15 [1,9,13,6,8,0,7,4,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442895
  decide +kernel

theorem step393844 : Forces 13 101 14 [1,9,13,6,8,0,7,4,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step428052
  decide +kernel

theorem step448821 : Forces 13 101 17 [1,9,0,6,8,13,7,4,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448822 : Forces 13 101 17 [1,9,16,6,8,13,7,4,0,12,3,2] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step448823 : Forces 13 101 17 [1,9,0,6,8,13,7,4,16,12,3,2] [] Required := by
  refine collision 4 7 8 10 28 ?_
  decide +kernel

theorem step442896 : Forces 13 101 16 [1,9,0,6,8,13,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step448821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428053 : Forces 13 101 15 [1,9,0,6,8,13,7,4,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442896
  decide +kernel

theorem step393845 : Forces 13 101 14 [1,9,0,6,8,13,7,4,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step428053
  decide +kernel

theorem step393846 : Forces 13 101 14 [1,9,0,6,8,0,7,4,13,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step327987 : Forces 13 101 13 [1,9,0,6,8,0,7,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step393843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393844⟩, True.intro⟩, True.intro⟩, step393845⟩, True.intro⟩, True.intro⟩, step393846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233109 : Forces 13 101 12 [1,9,0,6,8,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327984⟩, True.intro⟩, True.intro⟩, step327985⟩, True.intro⟩, True.intro⟩, step327986⟩, step327987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152513 : Forces 13 101 11 [1,9,0,6,8,0,7,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step233109
  decide +kernel

theorem step89637 : Forces 13 101 10 [1,9,0,6,8,0,7,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152513
  decide +kernel

theorem step152514 : Forces 13 101 11 [1,0,9,6,8,0,7,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step152515 : Forces 13 101 11 [1,10,9,6,8,0,7,4,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step152516 : Forces 13 101 11 [1,0,9,6,8,10,7,4,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step152517 : Forces 13 101 11 [1,0,9,6,8,0,7,4,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step152518 : Forces 13 101 11 [1,0,9,6,8,0,7,4,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step89638 : Forces 13 101 10 [1,0,9,6,8,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152516⟩, True.intro⟩, True.intro⟩, step152517⟩, step152518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89639 : Forces 13 101 10 [1,0,0,6,8,9,7,4,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step89640 : Forces 13 101 10 [1,0,0,6,8,0,7,4,9,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step89641 : Forces 13 101 10 [1,0,0,6,8,0,7,4,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step43113 : Forces 13 101 9 [1,0,0,6,8,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89637⟩, step89638⟩, True.intro⟩, True.intro⟩, step89639⟩, True.intro⟩, True.intro⟩, step89640⟩, step89641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89642 : Forces 13 101 10 [1,0,0,6,0,8,7,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step327988 : Forces 13 101 13 [1,9,0,6,0,8,7,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step393847 : Forces 13 101 14 [1,9,12,6,0,8,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step393848 : Forces 13 101 14 [1,9,12,6,13,8,7,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step428054 : Forces 13 101 15 [1,9,12,6,0,8,7,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step428055 : Forces 13 101 15 [1,9,12,6,14,8,7,4,13,0,3,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step428056 : Forces 13 101 15 [1,9,12,6,0,8,7,4,13,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step393849 : Forces 13 101 14 [1,9,12,6,0,8,7,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step428054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393850 : Forces 13 101 14 [1,9,12,6,0,8,7,4,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step327989 : Forces 13 101 13 [1,9,12,6,0,8,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393849⟩, step393850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393851 : Forces 13 101 14 [1,9,0,6,12,8,7,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step393852 : Forces 13 101 14 [1,9,13,6,12,8,7,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step393853 : Forces 13 101 14 [1,9,0,6,12,8,7,4,13,0,3,2] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step393854 : Forces 13 101 14 [1,9,0,6,12,8,7,4,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step327990 : Forces 13 101 13 [1,9,0,6,12,8,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393853⟩, step393854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393855 : Forces 13 101 14 [1,9,0,6,0,8,7,4,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393856 : Forces 13 101 14 [1,9,13,6,0,8,7,4,12,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step393857 : Forces 13 101 14 [1,9,0,6,13,8,7,4,12,0,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step393858 : Forces 13 101 14 [1,9,0,6,0,8,7,4,12,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step327991 : Forces 13 101 13 [1,9,0,6,0,8,7,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step393855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393856⟩, True.intro⟩, step393857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327992 : Forces 13 101 13 [1,9,0,6,0,8,7,4,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step233110 : Forces 13 101 12 [1,9,0,6,0,8,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step327988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step327989⟩, True.intro⟩, step327990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327991⟩, step327992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152519 : Forces 13 101 11 [1,9,0,6,0,8,7,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step233110
  decide +kernel

theorem step89643 : Forces 13 101 10 [1,9,0,6,0,8,7,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152519
  decide +kernel

theorem step89644 : Forces 13 101 10 [1,0,9,6,0,8,7,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step89645 : Forces 13 101 10 [1,0,0,6,9,8,7,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step89646 : Forces 13 101 10 [1,0,0,6,0,8,7,4,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89647 : Forces 13 101 10 [1,0,0,6,0,8,7,4,0,9,3,2] [] Required := by
  refine priced 10006 [(455,p 0xc98940c49c524c4482906922082),(909,p 0x4a5234529048a1082),(1818,p 0x12948529448a1082),(909,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step43114 : Forces 13 101 9 [1,0,0,6,0,8,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89643⟩, step89644⟩, True.intro⟩, step89645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89646⟩, step89647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43115 : Forces 13 101 9 [1,0,0,6,0,0,7,4,8,0,3,2] [] Required := by
  refine priced 10000 [(638,p 0x326292314818a3934c82906962882),(213,p 0x326292314816a3934472905922082),(213,p 0x731838a1082),(1596,p 0x38a1082)] ?_
  decide +kernel

theorem step43116 : Forces 13 101 9 [1,0,0,6,0,0,7,4,0,8,3,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step19315 : Forces 13 101 8 [1,0,0,6,0,0,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43111⟩, step43112⟩, True.intro⟩, step43113⟩, step43114⟩, True.intro⟩, True.intro⟩, step43115⟩, step43116⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
