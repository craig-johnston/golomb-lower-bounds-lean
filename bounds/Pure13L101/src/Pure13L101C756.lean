import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31494 : Forces 13 101 9 [1,0,0,7,0,0,6,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step194945 : Forces 13 101 12 [1,8,0,7,0,0,6,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step283756 : Forces 13 101 13 [1,8,11,7,0,0,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step283757 : Forces 13 101 13 [1,8,11,7,12,0,6,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step283758 : Forces 13 101 13 [1,8,11,7,0,12,6,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step366026 : Forces 13 101 14 [1,8,11,7,0,0,6,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step366027 : Forces 13 101 14 [1,8,11,7,13,0,6,4,12,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step366028 : Forces 13 101 14 [1,8,11,7,0,13,6,4,12,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step366029 : Forces 13 101 14 [1,8,11,7,0,0,6,4,12,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283759 : Forces 13 101 13 [1,8,11,7,0,0,6,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step366026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366027⟩, step366028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283760 : Forces 13 101 13 [1,8,11,7,0,0,6,4,0,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step194946 : Forces 13 101 12 [1,8,11,7,0,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283757⟩, step283758⟩, True.intro⟩, True.intro⟩, step283759⟩, step283760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283761 : Forces 13 101 13 [1,8,0,7,11,0,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366030 : Forces 13 101 14 [1,8,12,7,11,0,6,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step366031 : Forces 13 101 14 [1,8,12,7,11,13,6,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step412706 : Forces 13 101 15 [1,8,12,7,11,0,6,4,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412707 : Forces 13 101 15 [1,8,12,7,11,14,6,4,13,0,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step412708 : Forces 13 101 15 [1,8,12,7,11,0,6,4,13,14,2,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step366032 : Forces 13 101 14 [1,8,12,7,11,0,6,4,13,0,2,3] [] Required := by
  refine splitGap ?_ step412706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366033 : Forces 13 101 14 [1,8,12,7,11,0,6,4,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step283762 : Forces 13 101 13 [1,8,12,7,11,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step366030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366031⟩, True.intro⟩, True.intro⟩, step366032⟩, step366033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283763 : Forces 13 101 13 [1,8,0,7,11,12,6,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step283764 : Forces 13 101 13 [1,8,0,7,11,0,6,4,12,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2)] ?_
  decide +kernel

theorem step366034 : Forces 13 101 14 [1,8,0,7,11,0,6,4,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step436079 : Forces 13 101 16 [1,8,13,7,11,0,6,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step436080 : Forces 13 101 16 [1,8,13,7,11,15,6,4,0,12,2,3] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step436081 : Forces 13 101 16 [1,8,13,7,11,0,6,4,15,12,2,3] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step412709 : Forces 13 101 15 [1,8,13,7,11,0,6,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step436079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436080⟩, True.intro⟩, True.intro⟩, step436081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366035 : Forces 13 101 14 [1,8,13,7,11,0,6,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412709
  decide +kernel

theorem step436082 : Forces 13 101 16 [1,8,0,7,11,13,6,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436083 : Forces 13 101 16 [1,8,15,7,11,13,6,4,0,12,2,3] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step436084 : Forces 13 101 16 [1,8,0,7,11,13,6,4,15,12,2,3] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step412710 : Forces 13 101 15 [1,8,0,7,11,13,6,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step436082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366036 : Forces 13 101 14 [1,8,0,7,11,13,6,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412710
  decide +kernel

theorem step366037 : Forces 13 101 14 [1,8,0,7,11,0,6,4,13,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step283765 : Forces 13 101 13 [1,8,0,7,11,0,6,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step366034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366035⟩, True.intro⟩, True.intro⟩, step366036⟩, True.intro⟩, True.intro⟩, step366037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194947 : Forces 13 101 12 [1,8,0,7,11,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283762⟩, True.intro⟩, True.intro⟩, step283763⟩, True.intro⟩, True.intro⟩, step283764⟩, step283765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283766 : Forces 13 101 13 [1,8,0,7,0,11,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step283767 : Forces 13 101 13 [1,8,12,7,0,11,6,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step366038 : Forces 13 101 14 [1,8,0,7,12,11,6,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step366039 : Forces 13 101 14 [1,8,13,7,12,11,6,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step366040 : Forces 13 101 14 [1,8,0,7,12,11,6,4,13,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step412711 : Forces 13 101 15 [1,8,0,7,12,11,6,4,0,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step412712 : Forces 13 101 15 [1,8,14,7,12,11,6,4,0,13,2,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step412713 : Forces 13 101 15 [1,8,0,7,12,11,6,4,14,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step366041 : Forces 13 101 14 [1,8,0,7,12,11,6,4,0,13,2,3] [] Required := by
  refine splitGap ?_ step412711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283768 : Forces 13 101 13 [1,8,0,7,12,11,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step366038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366040⟩, step366041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366042 : Forces 13 101 14 [1,8,0,7,0,11,6,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step366043 : Forces 13 101 14 [1,8,13,7,0,11,6,4,12,0,2,3] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step366044 : Forces 13 101 14 [1,8,0,7,13,11,6,4,12,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step366045 : Forces 13 101 14 [1,8,0,7,0,11,6,4,12,13,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step283769 : Forces 13 101 13 [1,8,0,7,0,11,6,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step366042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366043⟩, True.intro⟩, step366044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283770 : Forces 13 101 13 [1,8,0,7,0,11,6,4,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194948 : Forces 13 101 12 [1,8,0,7,0,11,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283767⟩, True.intro⟩, step283768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283769⟩, step283770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194949 : Forces 13 101 12 [1,8,0,7,0,0,6,4,11,0,2,3] [] Required := by
  refine priced 9998 [(417,p 0x19314918a40c51c9a6414834518828c2),(416,p 0x19314918a40c51c9a241482c518828c2),(834,p 0x631818c6)] ?_
  decide +kernel

theorem step283771 : Forces 13 101 13 [1,8,0,7,0,0,6,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step412714 : Forces 13 101 15 [1,8,12,7,0,0,6,4,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step412715 : Forces 13 101 15 [1,8,12,7,14,0,6,4,0,11,2,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step412716 : Forces 13 101 15 [1,8,12,7,0,14,6,4,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step412717 : Forces 13 101 15 [1,8,12,7,0,0,6,4,14,11,2,3] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step366046 : Forces 13 101 14 [1,8,12,7,0,0,6,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step412714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412715⟩, step412716⟩, True.intro⟩, True.intro⟩, step412717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283772 : Forces 13 101 13 [1,8,12,7,0,0,6,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step366046
  decide +kernel

theorem step283773 : Forces 13 101 13 [1,8,0,7,12,0,6,4,0,11,2,3] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c831441882c518828c2),(2308,p 0x631818c6),(769,p 0x18c6)] ?_
  decide +kernel

theorem step412718 : Forces 13 101 15 [1,8,0,7,0,12,6,4,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step412719 : Forces 13 101 15 [1,8,14,7,0,12,6,4,0,11,2,3] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step412720 : Forces 13 101 15 [1,8,0,7,14,12,6,4,0,11,2,3] [] Required := by
  refine priced 13 [(1,p 0xc98940c49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step412721 : Forces 13 101 15 [1,8,0,7,0,12,6,4,14,11,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step366047 : Forces 13 101 14 [1,8,0,7,0,12,6,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step412718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412719⟩, True.intro⟩, step412720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283774 : Forces 13 101 13 [1,8,0,7,0,12,6,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step366047
  decide +kernel

theorem step283775 : Forces 13 101 13 [1,8,0,7,0,0,6,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194950 : Forces 13 101 12 [1,8,0,7,0,0,6,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step283771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283772⟩, True.intro⟩, step283773⟩, step283774⟩, True.intro⟩, True.intro⟩, step283775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122087 : Forces 13 101 11 [1,8,0,7,0,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194946⟩, True.intro⟩, step194947⟩, step194948⟩, True.intro⟩, True.intro⟩, step194949⟩, step194950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66688 : Forces 13 101 10 [1,8,0,7,0,0,6,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step122087
  decide +kernel

theorem step31495 : Forces 13 101 9 [1,8,0,7,0,0,6,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66688
  decide +kernel

theorem step66689 : Forces 13 101 10 [1,0,8,7,0,0,6,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step66690 : Forces 13 101 10 [1,9,8,7,0,0,6,4,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step66691 : Forces 13 101 10 [1,0,8,7,9,0,6,4,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(666,p 0x32992940f18c50e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step66692 : Forces 13 101 10 [1,0,8,7,0,9,6,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step66693 : Forces 13 101 10 [1,0,8,7,0,0,6,4,9,0,2,3] [] Required := by
  refine priced 10000 [(545,p 0x19314918a40c51c9a241481ca3162882),(182,p 0x64b52489a294814a3122082),(455,p 0x64a52489a294814a3122082),(182,p 0x32529244b14a4122082),(363,p 0x18c60a1082)] ?_
  decide +kernel

theorem step66694 : Forces 13 101 10 [1,0,8,7,0,0,6,4,0,9,2,3] [] Required := by
  refine priced 9998 [(263,p 0xc98940c49c9a2394818a3162882),(263,p 0xc98940c49c9a2394818a3122082),(263,p 0xc98940c49c8a2394818a3122082),(2369,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step31496 : Forces 13 101 9 [1,0,8,7,0,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66690⟩, True.intro⟩, True.intro⟩, step66691⟩, step66692⟩, True.intro⟩, True.intro⟩, step66693⟩, step66694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31497 : Forces 13 101 9 [1,0,0,7,8,0,6,4,0,0,2,3] [] Required := by
  refine priced 50 [(2,p 0x32c98940c49c99062883107962882),(2,p 0x32c98940b49c99062883107962882),(2,p 0x16a50631838a1082),(4,p 0x38a1082),(3,p 0xa1082)] ?_
  decide +kernel

theorem step66695 : Forces 13 101 10 [1,0,0,7,0,8,6,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step66696 : Forces 13 101 10 [1,9,0,7,0,8,6,4,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step66697 : Forces 13 101 10 [1,0,9,7,0,8,6,4,0,0,2,3] [] Required := by
  refine priced 10007 [(455,p 0x1964c4a0624e2d2626414820a31a3082),(303,p 0x653252812938d14a4122082),(227,p 0x32992940d14a40e1882),(682,p 0xca64a5014a50e1882)] ?_
  decide +kernel

theorem step66698 : Forces 13 101 10 [1,0,0,7,9,8,6,4,0,0,2,3] [] Required := by
  refine priced 10000 [(625,p 0xcb26250312714930949489a3082),(312,p 0x194c94a038e1882),(313,p 0xc52838a1082)] ?_
  decide +kernel

theorem step66699 : Forces 13 101 10 [1,0,0,7,0,8,6,4,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step66700 : Forces 13 101 10 [1,0,0,7,0,8,6,4,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step31498 : Forces 13 101 9 [1,0,0,7,0,8,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66696⟩, step66697⟩, True.intro⟩, step66698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66699⟩, step66700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31499 : Forces 13 101 9 [1,0,0,7,0,0,6,4,8,0,2,3] [] Required := by
  refine priced 9998 [(278,p 0x326292314818a3934c82907962882),(555,p 0x326292314818a3934472906962882),(834,p 0x631838a1082),(555,p 0x38a1082)] ?_
  decide +kernel

theorem step31500 : Forces 13 101 9 [1,0,0,7,0,0,6,4,0,8,2,3] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step14253 : Forces 13 101 8 [1,0,0,7,0,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31495⟩, step31496⟩, True.intro⟩, step31497⟩, step31498⟩, True.intro⟩, True.intro⟩, step31499⟩, step31500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31501 : Forces 13 101 9 [1,0,0,0,7,0,6,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step194951 : Forces 13 101 12 [1,8,0,0,7,0,6,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step283776 : Forces 13 101 13 [1,8,11,0,7,0,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step283777 : Forces 13 101 13 [1,8,11,12,7,0,6,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step283778 : Forces 13 101 13 [1,8,11,0,7,12,6,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step283779 : Forces 13 101 13 [1,8,11,0,7,0,6,4,12,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931488c41852082902)] ?_
  decide +kernel

theorem step366048 : Forces 13 101 14 [1,8,11,0,7,0,6,4,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step366049 : Forces 13 101 14 [1,8,11,13,7,0,6,4,0,12,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step366050 : Forces 13 101 14 [1,8,11,0,7,13,6,4,0,12,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step366051 : Forces 13 101 14 [1,8,11,0,7,0,6,4,13,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step283780 : Forces 13 101 13 [1,8,11,0,7,0,6,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step366048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366049⟩, True.intro⟩, step366050⟩, True.intro⟩, True.intro⟩, step366051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194952 : Forces 13 101 12 [1,8,11,0,7,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283777⟩, True.intro⟩, step283778⟩, True.intro⟩, True.intro⟩, step283779⟩, step283780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283781 : Forces 13 101 13 [1,8,0,11,7,0,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366052 : Forces 13 101 14 [1,8,12,11,7,0,6,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step366053 : Forces 13 101 14 [1,8,12,11,7,13,6,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step366054 : Forces 13 101 14 [1,8,12,11,7,0,6,4,13,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step366055 : Forces 13 101 14 [1,8,12,11,7,0,6,4,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step283782 : Forces 13 101 13 [1,8,12,11,7,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step366052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366053⟩, True.intro⟩, True.intro⟩, step366054⟩, step366055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283783 : Forces 13 101 13 [1,8,0,11,7,12,6,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step283784 : Forces 13 101 13 [1,8,0,11,7,0,6,4,12,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2)] ?_
  decide +kernel

theorem step366056 : Forces 13 101 14 [1,8,0,11,7,0,6,4,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step436085 : Forces 13 101 16 [1,8,13,11,7,0,6,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step436086 : Forces 13 101 16 [1,8,13,11,7,15,6,4,0,12,2,3] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step436087 : Forces 13 101 16 [1,8,13,11,7,0,6,4,15,12,2,3] [] Required := by
  refine collision 1 4 8 12 32 ?_
  decide +kernel

theorem step412722 : Forces 13 101 15 [1,8,13,11,7,0,6,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step436085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436086⟩, True.intro⟩, True.intro⟩, step436087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366057 : Forces 13 101 14 [1,8,13,11,7,0,6,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412722
  decide +kernel

theorem step436088 : Forces 13 101 16 [1,8,0,11,7,13,6,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436089 : Forces 13 101 16 [1,8,15,11,7,13,6,4,0,12,2,3] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step436090 : Forces 13 101 16 [1,8,0,11,7,13,6,4,15,12,2,3] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step412723 : Forces 13 101 15 [1,8,0,11,7,13,6,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step436088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366058 : Forces 13 101 14 [1,8,0,11,7,13,6,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412723
  decide +kernel

theorem step366059 : Forces 13 101 14 [1,8,0,11,7,0,6,4,13,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step283785 : Forces 13 101 13 [1,8,0,11,7,0,6,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step366056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366057⟩, True.intro⟩, True.intro⟩, step366058⟩, True.intro⟩, True.intro⟩, step366059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194953 : Forces 13 101 12 [1,8,0,11,7,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283782⟩, True.intro⟩, True.intro⟩, step283783⟩, True.intro⟩, True.intro⟩, step283784⟩, step283785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283786 : Forces 13 101 13 [1,8,0,0,7,11,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step283787 : Forces 13 101 13 [1,8,12,0,7,11,6,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step366060 : Forces 13 101 14 [1,8,0,12,7,11,6,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step366061 : Forces 13 101 14 [1,8,13,12,7,11,6,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step366062 : Forces 13 101 14 [1,8,0,12,7,11,6,4,13,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step366063 : Forces 13 101 14 [1,8,0,12,7,11,6,4,0,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step283788 : Forces 13 101 13 [1,8,0,12,7,11,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step366060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366062⟩, step366063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283789 : Forces 13 101 13 [1,8,0,0,7,11,6,4,12,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x326292314818a39134518828c2)] ?_
  decide +kernel

theorem step283790 : Forces 13 101 13 [1,8,0,0,7,11,6,4,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194954 : Forces 13 101 12 [1,8,0,0,7,11,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283787⟩, step283788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283789⟩, step283790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194955 : Forces 13 101 12 [1,8,0,0,7,0,6,4,11,0,2,3] [] Required := by
  refine priced 9998 [(606,p 0x19314918a40c51c99262913c518828c2),(76,p 0x19314918a40c51c992628f2c518828c2),(76,p 0x19314918a40c51c990628f2c518828c2),(75,p 0x19314918a40c51c990628f2c418820c2)] ?_
  decide +kernel

theorem step283791 : Forces 13 101 13 [1,8,0,0,7,0,6,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step412724 : Forces 13 101 15 [1,8,12,0,7,0,6,4,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step412725 : Forces 13 101 15 [1,8,12,14,7,0,6,4,0,11,2,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step412726 : Forces 13 101 15 [1,8,12,0,7,14,6,4,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step412727 : Forces 13 101 15 [1,8,12,0,7,0,6,4,14,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902)] ?_
  decide +kernel

theorem step366064 : Forces 13 101 14 [1,8,12,0,7,0,6,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step412724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412725⟩, True.intro⟩, step412726⟩, True.intro⟩, True.intro⟩, step412727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283792 : Forces 13 101 13 [1,8,12,0,7,0,6,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step366064
  decide +kernel

theorem step283793 : Forces 13 101 13 [1,8,0,12,7,0,6,4,0,11,2,3] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c831441882c518828c2),(2308,p 0x631818c6),(769,p 0x18c6)] ?_
  decide +kernel

theorem step412728 : Forces 13 101 15 [1,8,0,0,7,12,6,4,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step412729 : Forces 13 101 15 [1,8,14,0,7,12,6,4,0,11,2,3] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step412730 : Forces 13 101 15 [1,8,0,14,7,12,6,4,0,11,2,3] [] Required := by
  refine priced 13 [(1,p 0xc98940c49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step412731 : Forces 13 101 15 [1,8,0,0,7,12,6,4,14,11,2,3] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step366065 : Forces 13 101 14 [1,8,0,0,7,12,6,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step412728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412729⟩, step412730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283794 : Forces 13 101 13 [1,8,0,0,7,12,6,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step366065
  decide +kernel

theorem step283795 : Forces 13 101 13 [1,8,0,0,7,0,6,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194956 : Forces 13 101 12 [1,8,0,0,7,0,6,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step283791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283792⟩, step283793⟩, True.intro⟩, step283794⟩, True.intro⟩, True.intro⟩, step283795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122088 : Forces 13 101 11 [1,8,0,0,7,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194952⟩, step194953⟩, True.intro⟩, step194954⟩, True.intro⟩, True.intro⟩, step194955⟩, step194956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66701 : Forces 13 101 10 [1,8,0,0,7,0,6,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step122088
  decide +kernel

theorem step31502 : Forces 13 101 9 [1,8,0,0,7,0,6,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66701
  decide +kernel

theorem step66702 : Forces 13 101 10 [1,0,8,0,7,0,6,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step66703 : Forces 13 101 10 [1,9,8,0,7,0,6,4,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step66704 : Forces 13 101 10 [1,0,8,9,7,0,6,4,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(666,p 0x32992940f18c50e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step66705 : Forces 13 101 10 [1,0,8,0,7,9,6,4,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step66706 : Forces 13 101 10 [1,0,8,0,7,0,6,4,9,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66707 : Forces 13 101 10 [1,0,8,0,7,0,6,4,0,9,2,3] [] Required := by
  refine priced 9998 [(263,p 0xc98940c49c990628f1883162882),(263,p 0xc98940c49c990628f1883122082),(263,p 0xc98940c49c890628f1883122082),(2369,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step31503 : Forces 13 101 9 [1,0,8,0,7,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66703⟩, True.intro⟩, step66704⟩, True.intro⟩, step66705⟩, True.intro⟩, True.intro⟩, step66706⟩, step66707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31504 : Forces 13 101 9 [1,0,0,8,7,0,6,4,0,0,2,3] [] Required := by
  refine priced 50 [(2,p 0x32c98940c49c99062883107962882),(2,p 0x32c98940b49c99062883107962882),(2,p 0x16a50631838a1082),(4,p 0x38a1082),(3,p 0xa1082)] ?_
  decide +kernel

theorem step31505 : Forces 13 101 9 [1,0,0,0,7,8,6,4,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step31506 : Forces 13 101 9 [1,0,0,0,7,0,6,4,8,0,2,3] [] Required := by
  refine priced 10003 [(256,p 0x326292314818a39324c51e5962882),(513,p 0x19314918a41320c51e5962882),(257,p 0x19314918a41320c51a5962882),(769,p 0x631838a1082)] ?_
  decide +kernel

theorem step31507 : Forces 13 101 9 [1,0,0,0,7,0,6,4,0,8,2,3] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step14254 : Forces 13 101 8 [1,0,0,0,7,0,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31502⟩, step31503⟩, step31504⟩, True.intro⟩, step31505⟩, True.intro⟩, True.intro⟩, step31506⟩, step31507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31508 : Forces 13 101 9 [1,0,0,0,0,7,6,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812938949889e5962882),(1,p 0x32c92940949c79a4922082),(1,p 0x194c94a069638e1882)] ?_
  decide +kernel

theorem step194957 : Forces 13 101 12 [1,8,0,0,0,7,6,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step194958 : Forces 13 101 12 [1,8,11,0,0,7,6,4,0,0,2,3] [] Required := by
  refine priced 9 [(2,p 0x32992940949c7962106),(1,p 0x32992940949c5922106)] ?_
  decide +kernel

theorem step283796 : Forces 13 101 13 [1,8,0,11,0,7,6,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step283797 : Forces 13 101 13 [1,8,12,11,0,7,6,4,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0xca64a5025271e2948),(1666,p 0x194c94a0314a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step283798 : Forces 13 101 13 [1,8,0,11,12,7,6,4,0,0,2,3] [] Required := by
  refine priced 4999 [(111,p 0xcb2625031271893094944a4844618830c2),(778,p 0x194c94a04a4e24318818c2),(333,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step283799 : Forces 13 101 13 [1,8,0,11,0,7,6,4,12,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x64c52462902d472239482c418820c2),(3,p 0x529418c6),(1,p 0x18c6)] ?_
  decide +kernel

theorem step283800 : Forces 13 101 13 [1,8,0,11,0,7,6,4,0,12,2,3] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step194959 : Forces 13 101 12 [1,8,0,11,0,7,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283797⟩, True.intro⟩, step283798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283799⟩, step283800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194960 : Forces 13 101 12 [1,8,0,0,11,7,6,4,0,0,2,3] [] Required := by
  refine priced 9999 [(476,p 0x1964c4a0624e25261292913c518828c2),(476,p 0x653252812938b24318818c2),(953,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step194961 : Forces 13 101 12 [1,8,0,0,0,7,6,4,11,0,2,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c628c4d13c518828c2),(2,p 0x325a923cb24318818c2),(3,p 0x59218c6),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step194962 : Forces 13 101 12 [1,8,0,0,0,7,6,4,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step122089 : Forces 13 101 11 [1,8,0,0,0,7,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194958⟩, step194959⟩, step194960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194961⟩, step194962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66708 : Forces 13 101 10 [1,8,0,0,0,7,6,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step122089
  decide +kernel

theorem step31509 : Forces 13 101 9 [1,8,0,0,0,7,6,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66708
  decide +kernel

theorem step31510 : Forces 13 101 9 [1,0,8,0,0,7,6,4,0,0,2,3] [] Required := by
  refine priced 9998 [(333,p 0x32c98940c49c624c4d120831a3082),(1000,p 0x194c94a04a4e34b10830e1882),(334,p 0xca64a5034b10830e1882),(333,p 0xca64a502c910830e1882)] ?_
  decide +kernel

theorem step66709 : Forces 13 101 10 [1,0,0,8,0,7,6,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step66710 : Forces 13 101 10 [1,9,0,8,0,7,6,4,0,0,2,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step66711 : Forces 13 101 10 [1,0,9,8,0,7,6,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step66712 : Forces 13 101 10 [1,0,0,8,9,7,6,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step66713 : Forces 13 101 10 [1,0,0,8,0,7,6,4,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step66714 : Forces 13 101 10 [1,0,0,8,0,7,6,4,0,9,2,3] [] Required := by
  refine priced 10006 [(385,p 0xc98940c49c624c4472906922082),(3269,p 0x12948629438a1082),(577,p 0x94a438a1082)] ?_
  decide +kernel

theorem step31511 : Forces 13 101 9 [1,0,0,8,0,7,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66710⟩, step66711⟩, True.intro⟩, step66712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66713⟩, step66714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31512 : Forces 13 101 9 [1,0,0,0,8,7,6,4,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step31513 : Forces 13 101 9 [1,0,0,0,0,7,6,4,8,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0x19314918a40b51c99e6922082),(1034,p 0x64c52479a4922082),(690,p 0x69238a1082)] ?_
  decide +kernel

theorem step31514 : Forces 13 101 9 [1,0,0,0,0,7,6,4,0,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step14255 : Forces 13 101 8 [1,0,0,0,0,7,6,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31509⟩, step31510⟩, step31511⟩, step31512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31513⟩, step31514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14256 : Forces 13 101 8 [1,0,0,0,0,0,6,4,7,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x64c524629031472699e5962882),(166,p 0x64c524629031472699e5922082),(334,p 0x2259248e1882),(333,p 0x1e59238e1882),(500,p 0x59238a1082)] ?_
  decide +kernel

theorem step14257 : Forces 13 101 8 [1,0,0,0,0,0,6,4,0,7,2,3] [] Required := by
  refine priced 10001 [(179,p 0x3262503127329a27962882),(535,p 0x32625031272689e5962882),(774,p 0x2259238a1082),(1369,p 0x59238a1082)] ?_
  decide +kernel

theorem step6757 : Forces 13 101 7 [1,0,0,0,0,0,0,4,6,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c5209a689a5962882),(555,p 0xc98a48c5209a689a5922082),(1111,p 0x79a59238a1082)] ?_
  decide +kernel

theorem step6758 : Forces 13 101 7 [1,0,0,0,0,0,0,4,0,6,2,3] [] Required := by
  refine priced 9998 [(59,p 0x64c4a0cb28a289a3082),(39,p 0x64c4a0cae8a27962882),(78,p 0x64c4a09a289e6962882),(863,p 0x64c4a09a289a5922082),(1647,p 0x79a59238a1082)] ?_
  decide +kernel

theorem step6759 : Forces 13 101 7 [1,0,0,0,0,0,0,0,4,0,2,3] [6] Required := by
  refine priced 18 [(1,p 0x193149329a689e5962882),(1,p 0x193149269a279a4922082),(1,p 0x314a2689e69638e1882)] ?_
  decide +kernel

theorem step31515 : Forces 13 101 9 [1,6,0,0,0,0,0,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
