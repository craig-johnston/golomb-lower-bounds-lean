import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40796 : Forces 13 101 9 [1,4,0,7,0,6,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step40797 : Forces 13 101 9 [1,4,8,7,0,6,0,0,0,3,0,2] [] Required := by
  refine priced 9999 [(263,p 0x64c5a8caa990730f18a40c51852882942),(263,p 0x64c5a8caa890730f18a40c51852882942),(263,p 0xc98b51955120e61e3148),(790,p 0xc98b51555120e61a2948),(263,p 0xc98b5155511ce61a2948),(263,p 0xc98b5154d11ce61a2948)] ?_
  decide +kernel

theorem step84743 : Forces 13 101 10 [1,4,0,7,8,6,0,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step84744 : Forces 13 101 10 [1,4,9,7,8,6,0,0,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step84745 : Forces 13 101 10 [1,4,0,7,8,6,9,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step145879 : Forces 13 101 11 [1,4,0,7,8,6,0,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145880 : Forces 13 101 11 [1,4,10,7,8,6,0,9,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step224656 : Forces 13 101 12 [1,4,0,7,8,6,10,9,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224657 : Forces 13 101 12 [1,4,11,7,8,6,10,9,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step224658 : Forces 13 101 12 [1,4,0,7,8,6,10,9,11,3,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step224659 : Forces 13 101 12 [1,4,0,7,8,6,10,9,0,3,11,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step145881 : Forces 13 101 11 [1,4,0,7,8,6,10,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step224656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224658⟩, True.intro⟩, step224659⟩, True.intro⟩
  decide +kernel

theorem step145882 : Forces 13 101 11 [1,4,0,7,8,6,0,9,10,3,0,2] [] Required := by
  refine priced 10000 [(882,p 0x19316a18b48c5a0a92730839439c834518828c2),(294,p 0x3262d431692239cc24318818c2),(295,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step145883 : Forces 13 101 11 [1,4,0,7,8,6,0,9,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step84746 : Forces 13 101 10 [1,4,0,7,8,6,0,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145881⟩, True.intro⟩, step145882⟩, True.intro⟩, step145883⟩, True.intro⟩
  decide +kernel

theorem step145884 : Forces 13 101 11 [1,4,0,7,8,6,0,0,9,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step145885 : Forces 13 101 11 [1,4,10,7,8,6,0,0,9,3,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step145886 : Forces 13 101 11 [1,4,0,7,8,6,10,0,9,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step145887 : Forces 13 101 11 [1,4,0,7,8,6,0,10,9,3,0,2] [] Required := by
  refine priced 10000 [(882,p 0x19316a18b48c5a0a92730839439c834518828c2),(294,p 0x3262d431692239cc24318818c2),(295,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step145888 : Forces 13 101 11 [1,4,0,7,8,6,0,0,9,3,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step84747 : Forces 13 101 10 [1,4,0,7,8,6,0,0,9,3,0,2] [] Required := by
  refine splitGap ?_ step145884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145886⟩, step145887⟩, True.intro⟩, True.intro⟩, step145888⟩, True.intro⟩
  decide +kernel

theorem step84748 : Forces 13 101 10 [1,4,0,7,8,6,0,0,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step40798 : Forces 13 101 9 [1,4,0,7,8,6,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84745⟩, step84746⟩, step84747⟩, True.intro⟩, step84748⟩, True.intro⟩
  decide +kernel

theorem step84749 : Forces 13 101 10 [1,4,0,7,0,6,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step84750 : Forces 13 101 10 [1,4,9,7,0,6,8,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step145889 : Forces 13 101 11 [1,4,0,7,9,6,8,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step145890 : Forces 13 101 11 [1,4,10,7,9,6,8,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step224660 : Forces 13 101 12 [1,4,0,7,9,6,8,10,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224661 : Forces 13 101 12 [1,4,11,7,9,6,8,10,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step224662 : Forces 13 101 12 [1,4,0,7,9,6,8,10,11,3,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step224663 : Forces 13 101 12 [1,4,0,7,9,6,8,10,0,3,11,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step145891 : Forces 13 101 11 [1,4,0,7,9,6,8,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step224660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224662⟩, True.intro⟩, step224663⟩, True.intro⟩
  decide +kernel

theorem step145892 : Forces 13 101 11 [1,4,0,7,9,6,8,0,10,3,0,2] [] Required := by
  refine priced 10002 [(139,p 0x64c5a862d254a41c420c2c518828c2),(1111,p 0x64c5a862d254a41c420c2c418820c2),(139,p 0x64c5a862d254941c420c2c418820c2),(417,p 0x64c5a84210)] ?_
  decide +kernel

theorem step145893 : Forces 13 101 11 [1,4,0,7,9,6,8,0,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84751 : Forces 13 101 10 [1,4,0,7,9,6,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145891⟩, step145892⟩, True.intro⟩, step145893⟩, True.intro⟩
  decide +kernel

theorem step145894 : Forces 13 101 11 [1,4,0,7,0,6,8,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step145895 : Forces 13 101 11 [1,4,10,7,0,6,8,9,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step145896 : Forces 13 101 11 [1,4,0,7,10,6,8,9,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step145897 : Forces 13 101 11 [1,4,0,7,0,6,8,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step224664 : Forces 13 101 12 [1,4,0,7,0,6,8,9,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step224665 : Forces 13 101 12 [1,4,11,7,0,6,8,9,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step224666 : Forces 13 101 12 [1,4,0,7,11,6,8,9,0,3,10,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step224667 : Forces 13 101 12 [1,4,0,7,0,6,8,9,11,3,10,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step145898 : Forces 13 101 11 [1,4,0,7,0,6,8,9,0,3,10,2] [] Required := by
  refine splitGap ?_ step224664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224665⟩, True.intro⟩, step224666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84752 : Forces 13 101 10 [1,4,0,7,0,6,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145895⟩, True.intro⟩, step145896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145897⟩, True.intro⟩, step145898⟩, True.intro⟩
  decide +kernel

theorem step84753 : Forces 13 101 10 [1,4,0,7,0,6,8,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step84754 : Forces 13 101 10 [1,4,0,7,0,6,8,0,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step40799 : Forces 13 101 9 [1,4,0,7,0,6,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84750⟩, True.intro⟩, step84751⟩, True.intro⟩, True.intro⟩, step84752⟩, step84753⟩, True.intro⟩, step84754⟩, True.intro⟩
  decide +kernel

theorem step84755 : Forces 13 101 10 [1,4,0,7,0,6,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step84756 : Forces 13 101 10 [1,4,9,7,0,6,0,8,0,3,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step145899 : Forces 13 101 11 [1,4,0,7,9,6,0,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145900 : Forces 13 101 11 [1,4,10,7,9,6,0,8,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step145901 : Forces 13 101 11 [1,4,0,7,9,6,10,8,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step145902 : Forces 13 101 11 [1,4,0,7,9,6,0,8,10,3,0,2] [] Required := by
  refine priced 10000 [(882,p 0x19316a18b48c5a0a92730839439c834518828c2),(294,p 0x3262d431692239cc24318818c2),(295,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step145903 : Forces 13 101 11 [1,4,0,7,9,6,0,8,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84757 : Forces 13 101 10 [1,4,0,7,9,6,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145901⟩, True.intro⟩, step145902⟩, True.intro⟩, step145903⟩, True.intro⟩
  decide +kernel

theorem step145904 : Forces 13 101 11 [1,4,0,7,0,6,9,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step145905 : Forces 13 101 11 [1,4,10,7,0,6,9,8,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step145906 : Forces 13 101 11 [1,4,0,7,10,6,9,8,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step145907 : Forces 13 101 11 [1,4,0,7,0,6,9,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step145908 : Forces 13 101 11 [1,4,0,7,0,6,9,8,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step84758 : Forces 13 101 10 [1,4,0,7,0,6,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145905⟩, True.intro⟩, step145906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145907⟩, True.intro⟩, step145908⟩, True.intro⟩
  decide +kernel

theorem step84759 : Forces 13 101 10 [1,4,0,7,0,6,0,8,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step145909 : Forces 13 101 11 [1,4,0,7,0,6,0,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step145910 : Forces 13 101 11 [1,4,10,7,0,6,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step387089 : Forces 13 101 14 [1,4,0,7,10,6,0,8,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387090 : Forces 13 101 14 [1,4,13,7,10,6,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step440974 : Forces 13 101 16 [1,4,0,7,10,6,13,8,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440975 : Forces 13 101 16 [1,4,15,7,10,6,13,8,0,3,9,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step440976 : Forces 13 101 16 [1,4,0,7,10,6,13,8,15,3,9,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step423805 : Forces 13 101 15 [1,4,0,7,10,6,13,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step440974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387091 : Forces 13 101 14 [1,4,0,7,10,6,13,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423805
  decide +kernel

theorem step387092 : Forces 13 101 14 [1,4,0,7,10,6,0,8,13,3,9,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step318070 : Forces 13 101 13 [1,4,0,7,10,6,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step387089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387091⟩, True.intro⟩, step387092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224668 : Forces 13 101 12 [1,4,0,7,10,6,0,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318070
  decide +kernel

theorem step145911 : Forces 13 101 11 [1,4,0,7,10,6,0,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224668
  decide +kernel

theorem step387093 : Forces 13 101 14 [1,4,0,7,0,6,10,8,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step387094 : Forces 13 101 14 [1,4,13,7,0,6,10,8,0,3,9,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step440977 : Forces 13 101 16 [1,4,0,7,13,6,10,8,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440978 : Forces 13 101 16 [1,4,15,7,13,6,10,8,0,3,9,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step440979 : Forces 13 101 16 [1,4,0,7,13,6,10,8,15,3,9,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step423806 : Forces 13 101 15 [1,4,0,7,13,6,10,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step440977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387095 : Forces 13 101 14 [1,4,0,7,13,6,10,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423806
  decide +kernel

theorem step387096 : Forces 13 101 14 [1,4,0,7,0,6,10,8,13,3,9,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step318071 : Forces 13 101 13 [1,4,0,7,0,6,10,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step387093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387094⟩, True.intro⟩, step387095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224669 : Forces 13 101 12 [1,4,0,7,0,6,10,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318071
  decide +kernel

theorem step145912 : Forces 13 101 11 [1,4,0,7,0,6,10,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224669
  decide +kernel

theorem step145913 : Forces 13 101 11 [1,4,0,7,0,6,0,8,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step84760 : Forces 13 101 10 [1,4,0,7,0,6,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step145909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145910⟩, True.intro⟩, step145911⟩, True.intro⟩, step145912⟩, True.intro⟩, step145913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40800 : Forces 13 101 9 [1,4,0,7,0,6,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84756⟩, True.intro⟩, step84757⟩, True.intro⟩, step84758⟩, True.intro⟩, step84759⟩, True.intro⟩, step84760⟩, True.intro⟩
  decide +kernel

theorem step40801 : Forces 13 101 9 [1,4,0,7,0,6,0,0,8,3,0,2] [] Required := by
  refine priced 10001 [(313,p 0x64c5a862d265528e622394834518828c2),(312,p 0x64c5a862d255320e61e394824418820c2),(625,p 0x64c5a862d255120e61e314824418820c2),(312,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step84761 : Forces 13 101 10 [1,4,0,7,0,6,0,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step84762 : Forces 13 101 10 [1,4,9,7,0,6,0,0,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step84763 : Forces 13 101 10 [1,4,0,7,9,6,0,0,0,3,8,2] [] Required := by
  refine priced 1 [(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step318072 : Forces 13 101 13 [1,4,0,7,0,6,9,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step318073 : Forces 13 101 13 [1,4,12,7,0,6,9,0,0,3,8,2] [] Required := by
  refine priced 10001 [(1667,p 0x55121071a3148),(3333,p 0x548420294a)] ?_
  decide +kernel

theorem step423807 : Forces 13 101 15 [1,4,0,7,12,6,9,0,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step423808 : Forces 13 101 15 [1,4,14,7,12,6,9,0,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step448092 : Forces 13 101 17 [1,4,0,7,12,6,9,14,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448093 : Forces 13 101 17 [1,4,16,7,12,6,9,14,0,3,8,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step448094 : Forces 13 101 17 [1,4,0,7,12,6,9,14,16,3,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step440980 : Forces 13 101 16 [1,4,0,7,12,6,9,14,0,3,8,2] [] Required := by
  refine splitGap ?_ step448092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423809 : Forces 13 101 15 [1,4,0,7,12,6,9,14,0,3,8,2] [] Required := by
  refine advance 5 7 ?_ step440980
  decide +kernel

theorem step423810 : Forces 13 101 15 [1,4,0,7,12,6,9,0,14,3,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step387097 : Forces 13 101 14 [1,4,0,7,12,6,9,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step423807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423809⟩, step423810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318074 : Forces 13 101 13 [1,4,0,7,12,6,9,0,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387097
  decide +kernel

theorem step423811 : Forces 13 101 15 [1,4,0,7,0,6,9,12,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423812 : Forces 13 101 15 [1,4,14,7,0,6,9,12,0,3,8,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step423813 : Forces 13 101 15 [1,4,0,7,14,6,9,12,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step423814 : Forces 13 101 15 [1,4,0,7,0,6,9,12,14,3,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step387098 : Forces 13 101 14 [1,4,0,7,0,6,9,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step423811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423812⟩, True.intro⟩, step423813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318075 : Forces 13 101 13 [1,4,0,7,0,6,9,12,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387098
  decide +kernel

theorem step318076 : Forces 13 101 13 [1,4,0,7,0,6,9,0,12,3,8,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step224670 : Forces 13 101 12 [1,4,0,7,0,6,9,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step318072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318073⟩, True.intro⟩, step318074⟩, True.intro⟩, True.intro⟩, step318075⟩, step318076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145914 : Forces 13 101 11 [1,4,0,7,0,6,9,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224670
  decide +kernel

theorem step84764 : Forces 13 101 10 [1,4,0,7,0,6,9,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145914
  decide +kernel

theorem step318077 : Forces 13 101 13 [1,4,0,7,0,6,0,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318078 : Forces 13 101 13 [1,4,12,7,0,6,0,9,0,3,8,2] [] Required := by
  refine priced 5 [(1,p 0x1729282241cc3462902946),(1,p 0x39ce)] ?_
  decide +kernel

theorem step423815 : Forces 13 101 15 [1,4,0,7,12,6,0,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423816 : Forces 13 101 15 [1,4,14,7,12,6,0,9,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step440981 : Forces 13 101 16 [1,4,0,7,12,6,14,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440982 : Forces 13 101 16 [1,4,15,7,12,6,14,9,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step440983 : Forces 13 101 16 [1,4,0,7,12,6,14,9,15,3,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step423817 : Forces 13 101 15 [1,4,0,7,12,6,14,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step440981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423818 : Forces 13 101 15 [1,4,0,7,12,6,0,9,14,3,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step387099 : Forces 13 101 14 [1,4,0,7,12,6,0,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step423815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423817⟩, True.intro⟩, step423818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318079 : Forces 13 101 13 [1,4,0,7,12,6,0,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387099
  decide +kernel

theorem step423819 : Forces 13 101 15 [1,4,0,7,0,6,12,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423820 : Forces 13 101 15 [1,4,14,7,0,6,12,9,0,3,8,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step423821 : Forces 13 101 15 [1,4,0,7,14,6,12,9,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step423822 : Forces 13 101 15 [1,4,0,7,0,6,12,9,14,3,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step387100 : Forces 13 101 14 [1,4,0,7,0,6,12,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step423819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423820⟩, True.intro⟩, step423821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318080 : Forces 13 101 13 [1,4,0,7,0,6,12,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387100
  decide +kernel

theorem step318081 : Forces 13 101 13 [1,4,0,7,0,6,0,9,12,3,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step224671 : Forces 13 101 12 [1,4,0,7,0,6,0,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step318077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318078⟩, True.intro⟩, step318079⟩, True.intro⟩, step318080⟩, True.intro⟩, step318081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145915 : Forces 13 101 11 [1,4,0,7,0,6,0,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224671
  decide +kernel

theorem step84765 : Forces 13 101 10 [1,4,0,7,0,6,0,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145915
  decide +kernel

theorem step84766 : Forces 13 101 10 [1,4,0,7,0,6,0,0,9,3,8,2] [] Required := by
  refine priced 25 [(1,p 0x65524e61e39482c418820c2),(3,p 0x5531ce61e314824418820c2),(1,p 0x739c294a),(2,p 0x294a)] ?_
  decide +kernel

theorem step40802 : Forces 13 101 9 [1,4,0,7,0,6,0,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step84761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84762⟩, True.intro⟩, step84763⟩, True.intro⟩, step84764⟩, step84765⟩, step84766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18388 : Forces 13 101 8 [1,4,0,7,0,6,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40797⟩, True.intro⟩, step40798⟩, True.intro⟩, step40799⟩, step40800⟩, step40801⟩, True.intro⟩, step40802⟩, True.intro⟩
  decide +kernel

theorem step40803 : Forces 13 101 9 [1,4,0,0,7,6,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step40804 : Forces 13 101 9 [1,4,8,0,7,6,0,0,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step84767 : Forces 13 101 10 [1,4,0,8,7,6,0,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step84768 : Forces 13 101 10 [1,4,9,8,7,6,0,0,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step84769 : Forces 13 101 10 [1,4,0,8,7,6,9,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step145916 : Forces 13 101 11 [1,4,0,8,7,6,0,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145917 : Forces 13 101 11 [1,4,10,8,7,6,0,9,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step224672 : Forces 13 101 12 [1,4,0,8,7,6,10,9,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224673 : Forces 13 101 12 [1,4,11,8,7,6,10,9,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step224674 : Forces 13 101 12 [1,4,0,8,7,6,10,9,11,3,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step224675 : Forces 13 101 12 [1,4,0,8,7,6,10,9,0,3,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step145918 : Forces 13 101 11 [1,4,0,8,7,6,10,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step224672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224674⟩, True.intro⟩, step224675⟩, True.intro⟩
  decide +kernel

theorem step145919 : Forces 13 101 11 [1,4,0,8,7,6,0,9,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step145920 : Forces 13 101 11 [1,4,0,8,7,6,0,9,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step84770 : Forces 13 101 10 [1,4,0,8,7,6,0,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145918⟩, True.intro⟩, step145919⟩, True.intro⟩, step145920⟩, True.intro⟩
  decide +kernel

theorem step84771 : Forces 13 101 10 [1,4,0,8,7,6,0,0,9,3,0,2] [] Required := by
  refine priced 10000 [(488,p 0x3262d4316932a94730839439c834618830c2),(244,p 0x3262d431692a990730739439c82c418820c2),(609,p 0x19316a18b49544739839ca24318818c2),(244,p 0x64c5a889e39cc)] ?_
  decide +kernel

theorem step84772 : Forces 13 101 10 [1,4,0,8,7,6,0,0,0,3,9,2] [] Required := by
  refine priced 1 [(1,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step40805 : Forces 13 101 9 [1,4,0,8,7,6,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84769⟩, step84770⟩, step84771⟩, True.intro⟩, step84772⟩, True.intro⟩
  decide +kernel

theorem step84773 : Forces 13 101 10 [1,4,0,0,7,6,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step84774 : Forces 13 101 10 [1,4,9,0,7,6,8,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step145921 : Forces 13 101 11 [1,4,0,9,7,6,8,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step145922 : Forces 13 101 11 [1,4,10,9,7,6,8,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step145923 : Forces 13 101 11 [1,4,0,9,7,6,8,10,0,3,0,2] [] Required := by
  refine priced 10006 [(152,p 0xc98b519312818938a498524a3c718838c2),(303,p 0xc98b519312818938a498524a34618830c2),(1363,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step145924 : Forces 13 101 11 [1,4,0,9,7,6,8,0,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step145925 : Forces 13 101 11 [1,4,0,9,7,6,8,0,0,3,10,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step84775 : Forces 13 101 10 [1,4,0,9,7,6,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145923⟩, step145924⟩, True.intro⟩, step145925⟩, True.intro⟩
  decide +kernel

theorem step84776 : Forces 13 101 10 [1,4,0,0,7,6,8,9,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step145926 : Forces 13 101 11 [1,4,0,0,7,6,8,0,9,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step145927 : Forces 13 101 11 [1,4,10,0,7,6,8,0,9,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step224676 : Forces 13 101 12 [1,4,0,10,7,6,8,0,9,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step224677 : Forces 13 101 12 [1,4,11,10,7,6,8,0,9,3,0,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step224678 : Forces 13 101 12 [1,4,0,10,7,6,8,11,9,3,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step224679 : Forces 13 101 12 [1,4,0,10,7,6,8,0,9,3,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step145928 : Forces 13 101 11 [1,4,0,10,7,6,8,0,9,3,0,2] [] Required := by
  refine splitGap ?_ step224676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224678⟩, True.intro⟩, True.intro⟩, step224679⟩, True.intro⟩
  decide +kernel

theorem step145929 : Forces 13 101 11 [1,4,0,0,7,6,8,10,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step145930 : Forces 13 101 11 [1,4,0,0,7,6,8,0,9,3,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step84777 : Forces 13 101 10 [1,4,0,0,7,6,8,0,9,3,0,2] [] Required := by
  refine splitGap ?_ step145926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145927⟩, step145928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145929⟩, True.intro⟩, True.intro⟩, step145930⟩, True.intro⟩
  decide +kernel

theorem step84778 : Forces 13 101 10 [1,4,0,0,7,6,8,0,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step40806 : Forces 13 101 9 [1,4,0,0,7,6,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84774⟩, step84775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84776⟩, step84777⟩, True.intro⟩, step84778⟩, True.intro⟩
  decide +kernel

theorem step84779 : Forces 13 101 10 [1,4,0,0,7,6,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step84780 : Forces 13 101 10 [1,4,9,0,7,6,0,8,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step145931 : Forces 13 101 11 [1,4,0,9,7,6,0,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145932 : Forces 13 101 11 [1,4,10,9,7,6,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step145933 : Forces 13 101 11 [1,4,0,9,7,6,10,8,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step145934 : Forces 13 101 11 [1,4,0,9,7,6,0,8,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step145935 : Forces 13 101 11 [1,4,0,9,7,6,0,8,0,3,10,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step84781 : Forces 13 101 10 [1,4,0,9,7,6,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145933⟩, True.intro⟩, step145934⟩, True.intro⟩, step145935⟩, True.intro⟩
  decide +kernel

theorem step145936 : Forces 13 101 11 [1,4,0,0,7,6,9,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step145937 : Forces 13 101 11 [1,4,10,0,7,6,9,8,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step145938 : Forces 13 101 11 [1,4,0,10,7,6,9,8,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step145939 : Forces 13 101 11 [1,4,0,0,7,6,9,8,10,3,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step145940 : Forces 13 101 11 [1,4,0,0,7,6,9,8,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step84782 : Forces 13 101 10 [1,4,0,0,7,6,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145937⟩, step145938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145939⟩, True.intro⟩, step145940⟩, True.intro⟩
  decide +kernel

theorem step84783 : Forces 13 101 10 [1,4,0,0,7,6,0,8,9,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step145941 : Forces 13 101 11 [1,4,0,0,7,6,0,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step145942 : Forces 13 101 11 [1,4,10,0,7,6,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step440984 : Forces 13 101 16 [1,4,0,10,7,6,0,8,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step448095 : Forces 13 101 17 [1,4,15,10,7,6,0,8,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step448096 : Forces 13 101 17 [1,4,15,10,7,6,16,8,0,3,9,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step448097 : Forces 13 101 17 [1,4,15,10,7,6,0,8,16,3,9,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step440985 : Forces 13 101 16 [1,4,15,10,7,6,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step448095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448096⟩, True.intro⟩, step448097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440986 : Forces 13 101 16 [1,4,0,10,7,6,15,8,0,3,9,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step440987 : Forces 13 101 16 [1,4,0,10,7,6,0,8,15,3,9,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step423823 : Forces 13 101 15 [1,4,0,10,7,6,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step440984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440986⟩, True.intro⟩, step440987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387101 : Forces 13 101 14 [1,4,0,10,7,6,0,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423823
  decide +kernel

theorem step318082 : Forces 13 101 13 [1,4,0,10,7,6,0,8,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step387101
  decide +kernel

theorem step224680 : Forces 13 101 12 [1,4,0,10,7,6,0,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318082
  decide +kernel

theorem step145943 : Forces 13 101 11 [1,4,0,10,7,6,0,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224680
  decide +kernel

theorem step145944 : Forces 13 101 11 [1,4,0,0,7,6,10,8,0,3,9,2] [] Required := by
  refine priced 10000 [(1111,p 0xb94940d1c318818c2),(2222,p 0x14948b1c318818c2),(2223,p 0x2108)] ?_
  decide +kernel

theorem step145945 : Forces 13 101 11 [1,4,0,0,7,6,0,8,10,3,9,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step84784 : Forces 13 101 10 [1,4,0,0,7,6,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step145941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145942⟩, step145943⟩, True.intro⟩, True.intro⟩, step145944⟩, True.intro⟩, step145945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40807 : Forces 13 101 9 [1,4,0,0,7,6,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84780⟩, step84781⟩, True.intro⟩, True.intro⟩, step84782⟩, True.intro⟩, step84783⟩, True.intro⟩, step84784⟩, True.intro⟩
  decide +kernel

theorem step84785 : Forces 13 101 10 [1,4,0,0,7,6,0,0,8,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step84786 : Forces 13 101 10 [1,4,9,0,7,6,0,0,8,3,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step84787 : Forces 13 101 10 [1,4,0,9,7,6,0,0,8,3,0,2] [] Required := by
  refine priced 10000 [(488,p 0x3262d4316932a94730839439c834618830c2),(244,p 0x3262d431692a990730739439c82c418820c2),(609,p 0x19316a18b49544739839ca24318818c2),(244,p 0x64c5a889e39cc)] ?_
  decide +kernel

theorem step145946 : Forces 13 101 11 [1,4,0,0,7,6,9,0,8,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step145947 : Forces 13 101 11 [1,4,10,0,7,6,9,0,8,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step145948 : Forces 13 101 11 [1,4,0,10,7,6,9,0,8,3,0,2] [] Required := by
  refine priced 10003 [(435,p 0xc98b50c5a4c94838a4184a0a34618830c2),(145,p 0x3262d431692a420e2c418820c2),(942,p 0x3262d431692a420e24318818c2)] ?_
  decide +kernel

theorem step145949 : Forces 13 101 11 [1,4,0,0,7,6,9,10,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step145950 : Forces 13 101 11 [1,4,0,0,7,6,9,0,8,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step84788 : Forces 13 101 10 [1,4,0,0,7,6,9,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step145946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145947⟩, step145948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145949⟩, True.intro⟩, True.intro⟩, step145950⟩, True.intro⟩
  decide +kernel

theorem step84789 : Forces 13 101 10 [1,4,0,0,7,6,0,9,8,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step84790 : Forces 13 101 10 [1,4,0,0,7,6,0,0,8,3,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step40808 : Forces 13 101 9 [1,4,0,0,7,6,0,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step84785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84786⟩, step84787⟩, True.intro⟩, True.intro⟩, step84788⟩, step84789⟩, True.intro⟩, True.intro⟩, step84790⟩, True.intro⟩
  decide +kernel

theorem step40809 : Forces 13 101 9 [1,4,0,0,7,6,0,0,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step18389 : Forces 13 101 8 [1,4,0,0,7,6,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40804⟩, step40805⟩, True.intro⟩, True.intro⟩, step40806⟩, step40807⟩, step40808⟩, True.intro⟩, step40809⟩, True.intro⟩
  decide +kernel

end Pure13L101
