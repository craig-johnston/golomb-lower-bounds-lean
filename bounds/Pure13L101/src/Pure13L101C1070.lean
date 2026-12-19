import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34732 : Forces 13 101 9 [1,4,0,3,0,7,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step34733 : Forces 13 101 9 [1,4,8,3,0,7,6,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step34734 : Forces 13 101 9 [1,4,0,3,8,7,6,0,0,0,0,2] [] Required := by
  refine priced 9998 [(476,p 0x659659290714830941442083c718838c2),(476,p 0x196594c941c420c24418820c2),(953,p 0x32aa64210),(714,p 0x325294)] ?_
  decide +kernel

theorem step74129 : Forces 13 101 10 [1,4,0,3,0,7,6,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step74130 : Forces 13 101 10 [1,4,9,3,0,7,6,8,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step74131 : Forces 13 101 10 [1,4,0,3,9,7,6,8,0,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x19659312814938a4984a4a3c618830c2)] ?_
  decide +kernel

theorem step74132 : Forces 13 101 10 [1,4,0,3,0,7,6,8,9,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step133787 : Forces 13 101 11 [1,4,0,3,0,7,6,8,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133788 : Forces 13 101 11 [1,4,10,3,0,7,6,8,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step133789 : Forces 13 101 11 [1,4,0,3,10,7,6,8,0,9,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step133790 : Forces 13 101 11 [1,4,0,3,0,7,6,8,10,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step133791 : Forces 13 101 11 [1,4,0,3,0,7,6,8,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step74133 : Forces 13 101 10 [1,4,0,3,0,7,6,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step133787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133788⟩, True.intro⟩, step133789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133790⟩, True.intro⟩, step133791⟩, True.intro⟩
  decide +kernel

theorem step133792 : Forces 13 101 11 [1,4,0,3,0,7,6,8,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step133793 : Forces 13 101 11 [1,4,10,3,0,7,6,8,0,0,9,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step133794 : Forces 13 101 11 [1,4,0,3,10,7,6,8,0,0,9,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step301953 : Forces 13 101 13 [1,4,0,3,0,7,6,8,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301954 : Forces 13 101 13 [1,4,12,3,0,7,6,8,10,0,9,2] [] Required := by
  refine priced 10001 [(1429,p 0x192949162948),(2857,p 0x294a162948),(1428,p 0xa528294a)] ?_
  decide +kernel

theorem step301955 : Forces 13 101 13 [1,4,0,3,12,7,6,8,10,0,9,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step301956 : Forces 13 101 13 [1,4,0,3,0,7,6,8,10,12,9,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step209734 : Forces 13 101 12 [1,4,0,3,0,7,6,8,10,0,9,2] [] Required := by
  refine splitGap ?_ step301953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301954⟩, True.intro⟩, step301955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133795 : Forces 13 101 11 [1,4,0,3,0,7,6,8,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step209734
  decide +kernel

theorem step133796 : Forces 13 101 11 [1,4,0,3,0,7,6,8,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step74134 : Forces 13 101 10 [1,4,0,3,0,7,6,8,0,0,9,2] [] Required := by
  refine splitGap ?_ step133792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133793⟩, True.intro⟩, step133794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133795⟩, step133796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34735 : Forces 13 101 9 [1,4,0,3,0,7,6,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step74129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74130⟩, True.intro⟩, step74131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74132⟩, step74133⟩, step74134⟩, True.intro⟩
  decide +kernel

theorem step34736 : Forces 13 101 9 [1,4,0,3,0,7,6,0,8,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step74135 : Forces 13 101 10 [1,4,0,3,0,7,6,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74136 : Forces 13 101 10 [1,4,9,3,0,7,6,0,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step74137 : Forces 13 101 10 [1,4,0,3,9,7,6,0,0,8,0,2] [] Required := by
  refine priced 10003 [(128,p 0x3262d4659290714830941442083c718838c2),(385,p 0x3262d4655290712830841442083c618830c2),(513,p 0xc98b5194c941c420c24418820c2),(1795,p 0x316b264210)] ?_
  decide +kernel

theorem step133797 : Forces 13 101 11 [1,4,0,3,0,7,6,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133798 : Forces 13 101 11 [1,4,10,3,0,7,6,9,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step133799 : Forces 13 101 11 [1,4,0,3,10,7,6,9,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step133800 : Forces 13 101 11 [1,4,0,3,0,7,6,9,10,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step209735 : Forces 13 101 12 [1,4,0,3,0,7,6,9,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step209736 : Forces 13 101 12 [1,4,11,3,0,7,6,9,0,8,10,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step209737 : Forces 13 101 12 [1,4,0,3,11,7,6,9,0,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step209738 : Forces 13 101 12 [1,4,0,3,0,7,6,9,11,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step133801 : Forces 13 101 11 [1,4,0,3,0,7,6,9,0,8,10,2] [] Required := by
  refine splitGap ?_ step209735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209736⟩, True.intro⟩, step209737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74138 : Forces 13 101 10 [1,4,0,3,0,7,6,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step133797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133798⟩, True.intro⟩, step133799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133800⟩, True.intro⟩, step133801⟩, True.intro⟩
  decide +kernel

theorem step74139 : Forces 13 101 10 [1,4,0,3,0,7,6,0,9,8,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step133802 : Forces 13 101 11 [1,4,0,3,0,7,6,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step133803 : Forces 13 101 11 [1,4,10,3,0,7,6,0,0,8,9,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step133804 : Forces 13 101 11 [1,4,0,3,10,7,6,0,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step301957 : Forces 13 101 13 [1,4,0,3,0,7,6,10,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step301958 : Forces 13 101 13 [1,4,12,3,0,7,6,10,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step301959 : Forces 13 101 13 [1,4,0,3,12,7,6,10,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step301960 : Forces 13 101 13 [1,4,0,3,0,7,6,10,12,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step209739 : Forces 13 101 12 [1,4,0,3,0,7,6,10,0,8,9,2] [] Required := by
  refine splitGap ?_ step301957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301958⟩, True.intro⟩, step301959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133805 : Forces 13 101 11 [1,4,0,3,0,7,6,10,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step209739
  decide +kernel

theorem step133806 : Forces 13 101 11 [1,4,0,3,0,7,6,0,10,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74140 : Forces 13 101 10 [1,4,0,3,0,7,6,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step133802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133803⟩, True.intro⟩, step133804⟩, True.intro⟩, True.intro⟩, step133805⟩, step133806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34737 : Forces 13 101 9 [1,4,0,3,0,7,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step74135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74136⟩, True.intro⟩, step74137⟩, True.intro⟩, True.intro⟩, step74138⟩, step74139⟩, True.intro⟩, step74140⟩, True.intro⟩
  decide +kernel

theorem step74141 : Forces 13 101 10 [1,4,0,3,0,7,6,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74142 : Forces 13 101 10 [1,4,9,3,0,7,6,0,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step74143 : Forces 13 101 10 [1,4,0,3,9,7,6,0,0,0,8,2] [] Required := by
  refine priced 9997 [(370,p 0x19659290714830941442083c718838c2),(741,p 0x6554c841c420c24418820c2),(1852,p 0xaa64210),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step209740 : Forces 13 101 12 [1,4,0,3,0,7,6,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step209741 : Forces 13 101 12 [1,4,11,3,0,7,6,9,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step209742 : Forces 13 101 12 [1,4,0,3,11,7,6,9,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940949c4a4c2c518828c2),(1,p 0x2a4a52),(1,p 0x5294)] ?_
  decide +kernel

theorem step301961 : Forces 13 101 13 [1,4,0,3,0,7,6,9,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301962 : Forces 13 101 13 [1,4,12,3,0,7,6,9,11,0,8,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step301963 : Forces 13 101 13 [1,4,0,3,12,7,6,9,11,0,8,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step301964 : Forces 13 101 13 [1,4,0,3,0,7,6,9,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step209743 : Forces 13 101 12 [1,4,0,3,0,7,6,9,11,0,8,2] [] Required := by
  refine splitGap ?_ step301961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301962⟩, True.intro⟩, step301963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301965 : Forces 13 101 13 [1,4,0,3,0,7,6,9,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step301966 : Forces 13 101 13 [1,4,12,3,0,7,6,9,0,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step301967 : Forces 13 101 13 [1,4,0,3,12,7,6,9,0,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step301968 : Forces 13 101 13 [1,4,0,3,0,7,6,9,12,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step209744 : Forces 13 101 12 [1,4,0,3,0,7,6,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step301965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301966⟩, True.intro⟩, step301967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133807 : Forces 13 101 11 [1,4,0,3,0,7,6,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step209740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209741⟩, True.intro⟩, step209742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209743⟩, step209744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74144 : Forces 13 101 10 [1,4,0,3,0,7,6,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133807
  decide +kernel

theorem step209745 : Forces 13 101 12 [1,4,0,3,0,7,6,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step209746 : Forces 13 101 12 [1,4,11,3,0,7,6,0,9,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x192949264a0e21061e3148),(1,p 0xc94a49321071a2948)] ?_
  decide +kernel

theorem step301969 : Forces 13 101 13 [1,4,0,3,11,7,6,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step301970 : Forces 13 101 13 [1,4,12,3,11,7,6,0,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step301971 : Forces 13 101 13 [1,4,0,3,11,7,6,12,9,0,8,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step301972 : Forces 13 101 13 [1,4,0,3,11,7,6,0,9,12,8,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step209747 : Forces 13 101 12 [1,4,0,3,11,7,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step301969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301971⟩, True.intro⟩, step301972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301973 : Forces 13 101 13 [1,4,0,3,0,7,6,11,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301974 : Forces 13 101 13 [1,4,12,3,0,7,6,11,9,0,8,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step301975 : Forces 13 101 13 [1,4,0,3,12,7,6,11,9,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step301976 : Forces 13 101 13 [1,4,0,3,0,7,6,11,9,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step209748 : Forces 13 101 12 [1,4,0,3,0,7,6,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step301973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301974⟩, True.intro⟩, step301975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301977 : Forces 13 101 13 [1,4,0,3,0,7,6,0,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step301978 : Forces 13 101 13 [1,4,12,3,0,7,6,0,9,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step301979 : Forces 13 101 13 [1,4,0,3,12,7,6,0,9,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step301980 : Forces 13 101 13 [1,4,0,3,0,7,6,12,9,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step209749 : Forces 13 101 12 [1,4,0,3,0,7,6,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step301977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301978⟩, True.intro⟩, step301979⟩, True.intro⟩, True.intro⟩, step301980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133808 : Forces 13 101 11 [1,4,0,3,0,7,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step209745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209746⟩, True.intro⟩, step209747⟩, True.intro⟩, True.intro⟩, step209748⟩, True.intro⟩, step209749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74145 : Forces 13 101 10 [1,4,0,3,0,7,6,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133808
  decide +kernel

theorem step209750 : Forces 13 101 12 [1,4,0,3,0,7,6,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step209751 : Forces 13 101 12 [1,4,11,3,0,7,6,0,0,9,8,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step301981 : Forces 13 101 13 [1,4,0,3,11,7,6,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step301982 : Forces 13 101 13 [1,4,12,3,11,7,6,0,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step301983 : Forces 13 101 13 [1,4,0,3,11,7,6,12,0,9,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step301984 : Forces 13 101 13 [1,4,0,3,11,7,6,0,12,9,8,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step209752 : Forces 13 101 12 [1,4,0,3,11,7,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step301981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301983⟩, step301984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209753 : Forces 13 101 12 [1,4,0,3,0,7,6,11,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step301985 : Forces 13 101 13 [1,4,0,3,0,7,6,0,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step301986 : Forces 13 101 13 [1,4,12,3,0,7,6,0,11,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step301987 : Forces 13 101 13 [1,4,0,3,12,7,6,0,11,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step417914 : Forces 13 101 15 [1,4,0,3,0,7,6,12,11,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step417915 : Forces 13 101 15 [1,4,14,3,0,7,6,12,11,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step417916 : Forces 13 101 15 [1,4,0,3,14,7,6,12,11,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step376453 : Forces 13 101 14 [1,4,0,3,0,7,6,12,11,9,8,2] [] Required := by
  refine splitGap ?_ step417914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417915⟩, True.intro⟩, step417916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301988 : Forces 13 101 13 [1,4,0,3,0,7,6,12,11,9,8,2] [] Required := by
  refine advance 5 7 ?_ step376453
  decide +kernel

theorem step209754 : Forces 13 101 12 [1,4,0,3,0,7,6,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step301985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301986⟩, True.intro⟩, step301987⟩, True.intro⟩, True.intro⟩, step301988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133809 : Forces 13 101 11 [1,4,0,3,0,7,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step209750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209751⟩, True.intro⟩, step209752⟩, True.intro⟩, True.intro⟩, step209753⟩, step209754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74146 : Forces 13 101 10 [1,4,0,3,0,7,6,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step133809
  decide +kernel

theorem step34738 : Forces 13 101 9 [1,4,0,3,0,7,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step74141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74142⟩, True.intro⟩, step74143⟩, True.intro⟩, True.intro⟩, step74144⟩, step74145⟩, step74146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15479 : Forces 13 101 8 [1,4,0,3,0,7,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step34732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34733⟩, True.intro⟩, step34734⟩, True.intro⟩, True.intro⟩, step34735⟩, step34736⟩, step34737⟩, step34738⟩, True.intro⟩
  decide +kernel

theorem step34739 : Forces 13 101 9 [1,4,0,3,0,0,6,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step34740 : Forces 13 101 9 [1,4,8,3,0,0,6,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step34741 : Forces 13 101 9 [1,4,0,3,8,0,6,7,0,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x65964c4a0524e44831441882c518828c2),(555,p 0x65964a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step74147 : Forces 13 101 10 [1,4,0,3,0,8,6,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step74148 : Forces 13 101 10 [1,4,9,3,0,8,6,7,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step74149 : Forces 13 101 10 [1,4,0,3,9,8,6,7,0,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x19659312814938a4984a4a3c618830c2)] ?_
  decide +kernel

theorem step74150 : Forces 13 101 10 [1,4,0,3,0,8,6,7,9,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step133810 : Forces 13 101 11 [1,4,0,3,0,8,6,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133811 : Forces 13 101 11 [1,4,10,3,0,8,6,7,0,9,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step133812 : Forces 13 101 11 [1,4,0,3,10,8,6,7,0,9,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step133813 : Forces 13 101 11 [1,4,0,3,0,8,6,7,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step133814 : Forces 13 101 11 [1,4,0,3,0,8,6,7,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step74151 : Forces 13 101 10 [1,4,0,3,0,8,6,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step133810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133811⟩, True.intro⟩, step133812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133813⟩, True.intro⟩, step133814⟩, True.intro⟩
  decide +kernel

theorem step133815 : Forces 13 101 11 [1,4,0,3,0,8,6,7,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step133816 : Forces 13 101 11 [1,4,10,3,0,8,6,7,0,0,9,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step133817 : Forces 13 101 11 [1,4,0,3,10,8,6,7,0,0,9,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step301989 : Forces 13 101 13 [1,4,0,3,0,8,6,7,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301990 : Forces 13 101 13 [1,4,12,3,0,8,6,7,10,0,9,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step301991 : Forces 13 101 13 [1,4,0,3,12,8,6,7,10,0,9,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step301992 : Forces 13 101 13 [1,4,0,3,0,8,6,7,10,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step209755 : Forces 13 101 12 [1,4,0,3,0,8,6,7,10,0,9,2] [] Required := by
  refine splitGap ?_ step301989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301990⟩, True.intro⟩, step301991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133818 : Forces 13 101 11 [1,4,0,3,0,8,6,7,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step209755
  decide +kernel

theorem step133819 : Forces 13 101 11 [1,4,0,3,0,8,6,7,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step74152 : Forces 13 101 10 [1,4,0,3,0,8,6,7,0,0,9,2] [] Required := by
  refine splitGap ?_ step133815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133816⟩, True.intro⟩, step133817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133818⟩, step133819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34742 : Forces 13 101 9 [1,4,0,3,0,8,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step74147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74148⟩, True.intro⟩, step74149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74150⟩, step74151⟩, step74152⟩, True.intro⟩
  decide +kernel

theorem step74153 : Forces 13 101 10 [1,4,0,3,0,0,6,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step74154 : Forces 13 101 10 [1,4,9,3,0,0,6,7,8,0,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step74155 : Forces 13 101 10 [1,4,0,3,9,0,6,7,8,0,0,2] [] Required := by
  refine priced 10006 [(127,p 0x32c98a48c520628e549314498844718838c2),(632,p 0x32c98a48c520528e4c831439882c518828c2),(254,p 0x32c98a48a520528e4c731431882c518828c2)] ?_
  decide +kernel

theorem step74156 : Forces 13 101 10 [1,4,0,3,0,9,6,7,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step74157 : Forces 13 101 10 [1,4,0,3,0,0,6,7,8,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x19316a18b48c5a09a239482c518828c2),(666,p 0xc98b50c5a489e314824418820c2)] ?_
  decide +kernel

theorem step133820 : Forces 13 101 11 [1,4,0,3,0,0,6,7,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step133821 : Forces 13 101 11 [1,4,10,3,0,0,6,7,8,0,9,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step133822 : Forces 13 101 11 [1,4,0,3,10,0,6,7,8,0,9,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step301993 : Forces 13 101 13 [1,4,0,3,0,10,6,7,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301994 : Forces 13 101 13 [1,4,12,3,0,10,6,7,8,0,9,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step301995 : Forces 13 101 13 [1,4,0,3,12,10,6,7,8,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step301996 : Forces 13 101 13 [1,4,0,3,0,10,6,7,8,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step209756 : Forces 13 101 12 [1,4,0,3,0,10,6,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step301993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301994⟩, True.intro⟩, step301995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133823 : Forces 13 101 11 [1,4,0,3,0,10,6,7,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step209756
  decide +kernel

theorem step133824 : Forces 13 101 11 [1,4,0,3,0,0,6,7,8,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step74158 : Forces 13 101 10 [1,4,0,3,0,0,6,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step133820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133821⟩, True.intro⟩, step133822⟩, step133823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34743 : Forces 13 101 9 [1,4,0,3,0,0,6,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step74153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74154⟩, True.intro⟩, step74155⟩, step74156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74157⟩, step74158⟩, True.intro⟩
  decide +kernel

theorem step74159 : Forces 13 101 10 [1,4,0,3,0,0,6,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74160 : Forces 13 101 10 [1,4,9,3,0,0,6,7,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step74161 : Forces 13 101 10 [1,4,0,3,9,0,6,7,0,8,0,2] [] Required := by
  refine priced 84 [(3,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a0524e4c831441882c518828c2),(3,p 0x3262d464a4a0524e44831441882c518828c2),(2,p 0x3262d464a4a0524e44731439882c518828c2)] ?_
  decide +kernel

theorem step133825 : Forces 13 101 11 [1,4,0,3,0,9,6,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133826 : Forces 13 101 11 [1,4,10,3,0,9,6,7,0,8,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step133827 : Forces 13 101 11 [1,4,0,3,10,9,6,7,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step133828 : Forces 13 101 11 [1,4,0,3,0,9,6,7,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step209757 : Forces 13 101 12 [1,4,0,3,0,9,6,7,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step209758 : Forces 13 101 12 [1,4,11,3,0,9,6,7,0,8,10,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step209759 : Forces 13 101 12 [1,4,0,3,11,9,6,7,0,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step209760 : Forces 13 101 12 [1,4,0,3,0,9,6,7,11,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step133829 : Forces 13 101 11 [1,4,0,3,0,9,6,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step209757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209758⟩, True.intro⟩, step209759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74162 : Forces 13 101 10 [1,4,0,3,0,9,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step133825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133826⟩, True.intro⟩, step133827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133828⟩, True.intro⟩, step133829⟩, True.intro⟩
  decide +kernel

theorem step74163 : Forces 13 101 10 [1,4,0,3,0,0,6,7,9,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x19316a18b48c5a09a239482c518828c2),(666,p 0xc98b50c5a489e314824418820c2)] ?_
  decide +kernel

theorem step133830 : Forces 13 101 11 [1,4,0,3,0,0,6,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step133831 : Forces 13 101 11 [1,4,10,3,0,0,6,7,0,8,9,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step133832 : Forces 13 101 11 [1,4,0,3,10,0,6,7,0,8,9,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step301997 : Forces 13 101 13 [1,4,0,3,0,10,6,7,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step301998 : Forces 13 101 13 [1,4,12,3,0,10,6,7,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step417917 : Forces 13 101 15 [1,4,0,3,12,10,6,7,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417918 : Forces 13 101 15 [1,4,14,3,12,10,6,7,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step417919 : Forces 13 101 15 [1,4,0,3,12,10,6,7,14,8,9,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step376454 : Forces 13 101 14 [1,4,0,3,12,10,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step417917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301999 : Forces 13 101 13 [1,4,0,3,12,10,6,7,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step376454
  decide +kernel

theorem step302000 : Forces 13 101 13 [1,4,0,3,0,10,6,7,12,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step209761 : Forces 13 101 12 [1,4,0,3,0,10,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step301997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301998⟩, True.intro⟩, step301999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133833 : Forces 13 101 11 [1,4,0,3,0,10,6,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step209761
  decide +kernel

theorem step133834 : Forces 13 101 11 [1,4,0,3,0,0,6,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step74164 : Forces 13 101 10 [1,4,0,3,0,0,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step133830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133831⟩, True.intro⟩, step133832⟩, step133833⟩, True.intro⟩, True.intro⟩, step133834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34744 : Forces 13 101 9 [1,4,0,3,0,0,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step74159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74160⟩, True.intro⟩, step74161⟩, step74162⟩, True.intro⟩, True.intro⟩, step74163⟩, True.intro⟩, step74164⟩, True.intro⟩
  decide +kernel

theorem step74165 : Forces 13 101 10 [1,4,0,3,0,0,6,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74166 : Forces 13 101 10 [1,4,9,3,0,0,6,7,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step209762 : Forces 13 101 12 [1,4,0,3,9,0,6,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step209763 : Forces 13 101 12 [1,4,11,3,9,0,6,7,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step209764 : Forces 13 101 12 [1,4,0,3,9,11,6,7,0,0,8,2] [] Required := by
  refine priced 9997 [(294,p 0x65931281493894984a4a34618830c2),(294,p 0x32c98940a49c4a4c34618830c2),(294,p 0x32c98940a49c4a4c34518828c2),(1177,p 0x5294)] ?_
  decide +kernel

theorem step209765 : Forces 13 101 12 [1,4,0,3,9,0,6,7,11,0,8,2] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e4c831441882c518828c2),(370,p 0x64c524529044731439882c518828c2)] ?_
  decide +kernel

theorem step417920 : Forces 13 101 15 [1,4,0,3,9,0,6,7,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step417921 : Forces 13 101 15 [1,4,14,3,9,0,6,7,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step438434 : Forces 13 101 16 [1,4,0,3,9,14,6,7,0,11,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438435 : Forces 13 101 16 [1,4,15,3,9,14,6,7,0,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step438436 : Forces 13 101 16 [1,4,0,3,9,14,6,7,15,11,8,2] [] Required := by
  refine collision 4 8 8 12 36 ?_
  decide +kernel

theorem step417922 : Forces 13 101 15 [1,4,0,3,9,14,6,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step438434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417923 : Forces 13 101 15 [1,4,0,3,9,0,6,7,14,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step376455 : Forces 13 101 14 [1,4,0,3,9,0,6,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step417920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417921⟩, True.intro⟩, True.intro⟩, step417922⟩, True.intro⟩, True.intro⟩, step417923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302001 : Forces 13 101 13 [1,4,0,3,9,0,6,7,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step376455
  decide +kernel

theorem step209766 : Forces 13 101 12 [1,4,0,3,9,0,6,7,0,11,8,2] [] Required := by
  refine advance 3 5 ?_ step302001
  decide +kernel

theorem step133835 : Forces 13 101 11 [1,4,0,3,9,0,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step209762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209763⟩, True.intro⟩, True.intro⟩, step209764⟩, True.intro⟩, True.intro⟩, step209765⟩, step209766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74167 : Forces 13 101 10 [1,4,0,3,9,0,6,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133835
  decide +kernel

theorem step209767 : Forces 13 101 12 [1,4,0,3,0,9,6,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step209768 : Forces 13 101 12 [1,4,11,3,0,9,6,7,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step209769 : Forces 13 101 12 [1,4,0,3,11,9,6,7,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step302002 : Forces 13 101 13 [1,4,0,3,0,9,6,7,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302003 : Forces 13 101 13 [1,4,12,3,0,9,6,7,11,0,8,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step302004 : Forces 13 101 13 [1,4,0,3,12,9,6,7,11,0,8,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step302005 : Forces 13 101 13 [1,4,0,3,0,9,6,7,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step209770 : Forces 13 101 12 [1,4,0,3,0,9,6,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step302002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302003⟩, True.intro⟩, step302004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302006 : Forces 13 101 13 [1,4,0,3,0,9,6,7,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302007 : Forces 13 101 13 [1,4,12,3,0,9,6,7,0,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step302008 : Forces 13 101 13 [1,4,0,3,12,9,6,7,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step302009 : Forces 13 101 13 [1,4,0,3,0,9,6,7,12,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step209771 : Forces 13 101 12 [1,4,0,3,0,9,6,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step302006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302007⟩, True.intro⟩, step302008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133836 : Forces 13 101 11 [1,4,0,3,0,9,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step209767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209768⟩, True.intro⟩, step209769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209770⟩, step209771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74168 : Forces 13 101 10 [1,4,0,3,0,9,6,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133836
  decide +kernel

theorem step209772 : Forces 13 101 12 [1,4,0,3,0,0,6,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step209773 : Forces 13 101 12 [1,4,11,3,0,0,6,7,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step209774 : Forces 13 101 12 [1,4,0,3,11,0,6,7,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step302010 : Forces 13 101 13 [1,4,0,3,0,11,6,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302011 : Forces 13 101 13 [1,4,12,3,0,11,6,7,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step302012 : Forces 13 101 13 [1,4,0,3,12,11,6,7,9,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step302013 : Forces 13 101 13 [1,4,0,3,0,11,6,7,9,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step209775 : Forces 13 101 12 [1,4,0,3,0,11,6,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step302010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302011⟩, True.intro⟩, step302012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209776 : Forces 13 101 12 [1,4,0,3,0,0,6,7,9,11,8,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step133837 : Forces 13 101 11 [1,4,0,3,0,0,6,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step209772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209773⟩, True.intro⟩, step209774⟩, step209775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74169 : Forces 13 101 10 [1,4,0,3,0,0,6,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133837
  decide +kernel

theorem step209777 : Forces 13 101 12 [1,4,0,3,0,0,6,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step209778 : Forces 13 101 12 [1,4,11,3,0,0,6,7,0,9,8,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step302014 : Forces 13 101 13 [1,4,0,3,11,0,6,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302015 : Forces 13 101 13 [1,4,12,3,11,0,6,7,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step438437 : Forces 13 101 16 [1,4,0,3,11,12,6,7,0,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438438 : Forces 13 101 16 [1,4,15,3,11,12,6,7,0,9,8,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step438439 : Forces 13 101 16 [1,4,0,3,11,12,6,7,15,9,8,2] [] Required := by
  refine collision 3 7 8 11 32 ?_
  decide +kernel

theorem step417924 : Forces 13 101 15 [1,4,0,3,11,12,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step438437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376456 : Forces 13 101 14 [1,4,0,3,11,12,6,7,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step417924
  decide +kernel

theorem step302016 : Forces 13 101 13 [1,4,0,3,11,12,6,7,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step376456
  decide +kernel

theorem step302017 : Forces 13 101 13 [1,4,0,3,11,0,6,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step209779 : Forces 13 101 12 [1,4,0,3,11,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step302014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302015⟩, True.intro⟩, True.intro⟩, step302016⟩, True.intro⟩, True.intro⟩, step302017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209780 : Forces 13 101 12 [1,4,0,3,0,11,6,7,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step209781 : Forces 13 101 12 [1,4,0,3,0,0,6,7,11,9,8,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step133838 : Forces 13 101 11 [1,4,0,3,0,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step209777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209778⟩, True.intro⟩, step209779⟩, step209780⟩, True.intro⟩, True.intro⟩, step209781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74170 : Forces 13 101 10 [1,4,0,3,0,0,6,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step133838
  decide +kernel

theorem step34745 : Forces 13 101 9 [1,4,0,3,0,0,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step74165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74166⟩, True.intro⟩, step74167⟩, step74168⟩, True.intro⟩, True.intro⟩, step74169⟩, step74170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15480 : Forces 13 101 8 [1,4,0,3,0,0,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step34739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34740⟩, True.intro⟩, step34741⟩, step34742⟩, True.intro⟩, True.intro⟩, step34743⟩, step34744⟩, step34745⟩, True.intro⟩
  decide +kernel

end Pure13L101
