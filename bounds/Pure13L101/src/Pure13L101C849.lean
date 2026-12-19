import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32281 : Forces 13 101 9 [1,3,0,7,0,5,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step32282 : Forces 13 101 9 [1,3,8,7,0,5,6,0,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step32283 : Forces 13 101 9 [1,3,0,7,8,5,6,0,0,0,0,2] [] Required := by
  refine priced 5001 [(64,p 0x65965931071483094144a083c718838c2),(449,p 0x32cb2a928388418420a2c518828c2),(769,p 0x32aa64210),(64,p 0xcaa4a52)] ?_
  decide +kernel

theorem step68783 : Forces 13 101 10 [1,3,0,7,0,5,6,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step68784 : Forces 13 101 10 [1,3,9,7,0,5,6,8,0,0,0,2] [] Required := by
  refine collision 1 4 5 8 19 ?_
  decide +kernel

theorem step68785 : Forces 13 101 10 [1,3,0,7,9,5,6,8,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step68786 : Forces 13 101 10 [1,3,0,7,0,5,6,8,9,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step125600 : Forces 13 101 11 [1,3,0,7,0,5,6,8,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125601 : Forces 13 101 11 [1,3,10,7,0,5,6,8,0,9,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step125602 : Forces 13 101 11 [1,3,0,7,10,5,6,8,0,9,0,2] [] Required := by
  refine priced 10006 [(556,p 0xc98b519312818938a498524a3c718838c2),(555,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step125603 : Forces 13 101 11 [1,3,0,7,0,5,6,8,10,9,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step125604 : Forces 13 101 11 [1,3,0,7,0,5,6,8,0,9,10,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step68787 : Forces 13 101 10 [1,3,0,7,0,5,6,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step125600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125601⟩, True.intro⟩, step125602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125603⟩, True.intro⟩, step125604⟩, True.intro⟩
  decide +kernel

theorem step68788 : Forces 13 101 10 [1,3,0,7,0,5,6,8,0,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32284 : Forces 13 101 9 [1,3,0,7,0,5,6,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step68783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68784⟩, True.intro⟩, step68785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68786⟩, step68787⟩, step68788⟩, True.intro⟩
  decide +kernel

theorem step68789 : Forces 13 101 10 [1,3,0,7,0,5,6,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step68790 : Forces 13 101 10 [1,3,9,7,0,5,6,0,8,0,0,2] [] Required := by
  refine priced 5000 [(135,p 0x32c98a495250712830f1ca40c51852882942),(608,p 0x6593149264a0e21061e3148),(203,p 0x6552949264a0e21061a2948)] ?_
  decide +kernel

theorem step68791 : Forces 13 101 10 [1,3,0,7,9,5,6,0,8,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x32c98a499290714830941442083c618830c2),(277,p 0x1964c524a928389418420a34518828c2),(1945,p 0x2e5294)] ?_
  decide +kernel

theorem step68792 : Forces 13 101 10 [1,3,0,7,0,5,6,9,8,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step68793 : Forces 13 101 10 [1,3,0,7,0,5,6,0,8,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step68794 : Forces 13 101 10 [1,3,0,7,0,5,6,0,8,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32285 : Forces 13 101 9 [1,3,0,7,0,5,6,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step68789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68790⟩, True.intro⟩, step68791⟩, True.intro⟩, True.intro⟩, step68792⟩, True.intro⟩, step68793⟩, step68794⟩, True.intro⟩
  decide +kernel

theorem step68795 : Forces 13 101 10 [1,3,0,7,0,5,6,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step68796 : Forces 13 101 10 [1,3,9,7,0,5,6,0,0,8,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d4655290714831120a40e51872883942),(833,p 0x64c5a8ca64a0e21061e3148),(1000,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step125605 : Forces 13 101 11 [1,3,0,7,9,5,6,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step125606 : Forces 13 101 11 [1,3,10,7,9,5,6,0,0,8,0,2] [] Required := by
  refine collision 1 4 4 7 20 ?_
  decide +kernel

theorem step125607 : Forces 13 101 11 [1,3,0,7,9,5,6,10,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step125608 : Forces 13 101 11 [1,3,0,7,9,5,6,0,10,8,0,2] [] Required := by
  refine priced 5002 [(345,p 0x19316a18b499290714830941442083c618830c2),(172,p 0x64c5a842101c318818c2),(1552,p 0x5ad6)] ?_
  decide +kernel

theorem step125609 : Forces 13 101 11 [1,3,0,7,9,5,6,0,0,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step68797 : Forces 13 101 10 [1,3,0,7,9,5,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step125605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125607⟩, step125608⟩, True.intro⟩, step125609⟩, True.intro⟩
  decide +kernel

theorem step125610 : Forces 13 101 11 [1,3,0,7,0,5,6,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125611 : Forces 13 101 11 [1,3,10,7,0,5,6,9,0,8,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step125612 : Forces 13 101 11 [1,3,0,7,10,5,6,9,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step125613 : Forces 13 101 11 [1,3,0,7,0,5,6,9,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step125614 : Forces 13 101 11 [1,3,0,7,0,5,6,9,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step68798 : Forces 13 101 10 [1,3,0,7,0,5,6,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step125610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125611⟩, True.intro⟩, step125612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125613⟩, True.intro⟩, step125614⟩, True.intro⟩
  decide +kernel

theorem step68799 : Forces 13 101 10 [1,3,0,7,0,5,6,0,9,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step68800 : Forces 13 101 10 [1,3,0,7,0,5,6,0,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32286 : Forces 13 101 9 [1,3,0,7,0,5,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step68795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68796⟩, True.intro⟩, step68797⟩, True.intro⟩, True.intro⟩, step68798⟩, step68799⟩, True.intro⟩, step68800⟩, True.intro⟩
  decide +kernel

theorem step68801 : Forces 13 101 10 [1,3,0,7,0,5,6,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step68802 : Forces 13 101 10 [1,3,9,7,0,5,6,0,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step289655 : Forces 13 101 13 [1,3,0,7,9,5,6,0,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step289656 : Forces 13 101 13 [1,3,12,7,9,5,6,0,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step289657 : Forces 13 101 13 [1,3,0,7,9,5,6,12,0,0,8,2] [] Required := by
  refine priced 9997 [(370,p 0x659312814938a4984a4a3c718838c2),(741,p 0xcaa4a5024418820c2),(2963,p 0x2a4a52)] ?_
  decide +kernel

theorem step369158 : Forces 13 101 14 [1,3,0,7,9,5,6,0,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369159 : Forces 13 101 14 [1,3,13,7,9,5,6,0,12,0,8,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step369160 : Forces 13 101 14 [1,3,0,7,9,5,6,13,12,0,8,2] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step369161 : Forces 13 101 14 [1,3,0,7,9,5,6,0,12,13,8,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step289658 : Forces 13 101 13 [1,3,0,7,9,5,6,0,12,0,8,2] [] Required := by
  refine splitGap ?_ step369158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369160⟩, True.intro⟩, step369161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289659 : Forces 13 101 13 [1,3,0,7,9,5,6,0,0,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step199658 : Forces 13 101 12 [1,3,0,7,9,5,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step289655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289657⟩, step289658⟩, step289659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125615 : Forces 13 101 11 [1,3,0,7,9,5,6,0,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step199658
  decide +kernel

theorem step68803 : Forces 13 101 10 [1,3,0,7,9,5,6,0,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125615
  decide +kernel

theorem step289660 : Forces 13 101 13 [1,3,0,7,0,5,6,9,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step289661 : Forces 13 101 13 [1,3,12,7,0,5,6,9,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step369162 : Forces 13 101 14 [1,3,0,7,12,5,6,9,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step369163 : Forces 13 101 14 [1,3,13,7,12,5,6,9,0,0,8,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step414211 : Forces 13 101 15 [1,3,0,7,12,5,6,9,13,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414212 : Forces 13 101 15 [1,3,14,7,12,5,6,9,13,0,8,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step414213 : Forces 13 101 15 [1,3,0,7,12,5,6,9,13,14,8,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step369164 : Forces 13 101 14 [1,3,0,7,12,5,6,9,13,0,8,2] [] Required := by
  refine splitGap ?_ step414211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369165 : Forces 13 101 14 [1,3,0,7,12,5,6,9,0,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step289662 : Forces 13 101 13 [1,3,0,7,12,5,6,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step369162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369164⟩, step369165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369166 : Forces 13 101 14 [1,3,0,7,0,5,6,9,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369167 : Forces 13 101 14 [1,3,13,7,0,5,6,9,12,0,8,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step369168 : Forces 13 101 14 [1,3,0,7,13,5,6,9,12,0,8,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step369169 : Forces 13 101 14 [1,3,0,7,0,5,6,9,12,13,8,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step289663 : Forces 13 101 13 [1,3,0,7,0,5,6,9,12,0,8,2] [] Required := by
  refine splitGap ?_ step369166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369167⟩, True.intro⟩, step369168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289664 : Forces 13 101 13 [1,3,0,7,0,5,6,9,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step199659 : Forces 13 101 12 [1,3,0,7,0,5,6,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step289660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289661⟩, True.intro⟩, step289662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289663⟩, step289664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125616 : Forces 13 101 11 [1,3,0,7,0,5,6,9,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step199659
  decide +kernel

theorem step68804 : Forces 13 101 10 [1,3,0,7,0,5,6,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125616
  decide +kernel

theorem step289665 : Forces 13 101 13 [1,3,0,7,0,5,6,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step369170 : Forces 13 101 14 [1,3,12,7,0,5,6,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step369171 : Forces 13 101 14 [1,3,12,7,13,5,6,0,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step369172 : Forces 13 101 14 [1,3,12,7,0,5,6,13,9,0,8,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step369173 : Forces 13 101 14 [1,3,12,7,0,5,6,0,9,13,8,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step289666 : Forces 13 101 13 [1,3,12,7,0,5,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step369170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369171⟩, True.intro⟩, True.intro⟩, step369172⟩, True.intro⟩, step369173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369174 : Forces 13 101 14 [1,3,0,7,12,5,6,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369175 : Forces 13 101 14 [1,3,13,7,12,5,6,0,9,0,8,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step369176 : Forces 13 101 14 [1,3,0,7,12,5,6,13,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step369177 : Forces 13 101 14 [1,3,0,7,12,5,6,0,9,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step289667 : Forces 13 101 13 [1,3,0,7,12,5,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step369174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369176⟩, True.intro⟩, step369177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369178 : Forces 13 101 14 [1,3,0,7,0,5,6,12,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369179 : Forces 13 101 14 [1,3,13,7,0,5,6,12,9,0,8,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step369180 : Forces 13 101 14 [1,3,0,7,13,5,6,12,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step369181 : Forces 13 101 14 [1,3,0,7,0,5,6,12,9,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step289668 : Forces 13 101 13 [1,3,0,7,0,5,6,12,9,0,8,2] [] Required := by
  refine splitGap ?_ step369178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369179⟩, True.intro⟩, step369180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369182 : Forces 13 101 14 [1,3,0,7,0,5,6,0,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369183 : Forces 13 101 14 [1,3,13,7,0,5,6,0,9,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step369184 : Forces 13 101 14 [1,3,0,7,13,5,6,0,9,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step369185 : Forces 13 101 14 [1,3,0,7,0,5,6,13,9,12,8,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step289669 : Forces 13 101 13 [1,3,0,7,0,5,6,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step369182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369183⟩, True.intro⟩, step369184⟩, True.intro⟩, True.intro⟩, step369185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199660 : Forces 13 101 12 [1,3,0,7,0,5,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step289665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289666⟩, True.intro⟩, step289667⟩, True.intro⟩, True.intro⟩, step289668⟩, True.intro⟩, step289669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125617 : Forces 13 101 11 [1,3,0,7,0,5,6,0,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step199660
  decide +kernel

theorem step68805 : Forces 13 101 10 [1,3,0,7,0,5,6,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125617
  decide +kernel

theorem step289670 : Forces 13 101 13 [1,3,0,7,0,5,6,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step289671 : Forces 13 101 13 [1,3,12,7,0,5,6,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step289672 : Forces 13 101 13 [1,3,0,7,12,5,6,0,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step369186 : Forces 13 101 14 [1,3,0,7,0,5,6,12,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step369187 : Forces 13 101 14 [1,3,13,7,0,5,6,12,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369188 : Forces 13 101 14 [1,3,0,7,13,5,6,12,0,9,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step414214 : Forces 13 101 15 [1,3,0,7,0,5,6,12,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414215 : Forces 13 101 15 [1,3,14,7,0,5,6,12,13,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414216 : Forces 13 101 15 [1,3,0,7,14,5,6,12,13,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step369189 : Forces 13 101 14 [1,3,0,7,0,5,6,12,13,9,8,2] [] Required := by
  refine splitGap ?_ step414214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414215⟩, True.intro⟩, step414216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289673 : Forces 13 101 13 [1,3,0,7,0,5,6,12,0,9,8,2] [] Required := by
  refine splitGap ?_ step369186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369187⟩, True.intro⟩, step369188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369190 : Forces 13 101 14 [1,3,0,7,0,5,6,0,12,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369191 : Forces 13 101 14 [1,3,13,7,0,5,6,0,12,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369192 : Forces 13 101 14 [1,3,0,7,13,5,6,0,12,9,8,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step369193 : Forces 13 101 14 [1,3,0,7,0,5,6,13,12,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step289674 : Forces 13 101 13 [1,3,0,7,0,5,6,0,12,9,8,2] [] Required := by
  refine splitGap ?_ step369190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369191⟩, True.intro⟩, step369192⟩, True.intro⟩, True.intro⟩, step369193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199661 : Forces 13 101 12 [1,3,0,7,0,5,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step289670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289671⟩, True.intro⟩, step289672⟩, True.intro⟩, True.intro⟩, step289673⟩, step289674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125618 : Forces 13 101 11 [1,3,0,7,0,5,6,0,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step199661
  decide +kernel

theorem step68806 : Forces 13 101 10 [1,3,0,7,0,5,6,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step125618
  decide +kernel

theorem step32287 : Forces 13 101 9 [1,3,0,7,0,5,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step68801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68802⟩, True.intro⟩, step68803⟩, True.intro⟩, True.intro⟩, step68804⟩, step68805⟩, step68806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14469 : Forces 13 101 8 [1,3,0,7,0,5,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step32281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32282⟩, True.intro⟩, step32283⟩, True.intro⟩, True.intro⟩, step32284⟩, step32285⟩, step32286⟩, step32287⟩, True.intro⟩
  decide +kernel

theorem step32288 : Forces 13 101 9 [1,3,0,0,7,5,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step32289 : Forces 13 101 9 [1,3,8,0,7,5,6,0,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step32290 : Forces 13 101 9 [1,3,0,8,7,5,6,0,0,0,0,2] [] Required := by
  refine priced 5001 [(64,p 0x65965931071483094144a083c718838c2),(449,p 0x32cb2a928388418420a2c518828c2),(769,p 0x32aa64210),(64,p 0xcaa4a52)] ?_
  decide +kernel

theorem step32291 : Forces 13 101 9 [1,3,0,0,7,5,6,8,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step68807 : Forces 13 101 10 [1,3,0,0,7,5,6,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step68808 : Forces 13 101 10 [1,3,9,0,7,5,6,0,8,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68809 : Forces 13 101 10 [1,3,0,9,7,5,6,0,8,0,0,2] [] Required := by
  refine priced 10000 [(351,p 0x32c98a499310714830a4144a083c718838c2),(526,p 0x1964c524a928388418420a2c518828c2),(1404,p 0x2e5294)] ?_
  decide +kernel

theorem step68810 : Forces 13 101 10 [1,3,0,0,7,5,6,9,8,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step125619 : Forces 13 101 11 [1,3,0,0,7,5,6,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step125620 : Forces 13 101 11 [1,3,10,0,7,5,6,0,8,9,0,2] [] Required := by
  refine priced 10006 [(385,p 0x19316a18b499290714830a41488e41872083902),(3461,p 0x18b5884202108)] ?_
  decide +kernel

theorem step125621 : Forces 13 101 11 [1,3,0,10,7,5,6,0,8,9,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step125622 : Forces 13 101 11 [1,3,0,0,7,5,6,10,8,9,0,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step125623 : Forces 13 101 11 [1,3,0,0,7,5,6,0,8,9,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68811 : Forces 13 101 10 [1,3,0,0,7,5,6,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step125619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125620⟩, step125621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125622⟩, True.intro⟩, True.intro⟩, step125623⟩, True.intro⟩
  decide +kernel

theorem step68812 : Forces 13 101 10 [1,3,0,0,7,5,6,0,8,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32292 : Forces 13 101 9 [1,3,0,0,7,5,6,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step68807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68808⟩, step68809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68810⟩, True.intro⟩, step68811⟩, step68812⟩, True.intro⟩
  decide +kernel

theorem step68813 : Forces 13 101 10 [1,3,0,0,7,5,6,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step68814 : Forces 13 101 10 [1,3,9,0,7,5,6,0,0,8,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68815 : Forces 13 101 10 [1,3,0,9,7,5,6,0,0,8,0,2] [] Required := by
  refine priced 10006 [(556,p 0x3262d4659290714830941442083c718838c2),(555,p 0x19316a2a42101c318818c2),(1667,p 0x316b264210)] ?_
  decide +kernel

theorem step68816 : Forces 13 101 10 [1,3,0,0,7,5,6,9,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step125624 : Forces 13 101 11 [1,3,0,0,7,5,6,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step125625 : Forces 13 101 11 [1,3,10,0,7,5,6,0,9,8,0,2] [] Required := by
  refine priced 10006 [(385,p 0x19316a18b499290714830a41488e41872083902),(3461,p 0x18b5884202108)] ?_
  decide +kernel

theorem step125626 : Forces 13 101 11 [1,3,0,10,7,5,6,0,9,8,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step125627 : Forces 13 101 11 [1,3,0,0,7,5,6,10,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step125628 : Forces 13 101 11 [1,3,0,0,7,5,6,0,9,8,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68817 : Forces 13 101 10 [1,3,0,0,7,5,6,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step125624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125625⟩, step125626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125627⟩, True.intro⟩, True.intro⟩, step125628⟩, True.intro⟩
  decide +kernel

theorem step68818 : Forces 13 101 10 [1,3,0,0,7,5,6,0,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32293 : Forces 13 101 9 [1,3,0,0,7,5,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step68813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68814⟩, step68815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68816⟩, step68817⟩, True.intro⟩, step68818⟩, True.intro⟩
  decide +kernel

theorem step68819 : Forces 13 101 10 [1,3,0,0,7,5,6,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step68820 : Forces 13 101 10 [1,3,9,0,7,5,6,0,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68821 : Forces 13 101 10 [1,3,0,9,7,5,6,0,0,0,8,2] [] Required := by
  refine priced 10002 [(526,p 0x196552507128308414420834618830c2),(527,p 0x6594c841c420c2c418820c2),(3158,p 0xaa64210)] ?_
  decide +kernel

theorem step68822 : Forces 13 101 10 [1,3,0,0,7,5,6,9,0,0,8,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x655252812938d1c318818c2),(833,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step369194 : Forces 13 101 14 [1,3,0,0,7,5,6,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step369195 : Forces 13 101 14 [1,3,13,0,7,5,6,0,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step414217 : Forces 13 101 15 [1,3,0,13,7,5,6,0,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step414218 : Forces 13 101 15 [1,3,14,13,7,5,6,0,9,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step414219 : Forces 13 101 15 [1,3,0,13,7,5,6,14,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step414220 : Forces 13 101 15 [1,3,0,13,7,5,6,0,9,14,8,2] [] Required := by
  refine collision 3 7 8 11 31 ?_
  decide +kernel

theorem step369196 : Forces 13 101 14 [1,3,0,13,7,5,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step414217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414219⟩, True.intro⟩, step414220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414221 : Forces 13 101 15 [1,3,0,0,7,5,6,13,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step414222 : Forces 13 101 15 [1,3,14,0,7,5,6,13,9,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step436437 : Forces 13 101 16 [1,3,0,14,7,5,6,13,9,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436438 : Forces 13 101 16 [1,3,15,14,7,5,6,13,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step436439 : Forces 13 101 16 [1,3,0,14,7,5,6,13,9,15,8,2] [] Required := by
  refine collision 3 7 8 11 32 ?_
  decide +kernel

theorem step414223 : Forces 13 101 15 [1,3,0,14,7,5,6,13,9,0,8,2] [] Required := by
  refine splitGap ?_ step436437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414224 : Forces 13 101 15 [1,3,0,0,7,5,6,13,9,14,8,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step369197 : Forces 13 101 14 [1,3,0,0,7,5,6,13,9,0,8,2] [] Required := by
  refine splitGap ?_ step414221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414222⟩, step414223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414225 : Forces 13 101 15 [1,3,0,0,7,5,6,0,9,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step414226 : Forces 13 101 15 [1,3,14,0,7,5,6,0,9,13,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step414227 : Forces 13 101 15 [1,3,0,14,7,5,6,0,9,13,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step414228 : Forces 13 101 15 [1,3,0,0,7,5,6,14,9,13,8,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step369198 : Forces 13 101 14 [1,3,0,0,7,5,6,0,9,13,8,2] [] Required := by
  refine splitGap ?_ step414225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414226⟩, step414227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289675 : Forces 13 101 13 [1,3,0,0,7,5,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step369194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369195⟩, step369196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369197⟩, True.intro⟩, step369198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199662 : Forces 13 101 12 [1,3,0,0,7,5,6,0,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step289675
  decide +kernel

theorem step125629 : Forces 13 101 11 [1,3,0,0,7,5,6,0,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step199662
  decide +kernel

theorem step68823 : Forces 13 101 10 [1,3,0,0,7,5,6,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125629
  decide +kernel

theorem step68824 : Forces 13 101 10 [1,3,0,0,7,5,6,0,0,9,8,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step32294 : Forces 13 101 9 [1,3,0,0,7,5,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step68819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68820⟩, step68821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68822⟩, step68823⟩, step68824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14470 : Forces 13 101 8 [1,3,0,0,7,5,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step32288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32289⟩, step32290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32291⟩, step32292⟩, step32293⟩, step32294⟩, True.intro⟩
  decide +kernel

theorem step32295 : Forces 13 101 9 [1,3,0,0,0,5,6,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step32296 : Forces 13 101 9 [1,3,8,0,0,5,6,7,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step68825 : Forces 13 101 10 [1,3,0,8,0,5,6,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step68826 : Forces 13 101 10 [1,3,9,8,0,5,6,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step68827 : Forces 13 101 10 [1,3,0,8,9,5,6,7,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step68828 : Forces 13 101 10 [1,3,0,8,0,5,6,7,9,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step125630 : Forces 13 101 11 [1,3,0,8,0,5,6,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125631 : Forces 13 101 11 [1,3,10,8,0,5,6,7,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step125632 : Forces 13 101 11 [1,3,0,8,10,5,6,7,0,9,0,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step125633 : Forces 13 101 11 [1,3,0,8,0,5,6,7,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step414229 : Forces 13 101 15 [1,3,0,8,0,5,6,7,0,9,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step414230 : Forces 13 101 15 [1,3,14,8,0,5,6,7,0,9,10,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step414231 : Forces 13 101 15 [1,3,0,8,14,5,6,7,0,9,10,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step414232 : Forces 13 101 15 [1,3,0,8,0,5,6,7,14,9,10,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step369199 : Forces 13 101 14 [1,3,0,8,0,5,6,7,0,9,10,2] [] Required := by
  refine splitGap ?_ step414229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414230⟩, True.intro⟩, step414231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289676 : Forces 13 101 13 [1,3,0,8,0,5,6,7,0,9,10,2] [] Required := by
  refine advance 6 8 ?_ step369199
  decide +kernel

theorem step199663 : Forces 13 101 12 [1,3,0,8,0,5,6,7,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step289676
  decide +kernel

theorem step125634 : Forces 13 101 11 [1,3,0,8,0,5,6,7,0,9,10,2] [] Required := by
  refine advance 5 7 ?_ step199663
  decide +kernel

theorem step68829 : Forces 13 101 10 [1,3,0,8,0,5,6,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step125630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125631⟩, True.intro⟩, step125632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125633⟩, True.intro⟩, step125634⟩, True.intro⟩
  decide +kernel

theorem step68830 : Forces 13 101 10 [1,3,0,8,0,5,6,7,0,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32297 : Forces 13 101 9 [1,3,0,8,0,5,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step68825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68826⟩, True.intro⟩, step68827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68828⟩, step68829⟩, step68830⟩, True.intro⟩
  decide +kernel

theorem step32298 : Forces 13 101 9 [1,3,0,0,8,5,6,7,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step32299 : Forces 13 101 9 [1,3,0,0,0,5,6,7,8,0,0,2] [] Required := by
  refine priced 10006 [(189,p 0x659314918a40c51c628c4d344718838c2),(786,p 0x32c98a48a520528e44d24418820c2),(63,p 0xcb252923cb24418820c2),(629,p 0x3252943491c318818c2),(754,p 0xc5ac2108)] ?_
  decide +kernel

theorem step68831 : Forces 13 101 10 [1,3,0,0,0,5,6,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step68832 : Forces 13 101 10 [1,3,9,0,0,5,6,7,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step125635 : Forces 13 101 11 [1,3,0,9,0,5,6,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125636 : Forces 13 101 11 [1,3,10,9,0,5,6,7,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step125637 : Forces 13 101 11 [1,3,0,9,10,5,6,7,0,8,0,2] [] Required := by
  refine priced 10006 [(556,p 0xc98b519312818938a498524a3c718838c2),(555,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step125638 : Forces 13 101 11 [1,3,0,9,0,5,6,7,10,8,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step125639 : Forces 13 101 11 [1,3,0,9,0,5,6,7,0,8,10,2] [] Required := by
  refine collision 5 8 9 11 18 ?_
  decide +kernel

theorem step68833 : Forces 13 101 10 [1,3,0,9,0,5,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step125635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125636⟩, True.intro⟩, step125637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125638⟩, True.intro⟩, step125639⟩, True.intro⟩
  decide +kernel

theorem step68834 : Forces 13 101 10 [1,3,0,0,9,5,6,7,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step68835 : Forces 13 101 10 [1,3,0,0,0,5,6,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step68836 : Forces 13 101 10 [1,3,0,0,0,5,6,7,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32300 : Forces 13 101 9 [1,3,0,0,0,5,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step68831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68832⟩, step68833⟩, step68834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68835⟩, True.intro⟩, step68836⟩, True.intro⟩
  decide +kernel

theorem step68837 : Forces 13 101 10 [1,3,0,0,0,5,6,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step68838 : Forces 13 101 10 [1,3,9,0,0,5,6,7,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step289677 : Forces 13 101 13 [1,3,0,9,0,5,6,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step289678 : Forces 13 101 13 [1,3,12,9,0,5,6,7,0,0,8,2] [] Required := by
  refine priced 10000 [(1667,p 0xca64a5025271e2948),(1666,p 0x194c94a0314a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step289679 : Forces 13 101 13 [1,3,0,9,12,5,6,7,0,0,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x32a92940949c4a4c24418820c2),(1666,p 0x2a4a52),(1667,p 0x5294)] ?_
  decide +kernel

theorem step414233 : Forces 13 101 15 [1,3,0,9,0,5,6,7,12,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step414234 : Forces 13 101 15 [1,3,14,9,0,5,6,7,12,0,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step414235 : Forces 13 101 15 [1,3,0,9,14,5,6,7,12,0,8,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step436440 : Forces 13 101 16 [1,3,0,9,0,5,6,7,12,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436441 : Forces 13 101 16 [1,3,15,9,0,5,6,7,12,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step436442 : Forces 13 101 16 [1,3,0,9,15,5,6,7,12,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step414236 : Forces 13 101 15 [1,3,0,9,0,5,6,7,12,14,8,2] [] Required := by
  refine splitGap ?_ step436440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436441⟩, True.intro⟩, step436442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369200 : Forces 13 101 14 [1,3,0,9,0,5,6,7,12,0,8,2] [] Required := by
  refine splitGap ?_ step414233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414234⟩, True.intro⟩, step414235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289680 : Forces 13 101 13 [1,3,0,9,0,5,6,7,12,0,8,2] [] Required := by
  refine advance 6 8 ?_ step369200
  decide +kernel

theorem step414237 : Forces 13 101 15 [1,3,0,9,0,5,6,7,0,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step414238 : Forces 13 101 15 [1,3,14,9,0,5,6,7,0,12,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step436443 : Forces 13 101 16 [1,3,0,9,14,5,6,7,0,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436444 : Forces 13 101 16 [1,3,15,9,14,5,6,7,0,12,8,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step436445 : Forces 13 101 16 [1,3,0,9,14,5,6,7,15,12,8,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step414239 : Forces 13 101 15 [1,3,0,9,14,5,6,7,0,12,8,2] [] Required := by
  refine splitGap ?_ step436443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436446 : Forces 13 101 16 [1,3,0,9,0,5,6,7,14,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436447 : Forces 13 101 16 [1,3,15,9,0,5,6,7,14,12,8,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step436448 : Forces 13 101 16 [1,3,0,9,15,5,6,7,14,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step414240 : Forces 13 101 15 [1,3,0,9,0,5,6,7,14,12,8,2] [] Required := by
  refine splitGap ?_ step436446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436447⟩, True.intro⟩, step436448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369201 : Forces 13 101 14 [1,3,0,9,0,5,6,7,0,12,8,2] [] Required := by
  refine splitGap ?_ step414237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414238⟩, True.intro⟩, step414239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289681 : Forces 13 101 13 [1,3,0,9,0,5,6,7,0,12,8,2] [] Required := by
  refine advance 6 8 ?_ step369201
  decide +kernel

theorem step199664 : Forces 13 101 12 [1,3,0,9,0,5,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step289677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289678⟩, True.intro⟩, step289679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289680⟩, step289681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125640 : Forces 13 101 11 [1,3,0,9,0,5,6,7,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step199664
  decide +kernel

theorem step68839 : Forces 13 101 10 [1,3,0,9,0,5,6,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125640
  decide +kernel

theorem step68840 : Forces 13 101 10 [1,3,0,0,9,5,6,7,0,0,8,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x655252812938d1c318818c2),(833,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step68841 : Forces 13 101 10 [1,3,0,0,0,5,6,7,9,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step289682 : Forces 13 101 13 [1,3,0,0,0,5,6,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step289683 : Forces 13 101 13 [1,3,12,0,0,5,6,7,0,9,8,2] [] Required := by
  refine priced 5 [(1,p 0x5494a06962106),(1,p 0x1325281a2108)] ?_
  decide +kernel

theorem step414241 : Forces 13 101 15 [1,3,0,12,0,5,6,7,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step414242 : Forces 13 101 15 [1,3,14,12,0,5,6,7,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414243 : Forces 13 101 15 [1,3,0,12,14,5,6,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step414244 : Forces 13 101 15 [1,3,0,12,0,5,6,7,14,9,8,2] [] Required := by
  refine priced 3 [(1,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step369202 : Forces 13 101 14 [1,3,0,12,0,5,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step414241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414242⟩, True.intro⟩, step414243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289684 : Forces 13 101 13 [1,3,0,12,0,5,6,7,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step369202
  decide +kernel

theorem step289685 : Forces 13 101 13 [1,3,0,0,12,5,6,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step289686 : Forces 13 101 13 [1,3,0,0,0,5,6,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step199665 : Forces 13 101 12 [1,3,0,0,0,5,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step289682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289683⟩, step289684⟩, step289685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125641 : Forces 13 101 11 [1,3,0,0,0,5,6,7,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step199665
  decide +kernel

theorem step68842 : Forces 13 101 10 [1,3,0,0,0,5,6,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step125641
  decide +kernel

theorem step32301 : Forces 13 101 9 [1,3,0,0,0,5,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step68837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68838⟩, step68839⟩, step68840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68841⟩, step68842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14471 : Forces 13 101 8 [1,3,0,0,0,5,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step32295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32296⟩, step32297⟩, step32298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32299⟩, step32300⟩, step32301⟩, True.intro⟩
  decide +kernel

end Pure13L101
