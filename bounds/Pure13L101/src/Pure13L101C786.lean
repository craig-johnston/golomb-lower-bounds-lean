import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31744 : Forces 13 101 9 [1,3,0,5,0,7,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step31745 : Forces 13 101 9 [1,3,8,5,0,7,6,0,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step31746 : Forces 13 101 9 [1,3,0,5,8,7,6,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step67263 : Forces 13 101 10 [1,3,0,5,0,7,6,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step67264 : Forces 13 101 10 [1,3,9,5,0,7,6,8,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step67265 : Forces 13 101 10 [1,3,0,5,9,7,6,8,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step123040 : Forces 13 101 11 [1,3,0,5,0,7,6,8,9,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step123041 : Forces 13 101 11 [1,3,10,5,0,7,6,8,9,0,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step123042 : Forces 13 101 11 [1,3,0,5,10,7,6,8,9,0,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step123043 : Forces 13 101 11 [1,3,0,5,0,7,6,8,9,10,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step196629 : Forces 13 101 12 [1,3,0,5,0,7,6,8,9,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step196630 : Forces 13 101 12 [1,3,11,5,0,7,6,8,9,0,10,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step196631 : Forces 13 101 12 [1,3,0,5,11,7,6,8,9,0,10,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step196632 : Forces 13 101 12 [1,3,0,5,0,7,6,8,9,11,10,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step123044 : Forces 13 101 11 [1,3,0,5,0,7,6,8,9,0,10,2] [] Required := by
  refine splitGap ?_ step196629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196630⟩, True.intro⟩, step196631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67266 : Forces 13 101 10 [1,3,0,5,0,7,6,8,9,0,0,2] [] Required := by
  refine splitGap ?_ step123040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123041⟩, True.intro⟩, step123042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123043⟩, step123044⟩, True.intro⟩
  decide +kernel

theorem step123045 : Forces 13 101 11 [1,3,0,5,0,7,6,8,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123046 : Forces 13 101 11 [1,3,10,5,0,7,6,8,0,9,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step123047 : Forces 13 101 11 [1,3,0,5,10,7,6,8,0,9,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step123048 : Forces 13 101 11 [1,3,0,5,0,7,6,8,10,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step123049 : Forces 13 101 11 [1,3,0,5,0,7,6,8,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step67267 : Forces 13 101 10 [1,3,0,5,0,7,6,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step123045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123046⟩, True.intro⟩, step123047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123048⟩, True.intro⟩, step123049⟩, True.intro⟩
  decide +kernel

theorem step123050 : Forces 13 101 11 [1,3,0,5,0,7,6,8,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step123051 : Forces 13 101 11 [1,3,10,5,0,7,6,8,0,0,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step123052 : Forces 13 101 11 [1,3,0,5,10,7,6,8,0,0,9,2] [] Required := by
  refine priced 25 [(1,p 0xcb2625031271493094944a483c718838c2),(1,p 0x32c94940a49c4a4c34518828c2),(4,p 0x5294)] ?_
  decide +kernel

theorem step285949 : Forces 13 101 13 [1,3,0,5,0,7,6,8,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285950 : Forces 13 101 13 [1,3,12,5,0,7,6,8,10,0,9,2] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step285951 : Forces 13 101 13 [1,3,0,5,12,7,6,8,10,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step285952 : Forces 13 101 13 [1,3,0,5,0,7,6,8,10,12,9,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step196633 : Forces 13 101 12 [1,3,0,5,0,7,6,8,10,0,9,2] [] Required := by
  refine splitGap ?_ step285949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285950⟩, True.intro⟩, step285951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123053 : Forces 13 101 11 [1,3,0,5,0,7,6,8,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196633
  decide +kernel

theorem step123054 : Forces 13 101 11 [1,3,0,5,0,7,6,8,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step67268 : Forces 13 101 10 [1,3,0,5,0,7,6,8,0,0,9,2] [] Required := by
  refine splitGap ?_ step123050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123051⟩, True.intro⟩, step123052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123053⟩, step123054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31747 : Forces 13 101 9 [1,3,0,5,0,7,6,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step67263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67264⟩, True.intro⟩, step67265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67266⟩, step67267⟩, step67268⟩, True.intro⟩
  decide +kernel

theorem step67269 : Forces 13 101 10 [1,3,0,5,0,7,6,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step67270 : Forces 13 101 10 [1,3,9,5,0,7,6,0,8,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step67271 : Forces 13 101 10 [1,3,0,5,9,7,6,0,8,0,0,2] [] Required := by
  refine priced 10006 [(541,p 0x32c98a4992d071483094144a083c718838c2),(270,p 0xcb262924c941c420c2c418820c2),(1892,p 0x2e5294)] ?_
  decide +kernel

theorem step123055 : Forces 13 101 11 [1,3,0,5,0,7,6,9,8,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step123056 : Forces 13 101 11 [1,3,10,5,0,7,6,9,8,0,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step123057 : Forces 13 101 11 [1,3,0,5,10,7,6,9,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step123058 : Forces 13 101 11 [1,3,0,5,0,7,6,9,8,10,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step196634 : Forces 13 101 12 [1,3,0,5,0,7,6,9,8,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step196635 : Forces 13 101 12 [1,3,11,5,0,7,6,9,8,0,10,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step196636 : Forces 13 101 12 [1,3,0,5,11,7,6,9,8,0,10,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step196637 : Forces 13 101 12 [1,3,0,5,0,7,6,9,8,11,10,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step123059 : Forces 13 101 11 [1,3,0,5,0,7,6,9,8,0,10,2] [] Required := by
  refine splitGap ?_ step196634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196635⟩, True.intro⟩, step196636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67272 : Forces 13 101 10 [1,3,0,5,0,7,6,9,8,0,0,2] [] Required := by
  refine splitGap ?_ step123055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123056⟩, True.intro⟩, step123057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123058⟩, step123059⟩, True.intro⟩
  decide +kernel

theorem step67273 : Forces 13 101 10 [1,3,0,5,0,7,6,0,8,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step123060 : Forces 13 101 11 [1,3,0,5,0,7,6,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step123061 : Forces 13 101 11 [1,3,10,5,0,7,6,0,8,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step285953 : Forces 13 101 13 [1,3,0,5,10,7,6,0,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285954 : Forces 13 101 13 [1,3,12,5,10,7,6,0,8,0,9,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step285955 : Forces 13 101 13 [1,3,0,5,10,7,6,12,8,0,9,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520528e34618830c2),(454,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step285956 : Forces 13 101 13 [1,3,0,5,10,7,6,0,8,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step196638 : Forces 13 101 12 [1,3,0,5,10,7,6,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step285953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285955⟩, True.intro⟩, step285956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123062 : Forces 13 101 11 [1,3,0,5,10,7,6,0,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196638
  decide +kernel

theorem step285957 : Forces 13 101 13 [1,3,0,5,0,7,6,10,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285958 : Forces 13 101 13 [1,3,12,5,0,7,6,10,8,0,9,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step285959 : Forces 13 101 13 [1,3,0,5,12,7,6,10,8,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step285960 : Forces 13 101 13 [1,3,0,5,0,7,6,10,8,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step196639 : Forces 13 101 12 [1,3,0,5,0,7,6,10,8,0,9,2] [] Required := by
  refine splitGap ?_ step285957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285958⟩, True.intro⟩, step285959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123063 : Forces 13 101 11 [1,3,0,5,0,7,6,10,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196639
  decide +kernel

theorem step285961 : Forces 13 101 13 [1,3,0,5,0,7,6,0,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step285962 : Forces 13 101 13 [1,3,12,5,0,7,6,0,8,10,9,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step285963 : Forces 13 101 13 [1,3,0,5,12,7,6,0,8,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step285964 : Forces 13 101 13 [1,3,0,5,0,7,6,12,8,10,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step196640 : Forces 13 101 12 [1,3,0,5,0,7,6,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step285961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285962⟩, True.intro⟩, step285963⟩, True.intro⟩, True.intro⟩, step285964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123064 : Forces 13 101 11 [1,3,0,5,0,7,6,0,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step196640
  decide +kernel

theorem step67274 : Forces 13 101 10 [1,3,0,5,0,7,6,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step123060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123061⟩, True.intro⟩, step123062⟩, True.intro⟩, True.intro⟩, step123063⟩, True.intro⟩, step123064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31748 : Forces 13 101 9 [1,3,0,5,0,7,6,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step67269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67270⟩, True.intro⟩, step67271⟩, True.intro⟩, True.intro⟩, step67272⟩, True.intro⟩, step67273⟩, step67274⟩, True.intro⟩
  decide +kernel

theorem step67275 : Forces 13 101 10 [1,3,0,5,0,7,6,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step67276 : Forces 13 101 10 [1,3,9,5,0,7,6,0,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step123065 : Forces 13 101 11 [1,3,0,5,9,7,6,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step123066 : Forces 13 101 11 [1,3,10,5,9,7,6,0,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step123067 : Forces 13 101 11 [1,3,0,5,9,7,6,10,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step123068 : Forces 13 101 11 [1,3,0,5,9,7,6,0,10,8,0,2] [] Required := by
  refine priced 10002 [(278,p 0x19316a18b499310714830a4144a083c718838c2),(833,p 0x64c5a862d254941c420c2c418820c2)] ?_
  decide +kernel

theorem step196641 : Forces 13 101 12 [1,3,0,5,9,7,6,0,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step196642 : Forces 13 101 12 [1,3,11,5,9,7,6,0,0,8,10,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step436150 : Forces 13 101 16 [1,3,0,5,9,7,6,11,0,8,10,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436151 : Forces 13 101 16 [1,3,15,5,9,7,6,11,0,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step436152 : Forces 13 101 16 [1,3,0,5,9,7,6,11,15,8,10,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step413065 : Forces 13 101 15 [1,3,0,5,9,7,6,11,0,8,10,2] [] Required := by
  refine splitGap ?_ step436150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366881 : Forces 13 101 14 [1,3,0,5,9,7,6,11,0,8,10,2] [] Required := by
  refine advance 3 5 ?_ step413065
  decide +kernel

theorem step285965 : Forces 13 101 13 [1,3,0,5,9,7,6,11,0,8,10,2] [] Required := by
  refine advance 5 7 ?_ step366881
  decide +kernel

theorem step196643 : Forces 13 101 12 [1,3,0,5,9,7,6,11,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step285965
  decide +kernel

theorem step436153 : Forces 13 101 16 [1,3,0,5,9,7,6,0,11,8,10,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step436154 : Forces 13 101 16 [1,3,15,5,9,7,6,0,11,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step436155 : Forces 13 101 16 [1,3,0,5,9,7,6,15,11,8,10,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step413066 : Forces 13 101 15 [1,3,0,5,9,7,6,0,11,8,10,2] [] Required := by
  refine splitGap ?_ step436153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366882 : Forces 13 101 14 [1,3,0,5,9,7,6,0,11,8,10,2] [] Required := by
  refine advance 3 5 ?_ step413066
  decide +kernel

theorem step285966 : Forces 13 101 13 [1,3,0,5,9,7,6,0,11,8,10,2] [] Required := by
  refine advance 5 7 ?_ step366882
  decide +kernel

theorem step196644 : Forces 13 101 12 [1,3,0,5,9,7,6,0,11,8,10,2] [] Required := by
  refine advance 10 12 ?_ step285966
  decide +kernel

theorem step123069 : Forces 13 101 11 [1,3,0,5,9,7,6,0,0,8,10,2] [] Required := by
  refine splitGap ?_ step196641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196643⟩, step196644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67277 : Forces 13 101 10 [1,3,0,5,9,7,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step123065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123067⟩, step123068⟩, True.intro⟩, step123069⟩, True.intro⟩
  decide +kernel

theorem step123070 : Forces 13 101 11 [1,3,0,5,0,7,6,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step123071 : Forces 13 101 11 [1,3,10,5,0,7,6,9,0,8,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step123072 : Forces 13 101 11 [1,3,0,5,10,7,6,9,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step123073 : Forces 13 101 11 [1,3,0,5,0,7,6,9,10,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step196645 : Forces 13 101 12 [1,3,0,5,0,7,6,9,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step196646 : Forces 13 101 12 [1,3,11,5,0,7,6,9,0,8,10,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step196647 : Forces 13 101 12 [1,3,0,5,11,7,6,9,0,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step196648 : Forces 13 101 12 [1,3,0,5,0,7,6,9,11,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step123074 : Forces 13 101 11 [1,3,0,5,0,7,6,9,0,8,10,2] [] Required := by
  refine splitGap ?_ step196645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196646⟩, True.intro⟩, step196647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67278 : Forces 13 101 10 [1,3,0,5,0,7,6,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step123070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123071⟩, True.intro⟩, step123072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123073⟩, True.intro⟩, step123074⟩, True.intro⟩
  decide +kernel

theorem step67279 : Forces 13 101 10 [1,3,0,5,0,7,6,0,9,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step123075 : Forces 13 101 11 [1,3,0,5,0,7,6,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step123076 : Forces 13 101 11 [1,3,10,5,0,7,6,0,0,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step123077 : Forces 13 101 11 [1,3,0,5,10,7,6,0,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step285967 : Forces 13 101 13 [1,3,0,5,0,7,6,10,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step285968 : Forces 13 101 13 [1,3,12,5,0,7,6,10,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step285969 : Forces 13 101 13 [1,3,0,5,12,7,6,10,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step413067 : Forces 13 101 15 [1,3,0,5,0,7,6,10,12,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413068 : Forces 13 101 15 [1,3,14,5,0,7,6,10,12,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413069 : Forces 13 101 15 [1,3,0,5,14,7,6,10,12,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step366883 : Forces 13 101 14 [1,3,0,5,0,7,6,10,12,8,9,2] [] Required := by
  refine splitGap ?_ step413067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413068⟩, True.intro⟩, step413069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285970 : Forces 13 101 13 [1,3,0,5,0,7,6,10,12,8,9,2] [] Required := by
  refine advance 5 7 ?_ step366883
  decide +kernel

theorem step196649 : Forces 13 101 12 [1,3,0,5,0,7,6,10,0,8,9,2] [] Required := by
  refine splitGap ?_ step285967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285968⟩, True.intro⟩, step285969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123078 : Forces 13 101 11 [1,3,0,5,0,7,6,10,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step196649
  decide +kernel

theorem step285971 : Forces 13 101 13 [1,3,0,5,0,7,6,0,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step285972 : Forces 13 101 13 [1,3,12,5,0,7,6,0,10,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step285973 : Forces 13 101 13 [1,3,0,5,12,7,6,0,10,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step285974 : Forces 13 101 13 [1,3,0,5,0,7,6,12,10,8,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step196650 : Forces 13 101 12 [1,3,0,5,0,7,6,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step285971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285972⟩, True.intro⟩, step285973⟩, True.intro⟩, True.intro⟩, step285974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123079 : Forces 13 101 11 [1,3,0,5,0,7,6,0,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step196650
  decide +kernel

theorem step67280 : Forces 13 101 10 [1,3,0,5,0,7,6,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step123075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123076⟩, True.intro⟩, step123077⟩, True.intro⟩, True.intro⟩, step123078⟩, step123079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31749 : Forces 13 101 9 [1,3,0,5,0,7,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step67275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67276⟩, True.intro⟩, step67277⟩, True.intro⟩, True.intro⟩, step67278⟩, step67279⟩, True.intro⟩, step67280⟩, True.intro⟩
  decide +kernel

theorem step67281 : Forces 13 101 10 [1,3,0,5,0,7,6,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step67282 : Forces 13 101 10 [1,3,9,5,0,7,6,0,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step196651 : Forces 13 101 12 [1,3,0,5,9,7,6,0,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step196652 : Forces 13 101 12 [1,3,11,5,9,7,6,0,0,0,8,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step285975 : Forces 13 101 13 [1,3,0,5,9,7,6,11,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step285976 : Forces 13 101 13 [1,3,12,5,9,7,6,11,0,0,8,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step285977 : Forces 13 101 13 [1,3,0,5,9,7,6,11,12,0,8,2] [] Required := by
  refine priced 10002 [(256,p 0xc98a48c520528e34618830c2),(770,p 0x64c52452902c518828c2),(2051,p 0x5294)] ?_
  decide +kernel

theorem step285978 : Forces 13 101 13 [1,3,0,5,9,7,6,11,0,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step196653 : Forces 13 101 12 [1,3,0,5,9,7,6,11,0,0,8,2] [] Required := by
  refine splitGap ?_ step285975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285977⟩, step285978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285979 : Forces 13 101 13 [1,3,0,5,9,7,6,0,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285980 : Forces 13 101 13 [1,3,12,5,9,7,6,0,11,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step285981 : Forces 13 101 13 [1,3,0,5,9,7,6,12,11,0,8,2] [] Required := by
  refine priced 10002 [(256,p 0xc98a48c520528e34618830c2),(770,p 0x64c52452902c518828c2),(2051,p 0x5294)] ?_
  decide +kernel

theorem step285982 : Forces 13 101 13 [1,3,0,5,9,7,6,0,11,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step196654 : Forces 13 101 12 [1,3,0,5,9,7,6,0,11,0,8,2] [] Required := by
  refine splitGap ?_ step285979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285981⟩, True.intro⟩, step285982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196655 : Forces 13 101 12 [1,3,0,5,9,7,6,0,0,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step123080 : Forces 13 101 11 [1,3,0,5,9,7,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step196651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196653⟩, step196654⟩, step196655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67283 : Forces 13 101 10 [1,3,0,5,9,7,6,0,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123080
  decide +kernel

theorem step196656 : Forces 13 101 12 [1,3,0,5,0,7,6,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step196657 : Forces 13 101 12 [1,3,11,5,0,7,6,9,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step285983 : Forces 13 101 13 [1,3,0,5,11,7,6,9,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step285984 : Forces 13 101 13 [1,3,12,5,11,7,6,9,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step285985 : Forces 13 101 13 [1,3,0,5,11,7,6,9,12,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step285986 : Forces 13 101 13 [1,3,0,5,11,7,6,9,0,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step196658 : Forces 13 101 12 [1,3,0,5,11,7,6,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step285983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285985⟩, step285986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285987 : Forces 13 101 13 [1,3,0,5,0,7,6,9,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285988 : Forces 13 101 13 [1,3,12,5,0,7,6,9,11,0,8,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step285989 : Forces 13 101 13 [1,3,0,5,12,7,6,9,11,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step285990 : Forces 13 101 13 [1,3,0,5,0,7,6,9,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step196659 : Forces 13 101 12 [1,3,0,5,0,7,6,9,11,0,8,2] [] Required := by
  refine splitGap ?_ step285987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285988⟩, True.intro⟩, step285989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285991 : Forces 13 101 13 [1,3,0,5,0,7,6,9,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step285992 : Forces 13 101 13 [1,3,12,5,0,7,6,9,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step285993 : Forces 13 101 13 [1,3,0,5,12,7,6,9,0,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step285994 : Forces 13 101 13 [1,3,0,5,0,7,6,9,12,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step196660 : Forces 13 101 12 [1,3,0,5,0,7,6,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step285991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285992⟩, True.intro⟩, step285993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123081 : Forces 13 101 11 [1,3,0,5,0,7,6,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step196656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196657⟩, True.intro⟩, step196658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196659⟩, step196660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67284 : Forces 13 101 10 [1,3,0,5,0,7,6,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123081
  decide +kernel

theorem step196661 : Forces 13 101 12 [1,3,0,5,0,7,6,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step196662 : Forces 13 101 12 [1,3,11,5,0,7,6,0,9,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e21061e3148),(1,p 0x192949264a0e21061e3148)] ?_
  decide +kernel

theorem step285995 : Forces 13 101 13 [1,3,0,5,11,7,6,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285996 : Forces 13 101 13 [1,3,12,5,11,7,6,0,9,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step285997 : Forces 13 101 13 [1,3,0,5,11,7,6,12,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step285998 : Forces 13 101 13 [1,3,0,5,11,7,6,0,9,12,8,2] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step196663 : Forces 13 101 12 [1,3,0,5,11,7,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step285995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285997⟩, True.intro⟩, step285998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285999 : Forces 13 101 13 [1,3,0,5,0,7,6,11,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286000 : Forces 13 101 13 [1,3,12,5,0,7,6,11,9,0,8,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step286001 : Forces 13 101 13 [1,3,0,5,12,7,6,11,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step286002 : Forces 13 101 13 [1,3,0,5,0,7,6,11,9,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step196664 : Forces 13 101 12 [1,3,0,5,0,7,6,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step285999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286000⟩, True.intro⟩, step286001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286003 : Forces 13 101 13 [1,3,0,5,0,7,6,0,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286004 : Forces 13 101 13 [1,3,12,5,0,7,6,0,9,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step286005 : Forces 13 101 13 [1,3,0,5,12,7,6,0,9,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step286006 : Forces 13 101 13 [1,3,0,5,0,7,6,12,9,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step196665 : Forces 13 101 12 [1,3,0,5,0,7,6,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step286003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286004⟩, True.intro⟩, step286005⟩, True.intro⟩, True.intro⟩, step286006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123082 : Forces 13 101 11 [1,3,0,5,0,7,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step196661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196662⟩, True.intro⟩, step196663⟩, True.intro⟩, True.intro⟩, step196664⟩, True.intro⟩, step196665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67285 : Forces 13 101 10 [1,3,0,5,0,7,6,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step123082
  decide +kernel

theorem step196666 : Forces 13 101 12 [1,3,0,5,0,7,6,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step196667 : Forces 13 101 12 [1,3,11,5,0,7,6,0,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step286007 : Forces 13 101 13 [1,3,0,5,11,7,6,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step286008 : Forces 13 101 13 [1,3,12,5,11,7,6,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286009 : Forces 13 101 13 [1,3,0,5,11,7,6,12,0,9,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step286010 : Forces 13 101 13 [1,3,0,5,11,7,6,0,12,9,8,2] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step196668 : Forces 13 101 12 [1,3,0,5,11,7,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step286007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286009⟩, step286010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196669 : Forces 13 101 12 [1,3,0,5,0,7,6,11,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step286011 : Forces 13 101 13 [1,3,0,5,0,7,6,0,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step286012 : Forces 13 101 13 [1,3,12,5,0,7,6,0,11,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286013 : Forces 13 101 13 [1,3,0,5,12,7,6,0,11,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step413070 : Forces 13 101 15 [1,3,0,5,0,7,6,12,11,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413071 : Forces 13 101 15 [1,3,14,5,0,7,6,12,11,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413072 : Forces 13 101 15 [1,3,0,5,14,7,6,12,11,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step366884 : Forces 13 101 14 [1,3,0,5,0,7,6,12,11,9,8,2] [] Required := by
  refine splitGap ?_ step413070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413071⟩, True.intro⟩, step413072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286014 : Forces 13 101 13 [1,3,0,5,0,7,6,12,11,9,8,2] [] Required := by
  refine advance 5 7 ?_ step366884
  decide +kernel

theorem step196670 : Forces 13 101 12 [1,3,0,5,0,7,6,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step286011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286012⟩, True.intro⟩, step286013⟩, True.intro⟩, True.intro⟩, step286014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123083 : Forces 13 101 11 [1,3,0,5,0,7,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step196666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196667⟩, True.intro⟩, step196668⟩, True.intro⟩, True.intro⟩, step196669⟩, step196670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67286 : Forces 13 101 10 [1,3,0,5,0,7,6,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step123083
  decide +kernel

theorem step31750 : Forces 13 101 9 [1,3,0,5,0,7,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step67281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67282⟩, True.intro⟩, step67283⟩, True.intro⟩, True.intro⟩, step67284⟩, step67285⟩, step67286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14350 : Forces 13 101 8 [1,3,0,5,0,7,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step31744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31745⟩, True.intro⟩, step31746⟩, True.intro⟩, True.intro⟩, step31747⟩, step31748⟩, step31749⟩, step31750⟩, True.intro⟩
  decide +kernel

end Pure13L101
