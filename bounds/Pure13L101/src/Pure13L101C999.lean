import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72558 : Forces 13 101 10 [1,3,0,0,0,6,8,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step72559 : Forces 13 101 10 [1,3,9,0,0,6,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5532108162108)] ?_
  decide +kernel

theorem step131728 : Forces 13 101 11 [1,3,0,9,0,6,8,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step131729 : Forces 13 101 11 [1,3,10,9,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step207153 : Forces 13 101 12 [1,3,0,9,10,6,8,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step207154 : Forces 13 101 12 [1,3,11,9,10,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step207155 : Forces 13 101 12 [1,3,0,9,10,6,8,11,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step298823 : Forces 13 101 13 [1,3,0,9,10,6,8,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298824 : Forces 13 101 13 [1,3,12,9,10,6,8,0,11,0,5,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step374951 : Forces 13 101 14 [1,3,0,9,10,6,8,12,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374952 : Forces 13 101 14 [1,3,13,9,10,6,8,12,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step374953 : Forces 13 101 14 [1,3,0,9,10,6,8,12,11,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step298825 : Forces 13 101 13 [1,3,0,9,10,6,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step374951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298826 : Forces 13 101 13 [1,3,0,9,10,6,8,0,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207156 : Forces 13 101 12 [1,3,0,9,10,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step298823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298825⟩, True.intro⟩, step298826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207157 : Forces 13 101 12 [1,3,0,9,10,6,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131730 : Forces 13 101 11 [1,3,0,9,10,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step207153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207155⟩, step207156⟩, step207157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207158 : Forces 13 101 12 [1,3,0,9,0,6,8,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step207159 : Forces 13 101 12 [1,3,11,9,0,6,8,10,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step298827 : Forces 13 101 13 [1,3,0,9,11,6,8,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298828 : Forces 13 101 13 [1,3,12,9,11,6,8,10,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step374954 : Forces 13 101 14 [1,3,0,9,11,6,8,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374955 : Forces 13 101 14 [1,3,13,9,11,6,8,10,12,0,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step374956 : Forces 13 101 14 [1,3,0,9,11,6,8,10,12,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step298829 : Forces 13 101 13 [1,3,0,9,11,6,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step374954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298830 : Forces 13 101 13 [1,3,0,9,11,6,8,10,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step207160 : Forces 13 101 12 [1,3,0,9,11,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step298827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298829⟩, step298830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298831 : Forces 13 101 13 [1,3,0,9,0,6,8,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step298832 : Forces 13 101 13 [1,3,12,9,0,6,8,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step298833 : Forces 13 101 13 [1,3,0,9,12,6,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step374957 : Forces 13 101 14 [1,3,0,9,0,6,8,10,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374958 : Forces 13 101 14 [1,3,13,9,0,6,8,10,11,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374959 : Forces 13 101 14 [1,3,0,9,13,6,8,10,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step298834 : Forces 13 101 13 [1,3,0,9,0,6,8,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step374957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374958⟩, True.intro⟩, step374959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207161 : Forces 13 101 12 [1,3,0,9,0,6,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step298831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298832⟩, True.intro⟩, step298833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207162 : Forces 13 101 12 [1,3,0,9,0,6,8,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131731 : Forces 13 101 11 [1,3,0,9,0,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step207158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207159⟩, True.intro⟩, step207160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207161⟩, step207162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207163 : Forces 13 101 12 [1,3,0,9,0,6,8,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step207164 : Forces 13 101 12 [1,3,11,9,0,6,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step298835 : Forces 13 101 13 [1,3,0,9,11,6,8,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298836 : Forces 13 101 13 [1,3,12,9,11,6,8,0,10,0,5,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step298837 : Forces 13 101 13 [1,3,0,9,11,6,8,12,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step298838 : Forces 13 101 13 [1,3,0,9,11,6,8,0,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step207165 : Forces 13 101 12 [1,3,0,9,11,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step298835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298837⟩, True.intro⟩, step298838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298839 : Forces 13 101 13 [1,3,0,9,0,6,8,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step298840 : Forces 13 101 13 [1,3,12,9,0,6,8,11,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step298841 : Forces 13 101 13 [1,3,0,9,12,6,8,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step298842 : Forces 13 101 13 [1,3,0,9,0,6,8,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step207166 : Forces 13 101 12 [1,3,0,9,0,6,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step298839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298840⟩, True.intro⟩, step298841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298843 : Forces 13 101 13 [1,3,0,9,0,6,8,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step298844 : Forces 13 101 13 [1,3,12,9,0,6,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298845 : Forces 13 101 13 [1,3,0,9,12,6,8,0,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step298846 : Forces 13 101 13 [1,3,0,9,0,6,8,12,10,11,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step207167 : Forces 13 101 12 [1,3,0,9,0,6,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step298843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298844⟩, True.intro⟩, step298845⟩, True.intro⟩, True.intro⟩, step298846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131732 : Forces 13 101 11 [1,3,0,9,0,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step207163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207164⟩, True.intro⟩, step207165⟩, True.intro⟩, True.intro⟩, step207166⟩, True.intro⟩, step207167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207168 : Forces 13 101 12 [1,3,0,9,0,6,8,0,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step207169 : Forces 13 101 12 [1,3,11,9,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step207170 : Forces 13 101 12 [1,3,0,9,11,6,8,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step298847 : Forces 13 101 13 [1,3,0,9,0,6,8,11,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step298848 : Forces 13 101 13 [1,3,12,9,0,6,8,11,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step374960 : Forces 13 101 14 [1,3,0,9,12,6,8,11,0,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374961 : Forces 13 101 14 [1,3,13,9,12,6,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step446230 : Forces 13 101 17 [1,3,0,9,12,6,8,11,13,10,5,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step446231 : Forces 13 101 17 [1,3,16,9,12,6,8,11,13,10,5,2] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step437684 : Forces 13 101 16 [1,3,0,9,12,6,8,11,13,10,5,2] [] Required := by
  refine splitGap ?_ step446230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416942 : Forces 13 101 15 [1,3,0,9,12,6,8,11,13,10,5,2] [] Required := by
  refine advance 9 11 ?_ step437684
  decide +kernel

theorem step374962 : Forces 13 101 14 [1,3,0,9,12,6,8,11,13,10,5,2] [] Required := by
  refine advance 5 7 ?_ step416942
  decide +kernel

theorem step298849 : Forces 13 101 13 [1,3,0,9,12,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step374960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374963 : Forces 13 101 14 [1,3,0,9,0,6,8,11,12,10,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374964 : Forces 13 101 14 [1,3,13,9,0,6,8,11,12,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374965 : Forces 13 101 14 [1,3,0,9,13,6,8,11,12,10,5,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step298850 : Forces 13 101 13 [1,3,0,9,0,6,8,11,12,10,5,2] [] Required := by
  refine splitGap ?_ step374963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374964⟩, True.intro⟩, step374965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207171 : Forces 13 101 12 [1,3,0,9,0,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step298847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298848⟩, True.intro⟩, step298849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298851 : Forces 13 101 13 [1,3,0,9,0,6,8,0,11,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step298852 : Forces 13 101 13 [1,3,12,9,0,6,8,0,11,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step298853 : Forces 13 101 13 [1,3,0,9,12,6,8,0,11,10,5,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step298854 : Forces 13 101 13 [1,3,0,9,0,6,8,12,11,10,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step207172 : Forces 13 101 12 [1,3,0,9,0,6,8,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step298851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298852⟩, True.intro⟩, step298853⟩, True.intro⟩, True.intro⟩, step298854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131733 : Forces 13 101 11 [1,3,0,9,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step207168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207169⟩, True.intro⟩, step207170⟩, True.intro⟩, True.intro⟩, step207171⟩, step207172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72560 : Forces 13 101 10 [1,3,0,9,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131729⟩, True.intro⟩, step131730⟩, True.intro⟩, True.intro⟩, step131731⟩, step131732⟩, step131733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131734 : Forces 13 101 11 [1,3,0,0,9,6,8,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step131735 : Forces 13 101 11 [1,3,10,0,9,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step207173 : Forces 13 101 12 [1,3,0,10,9,6,8,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step207174 : Forces 13 101 12 [1,3,11,10,9,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step207175 : Forces 13 101 12 [1,3,0,10,9,6,8,11,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step298855 : Forces 13 101 13 [1,3,0,10,9,6,8,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298856 : Forces 13 101 13 [1,3,12,10,9,6,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step298857 : Forces 13 101 13 [1,3,0,10,9,6,8,12,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step298858 : Forces 13 101 13 [1,3,0,10,9,6,8,0,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step207176 : Forces 13 101 12 [1,3,0,10,9,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step298855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298857⟩, True.intro⟩, step298858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298859 : Forces 13 101 13 [1,3,0,10,9,6,8,0,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step298860 : Forces 13 101 13 [1,3,12,10,9,6,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step374966 : Forces 13 101 14 [1,3,0,10,9,6,8,12,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374967 : Forces 13 101 14 [1,3,13,10,9,6,8,12,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374968 : Forces 13 101 14 [1,3,0,10,9,6,8,12,13,11,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step298861 : Forces 13 101 13 [1,3,0,10,9,6,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step374966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298862 : Forces 13 101 13 [1,3,0,10,9,6,8,0,12,11,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step207177 : Forces 13 101 12 [1,3,0,10,9,6,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step298859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298861⟩, step298862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131736 : Forces 13 101 11 [1,3,0,10,9,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step207173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207175⟩, step207176⟩, step207177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207178 : Forces 13 101 12 [1,3,0,0,9,6,8,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step207179 : Forces 13 101 12 [1,3,11,0,9,6,8,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step298863 : Forces 13 101 13 [1,3,0,11,9,6,8,10,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298864 : Forces 13 101 13 [1,3,12,11,9,6,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step374969 : Forces 13 101 14 [1,3,0,11,9,6,8,10,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374970 : Forces 13 101 14 [1,3,13,11,9,6,8,10,12,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step374971 : Forces 13 101 14 [1,3,0,11,9,6,8,10,12,13,5,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step298865 : Forces 13 101 13 [1,3,0,11,9,6,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step374969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374972 : Forces 13 101 14 [1,3,0,11,9,6,8,10,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374973 : Forces 13 101 14 [1,3,13,11,9,6,8,10,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374974 : Forces 13 101 14 [1,3,0,11,9,6,8,10,13,12,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step298866 : Forces 13 101 13 [1,3,0,11,9,6,8,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step374972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207180 : Forces 13 101 12 [1,3,0,11,9,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step298863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298865⟩, step298866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298867 : Forces 13 101 13 [1,3,0,0,9,6,8,10,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298868 : Forces 13 101 13 [1,3,12,0,9,6,8,10,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step298869 : Forces 13 101 13 [1,3,0,12,9,6,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step298870 : Forces 13 101 13 [1,3,0,0,9,6,8,10,11,12,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step207181 : Forces 13 101 12 [1,3,0,0,9,6,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step298867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298868⟩, step298869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207182 : Forces 13 101 12 [1,3,0,0,9,6,8,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131737 : Forces 13 101 11 [1,3,0,0,9,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step207178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207179⟩, step207180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207181⟩, step207182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207183 : Forces 13 101 12 [1,3,0,0,9,6,8,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step207184 : Forces 13 101 12 [1,3,11,0,9,6,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step298871 : Forces 13 101 13 [1,3,0,11,9,6,8,0,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298872 : Forces 13 101 13 [1,3,12,11,9,6,8,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step298873 : Forces 13 101 13 [1,3,0,11,9,6,8,12,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step374975 : Forces 13 101 14 [1,3,0,11,9,6,8,0,10,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step374976 : Forces 13 101 14 [1,3,13,11,9,6,8,0,10,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step374977 : Forces 13 101 14 [1,3,0,11,9,6,8,13,10,12,5,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step298874 : Forces 13 101 13 [1,3,0,11,9,6,8,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step374975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207185 : Forces 13 101 12 [1,3,0,11,9,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step298871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298873⟩, True.intro⟩, step298874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298875 : Forces 13 101 13 [1,3,0,0,9,6,8,11,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298876 : Forces 13 101 13 [1,3,12,0,9,6,8,11,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step298877 : Forces 13 101 13 [1,3,0,12,9,6,8,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step298878 : Forces 13 101 13 [1,3,0,0,9,6,8,11,10,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step207186 : Forces 13 101 12 [1,3,0,0,9,6,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step298875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298876⟩, step298877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298879 : Forces 13 101 13 [1,3,0,0,9,6,8,0,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step298880 : Forces 13 101 13 [1,3,12,0,9,6,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298881 : Forces 13 101 13 [1,3,0,12,9,6,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step298882 : Forces 13 101 13 [1,3,0,0,9,6,8,12,10,11,5,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step207187 : Forces 13 101 12 [1,3,0,0,9,6,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step298879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298880⟩, step298881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131738 : Forces 13 101 11 [1,3,0,0,9,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step207183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207184⟩, step207185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207186⟩, True.intro⟩, step207187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131739 : Forces 13 101 11 [1,3,0,0,9,6,8,0,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step72561 : Forces 13 101 10 [1,3,0,0,9,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step131734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131735⟩, step131736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131737⟩, step131738⟩, step131739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131740 : Forces 13 101 11 [1,3,0,0,0,6,8,9,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step131741 : Forces 13 101 11 [1,3,10,0,0,6,8,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step207188 : Forces 13 101 12 [1,3,0,10,0,6,8,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step207189 : Forces 13 101 12 [1,3,11,10,0,6,8,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step207190 : Forces 13 101 12 [1,3,0,10,11,6,8,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step298883 : Forces 13 101 13 [1,3,0,10,0,6,8,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step374978 : Forces 13 101 14 [1,3,12,10,0,6,8,9,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step374979 : Forces 13 101 14 [1,3,12,10,13,6,8,9,11,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step374980 : Forces 13 101 14 [1,3,12,10,0,6,8,9,11,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step298884 : Forces 13 101 13 [1,3,12,10,0,6,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step374978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298885 : Forces 13 101 13 [1,3,0,10,12,6,8,9,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step298886 : Forces 13 101 13 [1,3,0,10,0,6,8,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207191 : Forces 13 101 12 [1,3,0,10,0,6,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step298883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298884⟩, True.intro⟩, step298885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298887 : Forces 13 101 13 [1,3,0,10,0,6,8,9,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step298888 : Forces 13 101 13 [1,3,12,10,0,6,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298889 : Forces 13 101 13 [1,3,0,10,12,6,8,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step298890 : Forces 13 101 13 [1,3,0,10,0,6,8,9,12,11,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step207192 : Forces 13 101 12 [1,3,0,10,0,6,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step298887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298888⟩, True.intro⟩, step298889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131742 : Forces 13 101 11 [1,3,0,10,0,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step207188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207189⟩, True.intro⟩, step207190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207191⟩, step207192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207193 : Forces 13 101 12 [1,3,0,0,10,6,8,9,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step207194 : Forces 13 101 12 [1,3,11,0,10,6,8,9,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step298891 : Forces 13 101 13 [1,3,0,11,10,6,8,9,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step298892 : Forces 13 101 13 [1,3,12,11,10,6,8,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step298893 : Forces 13 101 13 [1,3,0,11,10,6,8,9,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step298894 : Forces 13 101 13 [1,3,0,11,10,6,8,9,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207195 : Forces 13 101 12 [1,3,0,11,10,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step298891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298893⟩, step298894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298895 : Forces 13 101 13 [1,3,0,0,10,6,8,9,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298896 : Forces 13 101 13 [1,3,12,0,10,6,8,9,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step298897 : Forces 13 101 13 [1,3,0,12,10,6,8,9,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step298898 : Forces 13 101 13 [1,3,0,0,10,6,8,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step207196 : Forces 13 101 12 [1,3,0,0,10,6,8,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step298895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298896⟩, step298897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207197 : Forces 13 101 12 [1,3,0,0,10,6,8,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131743 : Forces 13 101 11 [1,3,0,0,10,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step207193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207194⟩, step207195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207196⟩, step207197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207198 : Forces 13 101 12 [1,3,0,0,0,6,8,9,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step207199 : Forces 13 101 12 [1,3,11,0,0,6,8,9,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step298899 : Forces 13 101 13 [1,3,0,11,0,6,8,9,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step298900 : Forces 13 101 13 [1,3,12,11,0,6,8,9,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step298901 : Forces 13 101 13 [1,3,0,11,12,6,8,9,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step298902 : Forces 13 101 13 [1,3,0,11,0,6,8,9,10,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207200 : Forces 13 101 12 [1,3,0,11,0,6,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step298899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298900⟩, True.intro⟩, step298901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207201 : Forces 13 101 12 [1,3,0,0,11,6,8,9,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step298903 : Forces 13 101 13 [1,3,0,0,0,6,8,9,10,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step298904 : Forces 13 101 13 [1,3,12,0,0,6,8,9,10,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step374981 : Forces 13 101 14 [1,3,0,12,0,6,8,9,10,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step374982 : Forces 13 101 14 [1,3,13,12,0,6,8,9,10,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step374983 : Forces 13 101 14 [1,3,0,12,13,6,8,9,10,11,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step298905 : Forces 13 101 13 [1,3,0,12,0,6,8,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step374981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374982⟩, True.intro⟩, step374983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298906 : Forces 13 101 13 [1,3,0,0,12,6,8,9,10,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step207202 : Forces 13 101 12 [1,3,0,0,0,6,8,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step298903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298904⟩, step298905⟩, step298906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131744 : Forces 13 101 11 [1,3,0,0,0,6,8,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step207198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207199⟩, step207200⟩, step207201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131745 : Forces 13 101 11 [1,3,0,0,0,6,8,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step72562 : Forces 13 101 10 [1,3,0,0,0,6,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step131740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131741⟩, step131742⟩, step131743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131744⟩, step131745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131746 : Forces 13 101 11 [1,3,0,0,0,6,8,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step131747 : Forces 13 101 11 [1,3,10,0,0,6,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step207203 : Forces 13 101 12 [1,3,0,10,0,6,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step207204 : Forces 13 101 12 [1,3,11,10,0,6,8,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step298907 : Forces 13 101 13 [1,3,0,10,11,6,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298908 : Forces 13 101 13 [1,3,12,10,11,6,8,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step298909 : Forces 13 101 13 [1,3,0,10,11,6,8,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step298910 : Forces 13 101 13 [1,3,0,10,11,6,8,0,9,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step207205 : Forces 13 101 12 [1,3,0,10,11,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step298907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298909⟩, True.intro⟩, step298910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298911 : Forces 13 101 13 [1,3,0,10,0,6,8,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step298912 : Forces 13 101 13 [1,3,12,10,0,6,8,11,9,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step298913 : Forces 13 101 13 [1,3,0,10,12,6,8,11,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step298914 : Forces 13 101 13 [1,3,0,10,0,6,8,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step207206 : Forces 13 101 12 [1,3,0,10,0,6,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step298911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298912⟩, True.intro⟩, step298913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298915 : Forces 13 101 13 [1,3,0,10,0,6,8,0,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step298916 : Forces 13 101 13 [1,3,12,10,0,6,8,0,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step298917 : Forces 13 101 13 [1,3,0,10,12,6,8,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step298918 : Forces 13 101 13 [1,3,0,10,0,6,8,12,9,11,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step207207 : Forces 13 101 12 [1,3,0,10,0,6,8,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step298915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298916⟩, True.intro⟩, step298917⟩, True.intro⟩, True.intro⟩, step298918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131748 : Forces 13 101 11 [1,3,0,10,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207204⟩, True.intro⟩, step207205⟩, True.intro⟩, True.intro⟩, step207206⟩, True.intro⟩, step207207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207208 : Forces 13 101 12 [1,3,0,0,10,6,8,0,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step207209 : Forces 13 101 12 [1,3,11,0,10,6,8,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step298919 : Forces 13 101 13 [1,3,0,11,10,6,8,0,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step298920 : Forces 13 101 13 [1,3,12,11,10,6,8,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step298921 : Forces 13 101 13 [1,3,0,11,10,6,8,12,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step298922 : Forces 13 101 13 [1,3,0,11,10,6,8,0,9,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step207210 : Forces 13 101 12 [1,3,0,11,10,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step298919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298921⟩, True.intro⟩, step298922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298923 : Forces 13 101 13 [1,3,0,0,10,6,8,11,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step298924 : Forces 13 101 13 [1,3,12,0,10,6,8,11,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step298925 : Forces 13 101 13 [1,3,0,12,10,6,8,11,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step298926 : Forces 13 101 13 [1,3,0,0,10,6,8,11,9,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step207211 : Forces 13 101 12 [1,3,0,0,10,6,8,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step298923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298924⟩, step298925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207212 : Forces 13 101 12 [1,3,0,0,10,6,8,0,9,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step131749 : Forces 13 101 11 [1,3,0,0,10,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step207208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207209⟩, step207210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207211⟩, True.intro⟩, step207212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207213 : Forces 13 101 12 [1,3,0,0,0,6,8,10,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step207214 : Forces 13 101 12 [1,3,11,0,0,6,8,10,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step298927 : Forces 13 101 13 [1,3,0,11,0,6,8,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step298928 : Forces 13 101 13 [1,3,12,11,0,6,8,10,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step298929 : Forces 13 101 13 [1,3,0,11,12,6,8,10,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step298930 : Forces 13 101 13 [1,3,0,11,0,6,8,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207215 : Forces 13 101 12 [1,3,0,11,0,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step298927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298928⟩, True.intro⟩, step298929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298931 : Forces 13 101 13 [1,3,0,0,11,6,8,10,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step374984 : Forces 13 101 14 [1,3,12,0,11,6,8,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step374985 : Forces 13 101 14 [1,3,12,13,11,6,8,10,9,0,5,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step374986 : Forces 13 101 14 [1,3,12,0,11,6,8,10,9,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step298932 : Forces 13 101 13 [1,3,12,0,11,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step374984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step374985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374987 : Forces 13 101 14 [1,3,0,12,11,6,8,10,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step374988 : Forces 13 101 14 [1,3,13,12,11,6,8,10,9,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step374989 : Forces 13 101 14 [1,3,0,12,11,6,8,10,9,13,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step298933 : Forces 13 101 13 [1,3,0,12,11,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step374987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298934 : Forces 13 101 13 [1,3,0,0,11,6,8,10,9,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step207216 : Forces 13 101 12 [1,3,0,0,11,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step298931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298932⟩, step298933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step298934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207217 : Forces 13 101 12 [1,3,0,0,0,6,8,10,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step131750 : Forces 13 101 11 [1,3,0,0,0,6,8,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step207213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207214⟩, step207215⟩, step207216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207218 : Forces 13 101 12 [1,3,0,0,0,6,8,0,9,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step207219 : Forces 13 101 12 [1,3,11,0,0,6,8,0,9,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step298935 : Forces 13 101 13 [1,3,0,11,0,6,8,0,9,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step298936 : Forces 13 101 13 [1,3,12,11,0,6,8,0,9,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step298937 : Forces 13 101 13 [1,3,0,11,12,6,8,0,9,10,5,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step298938 : Forces 13 101 13 [1,3,0,11,0,6,8,12,9,10,5,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step207220 : Forces 13 101 12 [1,3,0,11,0,6,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step298935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step298936⟩, True.intro⟩, step298937⟩, True.intro⟩, True.intro⟩, step298938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step207221 : Forces 13 101 12 [1,3,0,0,11,6,8,0,9,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step207222 : Forces 13 101 12 [1,3,0,0,0,6,8,11,9,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step131751 : Forces 13 101 11 [1,3,0,0,0,6,8,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step207218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step207219⟩, step207220⟩, step207221⟩, True.intro⟩, True.intro⟩, step207222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72563 : Forces 13 101 10 [1,3,0,0,0,6,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step131746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131747⟩, step131748⟩, step131749⟩, True.intro⟩, True.intro⟩, step131750⟩, True.intro⟩, step131751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72564 : Forces 13 101 10 [1,3,0,0,0,6,8,0,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step33652 : Forces 13 101 9 [1,3,0,0,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step72558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72559⟩, step72560⟩, step72561⟩, True.intro⟩, True.intro⟩, step72562⟩, step72563⟩, step72564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72565 : Forces 13 101 10 [1,3,0,0,0,6,0,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step131752 : Forces 13 101 11 [1,3,9,0,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step207223 : Forces 13 101 12 [1,3,9,10,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step207224 : Forces 13 101 12 [1,3,9,10,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x65325282239cc),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step207225 : Forces 13 101 12 [1,3,9,10,0,6,11,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step207226 : Forces 13 101 12 [1,3,9,10,0,6,0,8,11,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step207227 : Forces 13 101 12 [1,3,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step131753 : Forces 13 101 11 [1,3,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step207223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step207224⟩, True.intro⟩, step207225⟩, True.intro⟩, step207226⟩, step207227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131754 : Forces 13 101 11 [1,3,9,0,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step131755 : Forces 13 101 11 [1,3,9,0,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x152529162108)] ?_
  decide +kernel

theorem step207228 : Forces 13 101 12 [1,3,9,0,0,6,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step416943 : Forces 13 101 15 [1,3,9,11,0,6,0,8,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step416944 : Forces 13 101 15 [1,3,9,11,14,6,0,8,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step416945 : Forces 13 101 15 [1,3,9,11,0,6,14,8,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step416946 : Forces 13 101 15 [1,3,9,11,0,6,0,8,10,14,5,2] [] Required := by
  refine collision 0 4 8 10 24 ?_
  decide +kernel

theorem step374990 : Forces 13 101 14 [1,3,9,11,0,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step416943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416944⟩, True.intro⟩, step416945⟩, True.intro⟩, True.intro⟩, step416946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298939 : Forces 13 101 13 [1,3,9,11,0,6,0,8,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374990
  decide +kernel

theorem step207229 : Forces 13 101 12 [1,3,9,11,0,6,0,8,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298939
  decide +kernel

theorem step416947 : Forces 13 101 15 [1,3,9,0,11,6,0,8,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step437685 : Forces 13 101 16 [1,3,9,14,11,6,0,8,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437686 : Forces 13 101 16 [1,3,9,14,11,6,15,8,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step437687 : Forces 13 101 16 [1,3,9,14,11,6,0,8,10,15,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step416948 : Forces 13 101 15 [1,3,9,14,11,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step437685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437686⟩, True.intro⟩, True.intro⟩, step437687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437688 : Forces 13 101 16 [1,3,9,0,11,6,14,8,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437689 : Forces 13 101 16 [1,3,9,15,11,6,14,8,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step437690 : Forces 13 101 16 [1,3,9,0,11,6,14,8,10,15,5,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step416949 : Forces 13 101 15 [1,3,9,0,11,6,14,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step437688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437691 : Forces 13 101 16 [1,3,9,0,11,6,0,8,10,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step437692 : Forces 13 101 16 [1,3,9,15,11,6,0,8,10,14,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step437693 : Forces 13 101 16 [1,3,9,0,11,6,15,8,10,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step416950 : Forces 13 101 15 [1,3,9,0,11,6,0,8,10,14,5,2] [] Required := by
  refine splitGap ?_ step437691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437692⟩, True.intro⟩, True.intro⟩, step437693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374991 : Forces 13 101 14 [1,3,9,0,11,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step416947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416948⟩, True.intro⟩, True.intro⟩, step416949⟩, True.intro⟩, True.intro⟩, step416950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298940 : Forces 13 101 13 [1,3,9,0,11,6,0,8,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374991
  decide +kernel

theorem step207230 : Forces 13 101 12 [1,3,9,0,11,6,0,8,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298940
  decide +kernel

theorem step416951 : Forces 13 101 15 [1,3,9,0,0,6,11,8,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step437694 : Forces 13 101 16 [1,3,9,14,0,6,11,8,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step437695 : Forces 13 101 16 [1,3,9,14,15,6,11,8,10,0,5,2] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step437696 : Forces 13 101 16 [1,3,9,14,0,6,11,8,10,15,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step416952 : Forces 13 101 15 [1,3,9,14,0,6,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step437694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437697 : Forces 13 101 16 [1,3,9,0,14,6,11,8,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437698 : Forces 13 101 16 [1,3,9,15,14,6,11,8,10,0,5,2] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step437699 : Forces 13 101 16 [1,3,9,0,14,6,11,8,10,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step416953 : Forces 13 101 15 [1,3,9,0,14,6,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step437697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416954 : Forces 13 101 15 [1,3,9,0,0,6,11,8,10,14,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step374992 : Forces 13 101 14 [1,3,9,0,0,6,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step416951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416952⟩, step416953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step298941 : Forces 13 101 13 [1,3,9,0,0,6,11,8,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step374992
  decide +kernel

theorem step207231 : Forces 13 101 12 [1,3,9,0,0,6,11,8,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step298941
  decide +kernel

theorem step207232 : Forces 13 101 12 [1,3,9,0,0,6,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step131756 : Forces 13 101 11 [1,3,9,0,0,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step207228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step207229⟩, step207230⟩, True.intro⟩, step207231⟩, True.intro⟩, True.intro⟩, step207232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131757 : Forces 13 101 11 [1,3,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 11 [(1,p 0xa9294111ce61a58841842082102),(2,p 0x2a4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step72566 : Forces 13 101 10 [1,3,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step131752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131753⟩, step131754⟩, True.intro⟩, step131755⟩, True.intro⟩, step131756⟩, step131757⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
