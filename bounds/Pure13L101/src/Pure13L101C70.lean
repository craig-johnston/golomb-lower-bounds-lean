import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22900 : Forces 13 101 9 [1,2,0,0,0,7,6,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step22901 : Forces 13 101 9 [1,2,8,0,0,7,6,0,0,0,4,5] [] Required := by
  refine priced 10001 [(1667,p 0x32aa64a0e21061e58841842082102),(1666,p 0x5d321081a2108)] ?_
  decide +kernel

theorem step101882 : Forces 13 101 11 [1,2,0,8,0,7,6,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step101883 : Forces 13 101 11 [1,2,10,8,0,7,6,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step167602 : Forces 13 101 12 [1,2,0,8,10,7,6,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step167603 : Forces 13 101 12 [1,2,11,8,10,7,6,0,0,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step167604 : Forces 13 101 12 [1,2,0,8,10,7,6,11,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step254836 : Forces 13 101 13 [1,2,0,8,10,7,6,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254837 : Forces 13 101 13 [1,2,12,8,10,7,6,0,11,0,4,5] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step254838 : Forces 13 101 13 [1,2,0,8,10,7,6,12,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step254839 : Forces 13 101 13 [1,2,0,8,10,7,6,0,11,12,4,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step167605 : Forces 13 101 12 [1,2,0,8,10,7,6,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step254836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254838⟩, True.intro⟩, step254839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254840 : Forces 13 101 13 [1,2,0,8,10,7,6,0,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step254841 : Forces 13 101 13 [1,2,12,8,10,7,6,0,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step254842 : Forces 13 101 13 [1,2,0,8,10,7,6,12,0,11,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254843 : Forces 13 101 13 [1,2,0,8,10,7,6,0,12,11,4,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step167606 : Forces 13 101 12 [1,2,0,8,10,7,6,0,0,11,4,5] [] Required := by
  refine splitGap ?_ step254840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254842⟩, step254843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101884 : Forces 13 101 11 [1,2,0,8,10,7,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step167602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167604⟩, step167605⟩, step167606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167607 : Forces 13 101 12 [1,2,0,8,0,7,6,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167608 : Forces 13 101 12 [1,2,11,8,0,7,6,10,0,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254844 : Forces 13 101 13 [1,2,0,8,11,7,6,10,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254845 : Forces 13 101 13 [1,2,12,8,11,7,6,10,0,0,4,5] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step404302 : Forces 13 101 15 [1,2,0,8,11,7,6,10,12,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404303 : Forces 13 101 15 [1,2,14,8,11,7,6,10,12,0,4,5] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step404304 : Forces 13 101 15 [1,2,0,8,11,7,6,10,12,14,4,5] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step349864 : Forces 13 101 14 [1,2,0,8,11,7,6,10,12,0,4,5] [] Required := by
  refine splitGap ?_ step404302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254846 : Forces 13 101 13 [1,2,0,8,11,7,6,10,12,0,4,5] [] Required := by
  refine advance 5 7 ?_ step349864
  decide +kernel

theorem step254847 : Forces 13 101 13 [1,2,0,8,11,7,6,10,0,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167609 : Forces 13 101 12 [1,2,0,8,11,7,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step254844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254846⟩, step254847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254848 : Forces 13 101 13 [1,2,0,8,0,7,6,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254849 : Forces 13 101 13 [1,2,12,8,0,7,6,10,11,0,4,5] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step254850 : Forces 13 101 13 [1,2,0,8,12,7,6,10,11,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254851 : Forces 13 101 13 [1,2,0,8,0,7,6,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step167610 : Forces 13 101 12 [1,2,0,8,0,7,6,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step254848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254849⟩, True.intro⟩, step254850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254852 : Forces 13 101 13 [1,2,0,8,0,7,6,10,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254853 : Forces 13 101 13 [1,2,12,8,0,7,6,10,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step254854 : Forces 13 101 13 [1,2,0,8,12,7,6,10,0,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step254855 : Forces 13 101 13 [1,2,0,8,0,7,6,10,12,11,4,5] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step167611 : Forces 13 101 12 [1,2,0,8,0,7,6,10,0,11,4,5] [] Required := by
  refine splitGap ?_ step254852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254853⟩, True.intro⟩, step254854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101885 : Forces 13 101 11 [1,2,0,8,0,7,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step167607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167608⟩, True.intro⟩, step167609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167610⟩, step167611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167612 : Forces 13 101 12 [1,2,0,8,0,7,6,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step167613 : Forces 13 101 12 [1,2,11,8,0,7,6,0,10,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254856 : Forces 13 101 13 [1,2,0,8,11,7,6,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254857 : Forces 13 101 13 [1,2,12,8,11,7,6,0,10,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step254858 : Forces 13 101 13 [1,2,0,8,11,7,6,12,10,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254859 : Forces 13 101 13 [1,2,0,8,11,7,6,0,10,12,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step167614 : Forces 13 101 12 [1,2,0,8,11,7,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step254856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254858⟩, True.intro⟩, step254859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254860 : Forces 13 101 13 [1,2,0,8,0,7,6,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254861 : Forces 13 101 13 [1,2,12,8,0,7,6,11,10,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x192d491a2948),(2,p 0x294a)] ?_
  decide +kernel

theorem step254862 : Forces 13 101 13 [1,2,0,8,12,7,6,11,10,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254863 : Forces 13 101 13 [1,2,0,8,0,7,6,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step167615 : Forces 13 101 12 [1,2,0,8,0,7,6,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step254860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254861⟩, True.intro⟩, step254862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254864 : Forces 13 101 13 [1,2,0,8,0,7,6,0,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step254865 : Forces 13 101 13 [1,2,12,8,0,7,6,0,10,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step254866 : Forces 13 101 13 [1,2,0,8,12,7,6,0,10,11,4,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step254867 : Forces 13 101 13 [1,2,0,8,0,7,6,12,10,11,4,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step167616 : Forces 13 101 12 [1,2,0,8,0,7,6,0,10,11,4,5] [] Required := by
  refine splitGap ?_ step254864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254865⟩, True.intro⟩, step254866⟩, True.intro⟩, True.intro⟩, step254867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101886 : Forces 13 101 11 [1,2,0,8,0,7,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step167612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167613⟩, True.intro⟩, step167614⟩, True.intro⟩, True.intro⟩, step167615⟩, True.intro⟩, step167616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167617 : Forces 13 101 12 [1,2,0,8,0,7,6,0,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step167618 : Forces 13 101 12 [1,2,11,8,0,7,6,0,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step167619 : Forces 13 101 12 [1,2,0,8,11,7,6,0,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step254868 : Forces 13 101 13 [1,2,0,8,0,7,6,11,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254869 : Forces 13 101 13 [1,2,12,8,0,7,6,11,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step254870 : Forces 13 101 13 [1,2,0,8,12,7,6,11,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step432351 : Forces 13 101 16 [1,2,0,8,0,7,6,11,12,10,4,5] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step432352 : Forces 13 101 16 [1,2,15,8,0,7,6,11,12,10,4,5] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step432353 : Forces 13 101 16 [1,2,0,8,15,7,6,11,12,10,4,5] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step404305 : Forces 13 101 15 [1,2,0,8,0,7,6,11,12,10,4,5] [] Required := by
  refine splitGap ?_ step432351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432352⟩, True.intro⟩, step432353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349865 : Forces 13 101 14 [1,2,0,8,0,7,6,11,12,10,4,5] [] Required := by
  refine advance 9 11 ?_ step404305
  decide +kernel

theorem step254871 : Forces 13 101 13 [1,2,0,8,0,7,6,11,12,10,4,5] [] Required := by
  refine advance 5 7 ?_ step349865
  decide +kernel

theorem step167620 : Forces 13 101 12 [1,2,0,8,0,7,6,11,0,10,4,5] [] Required := by
  refine splitGap ?_ step254868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254869⟩, True.intro⟩, step254870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254872 : Forces 13 101 13 [1,2,0,8,0,7,6,0,11,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step254873 : Forces 13 101 13 [1,2,12,8,0,7,6,0,11,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step254874 : Forces 13 101 13 [1,2,0,8,12,7,6,0,11,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step254875 : Forces 13 101 13 [1,2,0,8,0,7,6,12,11,10,4,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step167621 : Forces 13 101 12 [1,2,0,8,0,7,6,0,11,10,4,5] [] Required := by
  refine splitGap ?_ step254872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254873⟩, True.intro⟩, step254874⟩, True.intro⟩, True.intro⟩, step254875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101887 : Forces 13 101 11 [1,2,0,8,0,7,6,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step167617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167618⟩, True.intro⟩, step167619⟩, True.intro⟩, True.intro⟩, step167620⟩, step167621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51312 : Forces 13 101 10 [1,2,0,8,0,7,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101883⟩, True.intro⟩, step101884⟩, True.intro⟩, True.intro⟩, step101885⟩, step101886⟩, step101887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22902 : Forces 13 101 9 [1,2,0,8,0,7,6,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51312
  decide +kernel

theorem step101888 : Forces 13 101 11 [1,2,0,0,8,7,6,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step101889 : Forces 13 101 11 [1,2,10,0,8,7,6,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step167622 : Forces 13 101 12 [1,2,0,10,8,7,6,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step167623 : Forces 13 101 12 [1,2,11,10,8,7,6,0,0,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254876 : Forces 13 101 13 [1,2,0,10,8,7,6,11,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254877 : Forces 13 101 13 [1,2,12,10,8,7,6,11,0,0,4,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step254878 : Forces 13 101 13 [1,2,0,10,8,7,6,11,12,0,4,5] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c5a8c3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step254879 : Forces 13 101 13 [1,2,0,10,8,7,6,11,0,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step167624 : Forces 13 101 12 [1,2,0,10,8,7,6,11,0,0,4,5] [] Required := by
  refine splitGap ?_ step254876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254878⟩, step254879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254880 : Forces 13 101 13 [1,2,0,10,8,7,6,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254881 : Forces 13 101 13 [1,2,12,10,8,7,6,0,11,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step254882 : Forces 13 101 13 [1,2,0,10,8,7,6,12,11,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254883 : Forces 13 101 13 [1,2,0,10,8,7,6,0,11,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step167625 : Forces 13 101 12 [1,2,0,10,8,7,6,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step254880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254882⟩, True.intro⟩, step254883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167626 : Forces 13 101 12 [1,2,0,10,8,7,6,0,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step101890 : Forces 13 101 11 [1,2,0,10,8,7,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step167622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167624⟩, step167625⟩, step167626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167627 : Forces 13 101 12 [1,2,0,0,8,7,6,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167628 : Forces 13 101 12 [1,2,11,0,8,7,6,10,0,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254884 : Forces 13 101 13 [1,2,0,11,8,7,6,10,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254885 : Forces 13 101 13 [1,2,12,11,8,7,6,10,0,0,4,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step254886 : Forces 13 101 13 [1,2,0,11,8,7,6,10,12,0,4,5] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c5a8c3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step254887 : Forces 13 101 13 [1,2,0,11,8,7,6,10,0,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step167629 : Forces 13 101 12 [1,2,0,11,8,7,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step254884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254886⟩, step254887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167630 : Forces 13 101 12 [1,2,0,0,8,7,6,10,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step167631 : Forces 13 101 12 [1,2,0,0,8,7,6,10,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step101891 : Forces 13 101 11 [1,2,0,0,8,7,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step167627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167628⟩, step167629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167630⟩, step167631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167632 : Forces 13 101 12 [1,2,0,0,8,7,6,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step167633 : Forces 13 101 12 [1,2,11,0,8,7,6,0,10,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254888 : Forces 13 101 13 [1,2,0,11,8,7,6,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254889 : Forces 13 101 13 [1,2,12,11,8,7,6,0,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step404306 : Forces 13 101 15 [1,2,0,11,8,7,6,12,10,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404307 : Forces 13 101 15 [1,2,14,11,8,7,6,12,10,0,4,5] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step404308 : Forces 13 101 15 [1,2,0,11,8,7,6,12,10,14,4,5] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step349866 : Forces 13 101 14 [1,2,0,11,8,7,6,12,10,0,4,5] [] Required := by
  refine splitGap ?_ step404306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254890 : Forces 13 101 13 [1,2,0,11,8,7,6,12,10,0,4,5] [] Required := by
  refine advance 5 7 ?_ step349866
  decide +kernel

theorem step254891 : Forces 13 101 13 [1,2,0,11,8,7,6,0,10,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step167634 : Forces 13 101 12 [1,2,0,11,8,7,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step254888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254890⟩, True.intro⟩, step254891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167635 : Forces 13 101 12 [1,2,0,0,8,7,6,11,10,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step167636 : Forces 13 101 12 [1,2,0,0,8,7,6,0,10,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step101892 : Forces 13 101 11 [1,2,0,0,8,7,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step167632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167633⟩, step167634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167635⟩, True.intro⟩, step167636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101893 : Forces 13 101 11 [1,2,0,0,8,7,6,0,0,10,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step51313 : Forces 13 101 10 [1,2,0,0,8,7,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101889⟩, step101890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101891⟩, step101892⟩, step101893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22903 : Forces 13 101 9 [1,2,0,0,8,7,6,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51313
  decide +kernel

theorem step101894 : Forces 13 101 11 [1,2,0,0,0,7,6,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step101895 : Forces 13 101 11 [1,2,10,0,0,7,6,8,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step167637 : Forces 13 101 12 [1,2,0,10,0,7,6,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step167638 : Forces 13 101 12 [1,2,11,10,0,7,6,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step167639 : Forces 13 101 12 [1,2,0,10,11,7,6,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step254892 : Forces 13 101 13 [1,2,0,10,0,7,6,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254893 : Forces 13 101 13 [1,2,12,10,0,7,6,8,11,0,4,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step254894 : Forces 13 101 13 [1,2,0,10,12,7,6,8,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step254895 : Forces 13 101 13 [1,2,0,10,0,7,6,8,11,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step167640 : Forces 13 101 12 [1,2,0,10,0,7,6,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step254892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254893⟩, True.intro⟩, step254894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254896 : Forces 13 101 13 [1,2,0,10,0,7,6,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step254897 : Forces 13 101 13 [1,2,12,10,0,7,6,8,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step444563 : Forces 13 101 17 [1,2,0,10,12,7,6,8,0,11,4,5] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444564 : Forces 13 101 17 [1,2,16,10,12,7,6,8,0,11,4,5] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step444565 : Forces 13 101 17 [1,2,0,10,12,7,6,8,16,11,4,5] [] Required := by
  refine collision 3 7 7 10 35 ?_
  decide +kernel

theorem step432354 : Forces 13 101 16 [1,2,0,10,12,7,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step444563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404309 : Forces 13 101 15 [1,2,0,10,12,7,6,8,0,11,4,5] [] Required := by
  refine advance 9 11 ?_ step432354
  decide +kernel

theorem step349867 : Forces 13 101 14 [1,2,0,10,12,7,6,8,0,11,4,5] [] Required := by
  refine advance 6 8 ?_ step404309
  decide +kernel

theorem step254898 : Forces 13 101 13 [1,2,0,10,12,7,6,8,0,11,4,5] [] Required := by
  refine advance 5 7 ?_ step349867
  decide +kernel

theorem step254899 : Forces 13 101 13 [1,2,0,10,0,7,6,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step167641 : Forces 13 101 12 [1,2,0,10,0,7,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step254896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254897⟩, True.intro⟩, step254898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101896 : Forces 13 101 11 [1,2,0,10,0,7,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step167637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167638⟩, True.intro⟩, step167639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167640⟩, step167641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167642 : Forces 13 101 12 [1,2,0,0,10,7,6,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167643 : Forces 13 101 12 [1,2,11,0,10,7,6,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step167644 : Forces 13 101 12 [1,2,0,11,10,7,6,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step254900 : Forces 13 101 13 [1,2,0,0,10,7,6,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254901 : Forces 13 101 13 [1,2,12,0,10,7,6,8,11,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432355 : Forces 13 101 16 [1,2,0,12,10,7,6,8,11,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432356 : Forces 13 101 16 [1,2,15,12,10,7,6,8,11,0,4,5] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step432357 : Forces 13 101 16 [1,2,0,12,10,7,6,8,11,15,4,5] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step404310 : Forces 13 101 15 [1,2,0,12,10,7,6,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step432355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349868 : Forces 13 101 14 [1,2,0,12,10,7,6,8,11,0,4,5] [] Required := by
  refine advance 6 8 ?_ step404310
  decide +kernel

theorem step254902 : Forces 13 101 13 [1,2,0,12,10,7,6,8,11,0,4,5] [] Required := by
  refine advance 5 7 ?_ step349868
  decide +kernel

theorem step254903 : Forces 13 101 13 [1,2,0,0,10,7,6,8,11,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step167645 : Forces 13 101 12 [1,2,0,0,10,7,6,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step254900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254901⟩, step254902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167646 : Forces 13 101 12 [1,2,0,0,10,7,6,8,0,11,4,5] [] Required := by
  refine priced 10000 [(1111,p 0xb92940b1c318818c2),(2222,p 0x12948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step101897 : Forces 13 101 11 [1,2,0,0,10,7,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step167642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167643⟩, step167644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167645⟩, step167646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167647 : Forces 13 101 12 [1,2,0,0,0,7,6,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step167648 : Forces 13 101 12 [1,2,11,0,0,7,6,8,10,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step254904 : Forces 13 101 13 [1,2,0,11,0,7,6,8,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254905 : Forces 13 101 13 [1,2,12,11,0,7,6,8,10,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432358 : Forces 13 101 16 [1,2,0,11,12,7,6,8,10,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432359 : Forces 13 101 16 [1,2,15,11,12,7,6,8,10,0,4,5] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step432360 : Forces 13 101 16 [1,2,0,11,12,7,6,8,10,15,4,5] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step404311 : Forces 13 101 15 [1,2,0,11,12,7,6,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step432358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349869 : Forces 13 101 14 [1,2,0,11,12,7,6,8,10,0,4,5] [] Required := by
  refine advance 6 8 ?_ step404311
  decide +kernel

theorem step254906 : Forces 13 101 13 [1,2,0,11,12,7,6,8,10,0,4,5] [] Required := by
  refine advance 5 7 ?_ step349869
  decide +kernel

theorem step254907 : Forces 13 101 13 [1,2,0,11,0,7,6,8,10,12,4,5] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step167649 : Forces 13 101 12 [1,2,0,11,0,7,6,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step254904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254905⟩, True.intro⟩, step254906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167650 : Forces 13 101 12 [1,2,0,0,11,7,6,8,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step167651 : Forces 13 101 12 [1,2,0,0,0,7,6,8,10,11,4,5] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step101898 : Forces 13 101 11 [1,2,0,0,0,7,6,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step167647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167648⟩, step167649⟩, step167650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101899 : Forces 13 101 11 [1,2,0,0,0,7,6,8,0,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step51314 : Forces 13 101 10 [1,2,0,0,0,7,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step101894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101895⟩, step101896⟩, step101897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101898⟩, step101899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22904 : Forces 13 101 9 [1,2,0,0,0,7,6,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51314
  decide +kernel

theorem step101900 : Forces 13 101 11 [1,2,0,0,0,7,6,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step101901 : Forces 13 101 11 [1,2,10,0,0,7,6,0,8,0,4,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step167652 : Forces 13 101 12 [1,2,0,10,0,7,6,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step167653 : Forces 13 101 12 [1,2,11,10,0,7,6,0,8,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254908 : Forces 13 101 13 [1,2,0,10,11,7,6,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254909 : Forces 13 101 13 [1,2,12,10,11,7,6,0,8,0,4,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step254910 : Forces 13 101 13 [1,2,0,10,11,7,6,12,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254911 : Forces 13 101 13 [1,2,0,10,11,7,6,0,8,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step167654 : Forces 13 101 12 [1,2,0,10,11,7,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step254908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254910⟩, True.intro⟩, step254911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254912 : Forces 13 101 13 [1,2,0,10,0,7,6,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254913 : Forces 13 101 13 [1,2,12,10,0,7,6,11,8,0,4,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step254914 : Forces 13 101 13 [1,2,0,10,12,7,6,11,8,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step254915 : Forces 13 101 13 [1,2,0,10,0,7,6,11,8,12,4,5] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step167655 : Forces 13 101 12 [1,2,0,10,0,7,6,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step254912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254913⟩, True.intro⟩, step254914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254916 : Forces 13 101 13 [1,2,0,10,0,7,6,0,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step254917 : Forces 13 101 13 [1,2,12,10,0,7,6,0,8,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254918 : Forces 13 101 13 [1,2,0,10,12,7,6,0,8,11,4,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step254919 : Forces 13 101 13 [1,2,0,10,0,7,6,12,8,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step167656 : Forces 13 101 12 [1,2,0,10,0,7,6,0,8,11,4,5] [] Required := by
  refine splitGap ?_ step254916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254917⟩, True.intro⟩, step254918⟩, True.intro⟩, True.intro⟩, step254919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101902 : Forces 13 101 11 [1,2,0,10,0,7,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step167652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167653⟩, True.intro⟩, step167654⟩, True.intro⟩, True.intro⟩, step167655⟩, True.intro⟩, step167656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167657 : Forces 13 101 12 [1,2,0,0,10,7,6,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step167658 : Forces 13 101 12 [1,2,11,0,10,7,6,0,8,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254920 : Forces 13 101 13 [1,2,0,11,10,7,6,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254921 : Forces 13 101 13 [1,2,12,11,10,7,6,0,8,0,4,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step404312 : Forces 13 101 15 [1,2,0,11,10,7,6,12,8,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404313 : Forces 13 101 15 [1,2,14,11,10,7,6,12,8,0,4,5] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step404314 : Forces 13 101 15 [1,2,0,11,10,7,6,12,8,14,4,5] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step349870 : Forces 13 101 14 [1,2,0,11,10,7,6,12,8,0,4,5] [] Required := by
  refine splitGap ?_ step404312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254922 : Forces 13 101 13 [1,2,0,11,10,7,6,12,8,0,4,5] [] Required := by
  refine advance 5 7 ?_ step349870
  decide +kernel

theorem step254923 : Forces 13 101 13 [1,2,0,11,10,7,6,0,8,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step167659 : Forces 13 101 12 [1,2,0,11,10,7,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step254920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254922⟩, True.intro⟩, step254923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167660 : Forces 13 101 12 [1,2,0,0,10,7,6,11,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step167661 : Forces 13 101 12 [1,2,0,0,10,7,6,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step101903 : Forces 13 101 11 [1,2,0,0,10,7,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step167657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167658⟩, step167659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167660⟩, True.intro⟩, step167661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167662 : Forces 13 101 12 [1,2,0,0,0,7,6,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step167663 : Forces 13 101 12 [1,2,11,0,0,7,6,10,8,0,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step254924 : Forces 13 101 13 [1,2,0,11,0,7,6,10,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step254925 : Forces 13 101 13 [1,2,12,11,0,7,6,10,8,0,4,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step254926 : Forces 13 101 13 [1,2,0,11,12,7,6,10,8,0,4,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step254927 : Forces 13 101 13 [1,2,0,11,0,7,6,10,8,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167664 : Forces 13 101 12 [1,2,0,11,0,7,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step254924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254925⟩, True.intro⟩, step254926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167665 : Forces 13 101 12 [1,2,0,0,11,7,6,10,8,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step167666 : Forces 13 101 12 [1,2,0,0,0,7,6,10,8,11,4,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step101904 : Forces 13 101 11 [1,2,0,0,0,7,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step167662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167663⟩, step167664⟩, step167665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101905 : Forces 13 101 11 [1,2,0,0,0,7,6,0,8,10,4,5] [] Required := by
  refine priced 10000 [(1333,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2),(667,p 0x162108)] ?_
  decide +kernel

theorem step51315 : Forces 13 101 10 [1,2,0,0,0,7,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step101900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101901⟩, step101902⟩, step101903⟩, True.intro⟩, True.intro⟩, step101904⟩, True.intro⟩, step101905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22905 : Forces 13 101 9 [1,2,0,0,0,7,6,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51315
  decide +kernel

theorem step101906 : Forces 13 101 11 [1,2,0,0,0,7,6,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step101907 : Forces 13 101 11 [1,2,10,0,0,7,6,0,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step167667 : Forces 13 101 12 [1,2,0,10,0,7,6,0,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step167668 : Forces 13 101 12 [1,2,11,10,0,7,6,0,0,8,4,5] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step167669 : Forces 13 101 12 [1,2,0,10,11,7,6,0,0,8,4,5] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step167670 : Forces 13 101 12 [1,2,0,10,0,7,6,11,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step167671 : Forces 13 101 12 [1,2,0,10,0,7,6,0,11,8,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step101908 : Forces 13 101 11 [1,2,0,10,0,7,6,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step167667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167668⟩, True.intro⟩, step167669⟩, True.intro⟩, True.intro⟩, step167670⟩, step167671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101909 : Forces 13 101 11 [1,2,0,0,10,7,6,0,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step101910 : Forces 13 101 11 [1,2,0,0,0,7,6,10,0,8,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x4a522c91c318818c2),(6667,p 0x2529162108)] ?_
  decide +kernel

theorem step101911 : Forces 13 101 11 [1,2,0,0,0,7,6,0,10,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2),(1,p 0x2108162108)] ?_
  decide +kernel

theorem step51316 : Forces 13 101 10 [1,2,0,0,0,7,6,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step101906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101907⟩, step101908⟩, step101909⟩, True.intro⟩, True.intro⟩, step101910⟩, step101911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22906 : Forces 13 101 9 [1,2,0,0,0,7,6,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51316
  decide +kernel

theorem step10649 : Forces 13 101 8 [1,2,0,0,0,7,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step22900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22901⟩, step22902⟩, step22903⟩, True.intro⟩, True.intro⟩, step22904⟩, step22905⟩, step22906⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
