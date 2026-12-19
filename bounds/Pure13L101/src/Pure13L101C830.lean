import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32142 : Forces 13 101 9 [1,3,0,0,5,7,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step32143 : Forces 13 101 9 [1,3,8,0,5,7,0,0,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step68399 : Forces 13 101 10 [1,3,0,8,5,7,0,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step68400 : Forces 13 101 10 [1,3,9,8,5,7,0,0,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step124850 : Forces 13 101 11 [1,3,0,8,5,7,9,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step124851 : Forces 13 101 11 [1,3,10,8,5,7,9,0,0,6,0,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step124852 : Forces 13 101 11 [1,3,0,8,5,7,9,10,0,6,0,2] [] Required := by
  refine priced 33 [(2,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step124853 : Forces 13 101 11 [1,3,0,8,5,7,9,0,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step124854 : Forces 13 101 11 [1,3,0,8,5,7,9,0,0,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68401 : Forces 13 101 10 [1,3,0,8,5,7,9,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step124850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124852⟩, step124853⟩, True.intro⟩, step124854⟩, True.intro⟩
  decide +kernel

theorem step68402 : Forces 13 101 10 [1,3,0,8,5,7,0,9,0,6,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step124855 : Forces 13 101 11 [1,3,0,8,5,7,0,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step124856 : Forces 13 101 11 [1,3,10,8,5,7,0,0,9,6,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step198757 : Forces 13 101 12 [1,3,0,8,5,7,10,0,9,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198758 : Forces 13 101 12 [1,3,11,8,5,7,10,0,9,6,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step198759 : Forces 13 101 12 [1,3,0,8,5,7,10,11,9,6,0,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step198760 : Forces 13 101 12 [1,3,0,8,5,7,10,0,9,6,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step124857 : Forces 13 101 11 [1,3,0,8,5,7,10,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step198757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198759⟩, True.intro⟩, True.intro⟩, step198760⟩, True.intro⟩
  decide +kernel

theorem step124858 : Forces 13 101 11 [1,3,0,8,5,7,0,10,9,6,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step124859 : Forces 13 101 11 [1,3,0,8,5,7,0,0,9,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68403 : Forces 13 101 10 [1,3,0,8,5,7,0,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step124855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124857⟩, step124858⟩, True.intro⟩, True.intro⟩, step124859⟩, True.intro⟩
  decide +kernel

theorem step124860 : Forces 13 101 11 [1,3,0,8,5,7,0,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step124861 : Forces 13 101 11 [1,3,10,8,5,7,0,0,0,6,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step124862 : Forces 13 101 11 [1,3,0,8,5,7,10,0,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step413821 : Forces 13 101 15 [1,3,0,8,5,7,0,10,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step413822 : Forces 13 101 15 [1,3,14,8,5,7,0,10,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step445889 : Forces 13 101 17 [1,3,0,8,5,7,14,10,0,6,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445890 : Forces 13 101 17 [1,3,16,8,5,7,14,10,0,6,9,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step445891 : Forces 13 101 17 [1,3,0,8,5,7,14,10,16,6,9,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step436293 : Forces 13 101 16 [1,3,0,8,5,7,14,10,0,6,9,2] [] Required := by
  refine splitGap ?_ step445889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413823 : Forces 13 101 15 [1,3,0,8,5,7,14,10,0,6,9,2] [] Required := by
  refine advance 9 11 ?_ step436293
  decide +kernel

theorem step413824 : Forces 13 101 15 [1,3,0,8,5,7,0,10,14,6,9,2] [] Required := by
  refine collision 3 6 8 10 20 ?_
  decide +kernel

theorem step368331 : Forces 13 101 14 [1,3,0,8,5,7,0,10,0,6,9,2] [] Required := by
  refine splitGap ?_ step413821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413823⟩, True.intro⟩, step413824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288651 : Forces 13 101 13 [1,3,0,8,5,7,0,10,0,6,9,2] [] Required := by
  refine advance 3 5 ?_ step368331
  decide +kernel

theorem step198761 : Forces 13 101 12 [1,3,0,8,5,7,0,10,0,6,9,2] [] Required := by
  refine advance 4 6 ?_ step288651
  decide +kernel

theorem step124863 : Forces 13 101 11 [1,3,0,8,5,7,0,10,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step198761
  decide +kernel

theorem step124864 : Forces 13 101 11 [1,3,0,8,5,7,0,0,10,6,9,2] [] Required := by
  refine priced 10001 [(556,p 0x32990730739439c82c518828c2),(555,p 0x2a88e730739439c82c518828c2),(3333,p 0x2239ce)] ?_
  decide +kernel

theorem step68404 : Forces 13 101 10 [1,3,0,8,5,7,0,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step124860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124862⟩, step124863⟩, step124864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32144 : Forces 13 101 9 [1,3,0,8,5,7,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step68399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68401⟩, step68402⟩, step68403⟩, True.intro⟩, step68404⟩, True.intro⟩
  decide +kernel

theorem step68405 : Forces 13 101 10 [1,3,0,0,5,7,8,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step68406 : Forces 13 101 10 [1,3,9,0,5,7,8,0,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step124865 : Forces 13 101 11 [1,3,0,9,5,7,8,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step124866 : Forces 13 101 11 [1,3,10,9,5,7,8,0,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step124867 : Forces 13 101 11 [1,3,0,9,5,7,8,10,0,6,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step198762 : Forces 13 101 12 [1,3,0,9,5,7,8,0,10,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198763 : Forces 13 101 12 [1,3,11,9,5,7,8,0,10,6,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step198764 : Forces 13 101 12 [1,3,0,9,5,7,8,11,10,6,0,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step198765 : Forces 13 101 12 [1,3,0,9,5,7,8,0,10,6,11,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step124868 : Forces 13 101 11 [1,3,0,9,5,7,8,0,10,6,0,2] [] Required := by
  refine splitGap ?_ step198762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198764⟩, True.intro⟩, True.intro⟩, step198765⟩, True.intro⟩
  decide +kernel

theorem step124869 : Forces 13 101 11 [1,3,0,9,5,7,8,0,0,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68407 : Forces 13 101 10 [1,3,0,9,5,7,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step124865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124867⟩, step124868⟩, True.intro⟩, step124869⟩, True.intro⟩
  decide +kernel

theorem step68408 : Forces 13 101 10 [1,3,0,0,5,7,8,9,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step68409 : Forces 13 101 10 [1,3,0,0,5,7,8,0,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step68410 : Forces 13 101 10 [1,3,0,0,5,7,8,0,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step32145 : Forces 13 101 9 [1,3,0,0,5,7,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step68405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68406⟩, step68407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68408⟩, step68409⟩, True.intro⟩, step68410⟩, True.intro⟩
  decide +kernel

theorem step68411 : Forces 13 101 10 [1,3,0,0,5,7,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step68412 : Forces 13 101 10 [1,3,9,0,5,7,0,8,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step124870 : Forces 13 101 11 [1,3,0,9,5,7,0,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124871 : Forces 13 101 11 [1,3,10,9,5,7,0,8,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step124872 : Forces 13 101 11 [1,3,0,9,5,7,10,8,0,6,0,2] [] Required := by
  refine priced 33 [(2,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step124873 : Forces 13 101 11 [1,3,0,9,5,7,0,8,10,6,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step124874 : Forces 13 101 11 [1,3,0,9,5,7,0,8,0,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68413 : Forces 13 101 10 [1,3,0,9,5,7,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step124870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124872⟩, True.intro⟩, step124873⟩, True.intro⟩, step124874⟩, True.intro⟩
  decide +kernel

theorem step124875 : Forces 13 101 11 [1,3,0,0,5,7,9,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step124876 : Forces 13 101 11 [1,3,10,0,5,7,9,8,0,6,0,2] [] Required := by
  refine priced 10005 [(385,p 0x19316a326250292714930949488e41872083902),(1538,p 0x3262d45494a02908),(192,p 0xc98b50a4a42908)] ?_
  decide +kernel

theorem step124877 : Forces 13 101 11 [1,3,0,10,5,7,9,8,0,6,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step124878 : Forces 13 101 11 [1,3,0,0,5,7,9,8,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step124879 : Forces 13 101 11 [1,3,0,0,5,7,9,8,0,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68414 : Forces 13 101 10 [1,3,0,0,5,7,9,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step124875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124876⟩, step124877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124878⟩, True.intro⟩, step124879⟩, True.intro⟩
  decide +kernel

theorem step124880 : Forces 13 101 11 [1,3,0,0,5,7,0,8,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step124881 : Forces 13 101 11 [1,3,10,0,5,7,0,8,9,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step124882 : Forces 13 101 11 [1,3,0,10,5,7,0,8,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step124883 : Forces 13 101 11 [1,3,0,0,5,7,10,8,9,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step124884 : Forces 13 101 11 [1,3,0,0,5,7,0,8,9,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68415 : Forces 13 101 10 [1,3,0,0,5,7,0,8,9,6,0,2] [] Required := by
  refine splitGap ?_ step124880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124881⟩, step124882⟩, True.intro⟩, True.intro⟩, step124883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124884⟩, True.intro⟩
  decide +kernel

theorem step124885 : Forces 13 101 11 [1,3,0,0,5,7,0,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step124886 : Forces 13 101 11 [1,3,10,0,5,7,0,8,0,6,9,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step124887 : Forces 13 101 11 [1,3,0,10,5,7,0,8,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step124888 : Forces 13 101 11 [1,3,0,0,5,7,10,8,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step368332 : Forces 13 101 14 [1,3,0,0,5,7,0,8,10,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step368333 : Forces 13 101 14 [1,3,13,0,5,7,0,8,10,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368334 : Forces 13 101 14 [1,3,0,13,5,7,0,8,10,6,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step368335 : Forces 13 101 14 [1,3,0,0,5,7,13,8,10,6,9,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step288652 : Forces 13 101 13 [1,3,0,0,5,7,0,8,10,6,9,2] [] Required := by
  refine splitGap ?_ step368332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368333⟩, step368334⟩, True.intro⟩, True.intro⟩, step368335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198766 : Forces 13 101 12 [1,3,0,0,5,7,0,8,10,6,9,2] [] Required := by
  refine advance 4 6 ?_ step288652
  decide +kernel

theorem step124889 : Forces 13 101 11 [1,3,0,0,5,7,0,8,10,6,9,2] [] Required := by
  refine advance 10 12 ?_ step198766
  decide +kernel

theorem step68416 : Forces 13 101 10 [1,3,0,0,5,7,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step124885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124886⟩, step124887⟩, True.intro⟩, True.intro⟩, step124888⟩, True.intro⟩, step124889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32146 : Forces 13 101 9 [1,3,0,0,5,7,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step68411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68412⟩, step68413⟩, True.intro⟩, True.intro⟩, step68414⟩, True.intro⟩, step68415⟩, True.intro⟩, step68416⟩, True.intro⟩
  decide +kernel

theorem step68417 : Forces 13 101 10 [1,3,0,0,5,7,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step68418 : Forces 13 101 10 [1,3,9,0,5,7,0,0,8,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68419 : Forces 13 101 10 [1,3,0,9,5,7,0,0,8,6,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step124890 : Forces 13 101 11 [1,3,0,0,5,7,9,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step124891 : Forces 13 101 11 [1,3,10,0,5,7,9,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step198767 : Forces 13 101 12 [1,3,0,10,5,7,9,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198768 : Forces 13 101 12 [1,3,11,10,5,7,9,0,8,6,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step198769 : Forces 13 101 12 [1,3,0,10,5,7,9,11,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step198770 : Forces 13 101 12 [1,3,0,10,5,7,9,0,8,6,11,2] [] Required := by
  refine priced 3 [(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step124892 : Forces 13 101 11 [1,3,0,10,5,7,9,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step198767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198769⟩, True.intro⟩, True.intro⟩, step198770⟩, True.intro⟩
  decide +kernel

theorem step124893 : Forces 13 101 11 [1,3,0,0,5,7,9,10,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step124894 : Forces 13 101 11 [1,3,0,0,5,7,9,0,8,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68420 : Forces 13 101 10 [1,3,0,0,5,7,9,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step124890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124891⟩, step124892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124893⟩, True.intro⟩, True.intro⟩, step124894⟩, True.intro⟩
  decide +kernel

theorem step124895 : Forces 13 101 11 [1,3,0,0,5,7,0,9,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step124896 : Forces 13 101 11 [1,3,10,0,5,7,0,9,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step124897 : Forces 13 101 11 [1,3,0,10,5,7,0,9,8,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step124898 : Forces 13 101 11 [1,3,0,0,5,7,10,9,8,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step124899 : Forces 13 101 11 [1,3,0,0,5,7,0,9,8,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step68421 : Forces 13 101 10 [1,3,0,0,5,7,0,9,8,6,0,2] [] Required := by
  refine splitGap ?_ step124895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124896⟩, step124897⟩, True.intro⟩, True.intro⟩, step124898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124899⟩, True.intro⟩
  decide +kernel

theorem step68422 : Forces 13 101 10 [1,3,0,0,5,7,0,0,8,6,9,2] [] Required := by
  refine priced 10000 [(769,p 0x5511ce60e728d24318818c2),(769,p 0x5511ce60e728d1c318818c2),(770,p 0x54f1ce60e728d1c318818c2),(769,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step32147 : Forces 13 101 9 [1,3,0,0,5,7,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step68417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68418⟩, step68419⟩, True.intro⟩, True.intro⟩, step68420⟩, step68421⟩, True.intro⟩, True.intro⟩, step68422⟩, True.intro⟩
  decide +kernel

theorem step68423 : Forces 13 101 10 [1,3,0,0,5,7,0,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step68424 : Forces 13 101 10 [1,3,9,0,5,7,0,0,0,6,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68425 : Forces 13 101 10 [1,3,0,9,5,7,0,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step68426 : Forces 13 101 10 [1,3,0,0,5,7,9,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step198771 : Forces 13 101 12 [1,3,0,0,5,7,0,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step198772 : Forces 13 101 12 [1,3,11,0,5,7,0,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step198773 : Forces 13 101 12 [1,3,0,11,5,7,0,9,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step368336 : Forces 13 101 14 [1,3,0,0,5,7,11,9,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step368337 : Forces 13 101 14 [1,3,13,0,5,7,11,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step368338 : Forces 13 101 14 [1,3,0,13,5,7,11,9,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step368339 : Forces 13 101 14 [1,3,0,0,5,7,11,9,13,6,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step288653 : Forces 13 101 13 [1,3,0,0,5,7,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step368336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368337⟩, step368338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198774 : Forces 13 101 12 [1,3,0,0,5,7,11,9,0,6,8,2] [] Required := by
  refine advance 4 6 ?_ step288653
  decide +kernel

theorem step368340 : Forces 13 101 14 [1,3,0,0,5,7,0,9,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step368341 : Forces 13 101 14 [1,3,13,0,5,7,0,9,11,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step368342 : Forces 13 101 14 [1,3,0,13,5,7,0,9,11,6,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step368343 : Forces 13 101 14 [1,3,0,0,5,7,13,9,11,6,8,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step288654 : Forces 13 101 13 [1,3,0,0,5,7,0,9,11,6,8,2] [] Required := by
  refine splitGap ?_ step368340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368341⟩, step368342⟩, True.intro⟩, True.intro⟩, step368343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198775 : Forces 13 101 12 [1,3,0,0,5,7,0,9,11,6,8,2] [] Required := by
  refine advance 4 6 ?_ step288654
  decide +kernel

theorem step124900 : Forces 13 101 11 [1,3,0,0,5,7,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step198771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198772⟩, step198773⟩, True.intro⟩, True.intro⟩, step198774⟩, True.intro⟩, step198775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68427 : Forces 13 101 10 [1,3,0,0,5,7,0,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step124900
  decide +kernel

theorem step68428 : Forces 13 101 10 [1,3,0,0,5,7,0,0,9,6,8,2] [] Required := by
  refine priced 10000 [(769,p 0x5511ce60e728d24318818c2),(769,p 0x5511ce60e728d1c318818c2),(770,p 0x54f1ce60e728d1c318818c2),(769,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step32148 : Forces 13 101 9 [1,3,0,0,5,7,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step68423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68424⟩, step68425⟩, True.intro⟩, True.intro⟩, step68426⟩, step68427⟩, step68428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14430 : Forces 13 101 8 [1,3,0,0,5,7,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step32142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32143⟩, step32144⟩, True.intro⟩, True.intro⟩, step32145⟩, step32146⟩, step32147⟩, True.intro⟩, step32148⟩, True.intro⟩
  decide +kernel

theorem step32149 : Forces 13 101 9 [1,3,0,0,5,0,7,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step68429 : Forces 13 101 10 [1,3,8,0,5,0,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step68430 : Forces 13 101 10 [1,3,8,9,5,0,7,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step124901 : Forces 13 101 11 [1,3,8,0,5,9,7,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step124902 : Forces 13 101 11 [1,3,8,10,5,9,7,0,0,6,0,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step368344 : Forces 13 101 14 [1,3,8,0,5,9,7,10,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step368345 : Forces 13 101 14 [1,3,8,13,5,9,7,10,0,6,0,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step368346 : Forces 13 101 14 [1,3,8,0,5,9,7,10,13,6,0,2] [] Required := by
  refine priced 3335 [(139,p 0x3262d4316918b40c59c88e41872083902),(486,p 0x64c5a82908)] ?_
  decide +kernel

theorem step368347 : Forces 13 101 14 [1,3,8,0,5,9,7,10,0,6,13,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step288655 : Forces 13 101 13 [1,3,8,0,5,9,7,10,0,6,0,2] [] Required := by
  refine splitGap ?_ step368344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368346⟩, True.intro⟩, step368347⟩, True.intro⟩
  decide +kernel

theorem step198776 : Forces 13 101 12 [1,3,8,0,5,9,7,10,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step288655
  decide +kernel

theorem step124903 : Forces 13 101 11 [1,3,8,0,5,9,7,10,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step198776
  decide +kernel

theorem step124904 : Forces 13 101 11 [1,3,8,0,5,9,7,0,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step124905 : Forces 13 101 11 [1,3,8,0,5,9,7,0,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68431 : Forces 13 101 10 [1,3,8,0,5,9,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step124901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124903⟩, step124904⟩, True.intro⟩, step124905⟩, True.intro⟩
  decide +kernel

theorem step124906 : Forces 13 101 11 [1,3,8,0,5,0,7,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step124907 : Forces 13 101 11 [1,3,8,10,5,0,7,9,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step368348 : Forces 13 101 14 [1,3,8,0,5,10,7,9,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step368349 : Forces 13 101 14 [1,3,8,13,5,10,7,9,0,6,0,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step368350 : Forces 13 101 14 [1,3,8,0,5,10,7,9,13,6,0,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step368351 : Forces 13 101 14 [1,3,8,0,5,10,7,9,0,6,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step288656 : Forces 13 101 13 [1,3,8,0,5,10,7,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step368348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368350⟩, True.intro⟩, step368351⟩, True.intro⟩
  decide +kernel

theorem step198777 : Forces 13 101 12 [1,3,8,0,5,10,7,9,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step288656
  decide +kernel

theorem step124908 : Forces 13 101 11 [1,3,8,0,5,10,7,9,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step198777
  decide +kernel

theorem step124909 : Forces 13 101 11 [1,3,8,0,5,0,7,9,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step124910 : Forces 13 101 11 [1,3,8,0,5,0,7,9,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68432 : Forces 13 101 10 [1,3,8,0,5,0,7,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step124906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124907⟩, True.intro⟩, step124908⟩, True.intro⟩, True.intro⟩, step124909⟩, True.intro⟩, step124910⟩, True.intro⟩
  decide +kernel

theorem step124911 : Forces 13 101 11 [1,3,8,0,5,0,7,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step124912 : Forces 13 101 11 [1,3,8,10,5,0,7,0,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step124913 : Forces 13 101 11 [1,3,8,0,5,10,7,0,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step124914 : Forces 13 101 11 [1,3,8,0,5,0,7,10,9,6,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step124915 : Forces 13 101 11 [1,3,8,0,5,0,7,0,9,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step68433 : Forces 13 101 10 [1,3,8,0,5,0,7,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step124911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124912⟩, True.intro⟩, step124913⟩, True.intro⟩, step124914⟩, True.intro⟩, True.intro⟩, step124915⟩, True.intro⟩
  decide +kernel

theorem step68434 : Forces 13 101 10 [1,3,8,0,5,0,7,0,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32150 : Forces 13 101 9 [1,3,8,0,5,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step68429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68430⟩, True.intro⟩, step68431⟩, True.intro⟩, step68432⟩, step68433⟩, True.intro⟩, step68434⟩, True.intro⟩
  decide +kernel

theorem step68435 : Forces 13 101 10 [1,3,0,8,5,0,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step68436 : Forces 13 101 10 [1,3,9,8,5,0,7,0,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step124916 : Forces 13 101 11 [1,3,0,8,5,9,7,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step124917 : Forces 13 101 11 [1,3,10,8,5,9,7,0,0,6,0,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step124918 : Forces 13 101 11 [1,3,0,8,5,9,7,10,0,6,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a326250312714930a4944a483c718838c2),(2,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step124919 : Forces 13 101 11 [1,3,0,8,5,9,7,0,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step124920 : Forces 13 101 11 [1,3,0,8,5,9,7,0,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step68437 : Forces 13 101 10 [1,3,0,8,5,9,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step124916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124918⟩, step124919⟩, True.intro⟩, step124920⟩, True.intro⟩
  decide +kernel

theorem step124921 : Forces 13 101 11 [1,3,0,8,5,0,7,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124922 : Forces 13 101 11 [1,3,10,8,5,0,7,9,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step124923 : Forces 13 101 11 [1,3,0,8,5,10,7,9,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step124924 : Forces 13 101 11 [1,3,0,8,5,0,7,9,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step124925 : Forces 13 101 11 [1,3,0,8,5,0,7,9,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step68438 : Forces 13 101 10 [1,3,0,8,5,0,7,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step124921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124922⟩, True.intro⟩, True.intro⟩, step124923⟩, True.intro⟩, True.intro⟩, step124924⟩, True.intro⟩, step124925⟩, True.intro⟩
  decide +kernel

theorem step124926 : Forces 13 101 11 [1,3,0,8,5,0,7,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124927 : Forces 13 101 11 [1,3,10,8,5,0,7,0,9,6,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step124928 : Forces 13 101 11 [1,3,0,8,5,10,7,0,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step124929 : Forces 13 101 11 [1,3,0,8,5,0,7,10,9,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step198778 : Forces 13 101 12 [1,3,0,8,5,0,7,0,9,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198779 : Forces 13 101 12 [1,3,11,8,5,0,7,0,9,6,10,2] [] Required := by
  refine collision 1 5 8 12 27 ?_
  decide +kernel

theorem step198780 : Forces 13 101 12 [1,3,0,8,5,11,7,0,9,6,10,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step198781 : Forces 13 101 12 [1,3,0,8,5,0,7,11,9,6,10,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step124930 : Forces 13 101 11 [1,3,0,8,5,0,7,0,9,6,10,2] [] Required := by
  refine splitGap ?_ step198778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198779⟩, True.intro⟩, True.intro⟩, step198780⟩, True.intro⟩, step198781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68439 : Forces 13 101 10 [1,3,0,8,5,0,7,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step124926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124927⟩, True.intro⟩, True.intro⟩, step124928⟩, True.intro⟩, step124929⟩, True.intro⟩, True.intro⟩, step124930⟩, True.intro⟩
  decide +kernel

theorem step124931 : Forces 13 101 11 [1,3,0,8,5,0,7,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124932 : Forces 13 101 11 [1,3,10,8,5,0,7,0,0,6,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step124933 : Forces 13 101 11 [1,3,0,8,5,10,7,0,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step124934 : Forces 13 101 11 [1,3,0,8,5,0,7,10,0,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step288657 : Forces 13 101 13 [1,3,0,8,5,0,7,0,10,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288658 : Forces 13 101 13 [1,3,12,8,5,0,7,0,10,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step288659 : Forces 13 101 13 [1,3,0,8,5,12,7,0,10,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step413825 : Forces 13 101 15 [1,3,0,8,5,0,7,12,10,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413826 : Forces 13 101 15 [1,3,14,8,5,0,7,12,10,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413827 : Forces 13 101 15 [1,3,0,8,5,14,7,12,10,6,9,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step368352 : Forces 13 101 14 [1,3,0,8,5,0,7,12,10,6,9,2] [] Required := by
  refine splitGap ?_ step413825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413826⟩, True.intro⟩, True.intro⟩, step413827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288660 : Forces 13 101 13 [1,3,0,8,5,0,7,12,10,6,9,2] [] Required := by
  refine advance 3 5 ?_ step368352
  decide +kernel

theorem step198782 : Forces 13 101 12 [1,3,0,8,5,0,7,0,10,6,9,2] [] Required := by
  refine splitGap ?_ step288657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288658⟩, True.intro⟩, True.intro⟩, step288659⟩, True.intro⟩, step288660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124935 : Forces 13 101 11 [1,3,0,8,5,0,7,0,10,6,9,2] [] Required := by
  refine advance 10 12 ?_ step198782
  decide +kernel

theorem step68440 : Forces 13 101 10 [1,3,0,8,5,0,7,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step124931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124932⟩, True.intro⟩, True.intro⟩, step124933⟩, True.intro⟩, step124934⟩, step124935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32151 : Forces 13 101 9 [1,3,0,8,5,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step68435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68436⟩, True.intro⟩, True.intro⟩, step68437⟩, True.intro⟩, step68438⟩, step68439⟩, True.intro⟩, step68440⟩, True.intro⟩
  decide +kernel

theorem step68441 : Forces 13 101 10 [1,3,0,0,5,8,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step68442 : Forces 13 101 10 [1,3,9,0,5,8,7,0,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step124936 : Forces 13 101 11 [1,3,0,9,5,8,7,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step124937 : Forces 13 101 11 [1,3,10,9,5,8,7,0,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step124938 : Forces 13 101 11 [1,3,0,9,5,8,7,10,0,6,0,2] [] Required := by
  refine priced 10006 [(556,p 0xc98b519312818938a498524a3c718838c2),(555,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step198783 : Forces 13 101 12 [1,3,0,9,5,8,7,0,10,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198784 : Forces 13 101 12 [1,3,11,9,5,8,7,0,10,6,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step198785 : Forces 13 101 12 [1,3,0,9,5,8,7,11,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step198786 : Forces 13 101 12 [1,3,0,9,5,8,7,0,10,6,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step124939 : Forces 13 101 11 [1,3,0,9,5,8,7,0,10,6,0,2] [] Required := by
  refine splitGap ?_ step198783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198785⟩, True.intro⟩, True.intro⟩, step198786⟩, True.intro⟩
  decide +kernel

theorem step124940 : Forces 13 101 11 [1,3,0,9,5,8,7,0,0,6,10,2] [] Required := by
  refine priced 4 [(1,p 0xaa2420e1c318818c2),(1,p 0x1544841c18c6)] ?_
  decide +kernel

theorem step68443 : Forces 13 101 10 [1,3,0,9,5,8,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step124936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124938⟩, step124939⟩, True.intro⟩, step124940⟩, True.intro⟩
  decide +kernel

theorem step124941 : Forces 13 101 11 [1,3,0,0,5,8,7,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step124942 : Forces 13 101 11 [1,3,10,0,5,8,7,9,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step124943 : Forces 13 101 11 [1,3,0,10,5,8,7,9,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step124944 : Forces 13 101 11 [1,3,0,0,5,8,7,9,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step124945 : Forces 13 101 11 [1,3,0,0,5,8,7,9,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step68444 : Forces 13 101 10 [1,3,0,0,5,8,7,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step124941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124942⟩, step124943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124944⟩, True.intro⟩, step124945⟩, True.intro⟩
  decide +kernel

theorem step68445 : Forces 13 101 10 [1,3,0,0,5,8,7,0,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step68446 : Forces 13 101 10 [1,3,0,0,5,8,7,0,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step32152 : Forces 13 101 9 [1,3,0,0,5,8,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step68441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68442⟩, step68443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68444⟩, step68445⟩, True.intro⟩, step68446⟩, True.intro⟩
  decide +kernel

theorem step68447 : Forces 13 101 10 [1,3,0,0,5,0,7,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step124946 : Forces 13 101 11 [1,3,9,0,5,0,7,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step124947 : Forces 13 101 11 [1,3,9,10,5,0,7,8,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step124948 : Forces 13 101 11 [1,3,9,0,5,10,7,8,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step124949 : Forces 13 101 11 [1,3,9,0,5,0,7,8,10,6,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step124950 : Forces 13 101 11 [1,3,9,0,5,0,7,8,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step68448 : Forces 13 101 10 [1,3,9,0,5,0,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step124946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124947⟩, True.intro⟩, step124948⟩, True.intro⟩, True.intro⟩, step124949⟩, True.intro⟩, step124950⟩, True.intro⟩
  decide +kernel

theorem step124951 : Forces 13 101 11 [1,3,0,9,5,0,7,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124952 : Forces 13 101 11 [1,3,10,9,5,0,7,8,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step124953 : Forces 13 101 11 [1,3,0,9,5,10,7,8,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step124954 : Forces 13 101 11 [1,3,0,9,5,0,7,8,10,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step198787 : Forces 13 101 12 [1,3,0,9,5,0,7,8,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198788 : Forces 13 101 12 [1,3,11,9,5,0,7,8,0,6,10,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step198789 : Forces 13 101 12 [1,3,0,9,5,11,7,8,0,6,10,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step198790 : Forces 13 101 12 [1,3,0,9,5,0,7,8,11,6,10,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(278,p 0x44731431882c518828c2),(833,p 0x318c)] ?_
  decide +kernel

theorem step124955 : Forces 13 101 11 [1,3,0,9,5,0,7,8,0,6,10,2] [] Required := by
  refine splitGap ?_ step198787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198788⟩, True.intro⟩, True.intro⟩, step198789⟩, True.intro⟩, True.intro⟩, step198790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68449 : Forces 13 101 10 [1,3,0,9,5,0,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step124951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124952⟩, True.intro⟩, True.intro⟩, step124953⟩, True.intro⟩, True.intro⟩, step124954⟩, True.intro⟩, step124955⟩, True.intro⟩
  decide +kernel

theorem step124956 : Forces 13 101 11 [1,3,0,0,5,9,7,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step124957 : Forces 13 101 11 [1,3,10,0,5,9,7,8,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step124958 : Forces 13 101 11 [1,3,0,10,5,9,7,8,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step124959 : Forces 13 101 11 [1,3,0,0,5,9,7,8,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step124960 : Forces 13 101 11 [1,3,0,0,5,9,7,8,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step68450 : Forces 13 101 10 [1,3,0,0,5,9,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step124956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124957⟩, step124958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124959⟩, True.intro⟩, step124960⟩, True.intro⟩
  decide +kernel

theorem step68451 : Forces 13 101 10 [1,3,0,0,5,0,7,8,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step68452 : Forces 13 101 10 [1,3,0,0,5,0,7,8,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step32153 : Forces 13 101 9 [1,3,0,0,5,0,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step68447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68448⟩, step68449⟩, True.intro⟩, step68450⟩, True.intro⟩, True.intro⟩, step68451⟩, True.intro⟩, step68452⟩, True.intro⟩
  decide +kernel

theorem step68453 : Forces 13 101 10 [1,3,0,0,5,0,7,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step124961 : Forces 13 101 11 [1,3,9,0,5,0,7,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step124962 : Forces 13 101 11 [1,3,9,10,5,0,7,0,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step198791 : Forces 13 101 12 [1,3,9,0,5,10,7,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step198792 : Forces 13 101 12 [1,3,9,11,5,10,7,0,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step198793 : Forces 13 101 12 [1,3,9,0,5,10,7,11,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step198794 : Forces 13 101 12 [1,3,9,0,5,10,7,0,8,6,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step124963 : Forces 13 101 11 [1,3,9,0,5,10,7,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step198791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step198792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198793⟩, True.intro⟩, True.intro⟩, step198794⟩, True.intro⟩
  decide +kernel

theorem step124964 : Forces 13 101 11 [1,3,9,0,5,0,7,10,8,6,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step124965 : Forces 13 101 11 [1,3,9,0,5,0,7,0,8,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step68454 : Forces 13 101 10 [1,3,9,0,5,0,7,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step124961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124962⟩, True.intro⟩, step124963⟩, True.intro⟩, step124964⟩, True.intro⟩, True.intro⟩, step124965⟩, True.intro⟩
  decide +kernel

theorem step68455 : Forces 13 101 10 [1,3,0,9,5,0,7,0,8,6,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step68456 : Forces 13 101 10 [1,3,0,0,5,9,7,0,8,6,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step68457 : Forces 13 101 10 [1,3,0,0,5,0,7,9,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step124966 : Forces 13 101 11 [1,3,0,0,5,0,7,0,8,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step124967 : Forces 13 101 11 [1,3,10,0,5,0,7,0,8,6,9,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step124968 : Forces 13 101 11 [1,3,0,10,5,0,7,0,8,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step124969 : Forces 13 101 11 [1,3,0,0,5,10,7,0,8,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step124970 : Forces 13 101 11 [1,3,0,0,5,0,7,10,8,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step68458 : Forces 13 101 10 [1,3,0,0,5,0,7,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step124966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124967⟩, step124968⟩, True.intro⟩, step124969⟩, True.intro⟩, step124970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32154 : Forces 13 101 9 [1,3,0,0,5,0,7,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step68453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68454⟩, step68455⟩, True.intro⟩, step68456⟩, True.intro⟩, step68457⟩, True.intro⟩, True.intro⟩, step68458⟩, True.intro⟩
  decide +kernel

theorem step68459 : Forces 13 101 10 [1,3,0,0,5,0,7,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step68460 : Forces 13 101 10 [1,3,9,0,5,0,7,0,0,6,8,2] [] Required := by
  refine priced 10002 [(667,p 0xcaa4a0e44731458a41852082902),(2000,p 0xaa2420e3c63142908),(666,p 0x2a89083863182108)] ?_
  decide +kernel

theorem step68461 : Forces 13 101 10 [1,3,0,9,5,0,7,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step68462 : Forces 13 101 10 [1,3,0,0,5,9,7,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step68463 : Forces 13 101 10 [1,3,0,0,5,0,7,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step198795 : Forces 13 101 12 [1,3,0,0,5,0,7,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step198796 : Forces 13 101 12 [1,3,11,0,5,0,7,0,9,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step198797 : Forces 13 101 12 [1,3,0,11,5,0,7,0,9,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step198798 : Forces 13 101 12 [1,3,0,0,5,11,7,0,9,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step198799 : Forces 13 101 12 [1,3,0,0,5,0,7,11,9,6,8,2] [] Required := by
  refine priced 9999 [(476,p 0x992628f2c518828c2),(476,p 0x990628d2c518828c2),(477,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step124971 : Forces 13 101 11 [1,3,0,0,5,0,7,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step198795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198796⟩, step198797⟩, True.intro⟩, step198798⟩, True.intro⟩, step198799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68464 : Forces 13 101 10 [1,3,0,0,5,0,7,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step124971
  decide +kernel

theorem step32155 : Forces 13 101 9 [1,3,0,0,5,0,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step68459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68460⟩, step68461⟩, True.intro⟩, step68462⟩, True.intro⟩, step68463⟩, step68464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14431 : Forces 13 101 8 [1,3,0,0,5,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step32149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32150⟩, step32151⟩, True.intro⟩, step32152⟩, True.intro⟩, step32153⟩, step32154⟩, True.intro⟩, step32155⟩, True.intro⟩
  decide +kernel

end Pure13L101
