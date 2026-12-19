import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step120518 : Forces 13 101 11 [1,7,0,6,0,4,0,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191864 : Forces 13 101 12 [1,7,10,6,0,4,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step191865 : Forces 13 101 12 [1,7,10,6,11,4,0,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step279865 : Forces 13 101 13 [1,7,10,6,0,4,11,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279866 : Forces 13 101 13 [1,7,10,6,12,4,11,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step279867 : Forces 13 101 13 [1,7,10,6,0,4,11,12,9,0,2,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step279868 : Forces 13 101 13 [1,7,10,6,0,4,11,0,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191866 : Forces 13 101 12 [1,7,10,6,0,4,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step279865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279866⟩, True.intro⟩, True.intro⟩, step279867⟩, True.intro⟩, step279868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279869 : Forces 13 101 13 [1,7,10,6,0,4,0,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279870 : Forces 13 101 13 [1,7,10,6,12,4,0,11,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step279871 : Forces 13 101 13 [1,7,10,6,0,4,12,11,9,0,2,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step279872 : Forces 13 101 13 [1,7,10,6,0,4,0,11,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191867 : Forces 13 101 12 [1,7,10,6,0,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step279869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279870⟩, True.intro⟩, step279871⟩, True.intro⟩, True.intro⟩, step279872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191868 : Forces 13 101 12 [1,7,10,6,0,4,0,0,9,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step120519 : Forces 13 101 11 [1,7,10,6,0,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step191864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191865⟩, True.intro⟩, step191866⟩, step191867⟩, True.intro⟩, step191868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191869 : Forces 13 101 12 [1,7,0,6,10,4,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step191870 : Forces 13 101 12 [1,7,11,6,10,4,0,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step279873 : Forces 13 101 13 [1,7,0,6,10,4,11,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279874 : Forces 13 101 13 [1,7,12,6,10,4,11,0,9,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step363559 : Forces 13 101 14 [1,7,0,6,10,4,11,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363560 : Forces 13 101 14 [1,7,13,6,10,4,11,12,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step363561 : Forces 13 101 14 [1,7,0,6,10,4,11,12,9,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279875 : Forces 13 101 13 [1,7,0,6,10,4,11,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step363559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279876 : Forces 13 101 13 [1,7,0,6,10,4,11,0,9,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191871 : Forces 13 101 12 [1,7,0,6,10,4,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step279873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279875⟩, True.intro⟩, step279876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191872 : Forces 13 101 12 [1,7,0,6,10,4,0,11,9,0,2,3] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step191873 : Forces 13 101 12 [1,7,0,6,10,4,0,0,9,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step120520 : Forces 13 101 11 [1,7,0,6,10,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step191869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191871⟩, step191872⟩, True.intro⟩, step191873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191874 : Forces 13 101 12 [1,7,0,6,0,4,10,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step279877 : Forces 13 101 13 [1,7,11,6,0,4,10,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279878 : Forces 13 101 13 [1,7,11,6,12,4,10,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step363562 : Forces 13 101 14 [1,7,11,6,0,4,10,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step363563 : Forces 13 101 14 [1,7,11,6,13,4,10,12,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step363564 : Forces 13 101 14 [1,7,11,6,0,4,10,12,9,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step279879 : Forces 13 101 13 [1,7,11,6,0,4,10,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step363562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279880 : Forces 13 101 13 [1,7,11,6,0,4,10,0,9,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step191875 : Forces 13 101 12 [1,7,11,6,0,4,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step279877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279878⟩, True.intro⟩, True.intro⟩, step279879⟩, True.intro⟩, step279880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279881 : Forces 13 101 13 [1,7,0,6,11,4,10,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279882 : Forces 13 101 13 [1,7,12,6,11,4,10,0,9,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step279883 : Forces 13 101 13 [1,7,0,6,11,4,10,12,9,0,2,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step279884 : Forces 13 101 13 [1,7,0,6,11,4,10,0,9,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step191876 : Forces 13 101 12 [1,7,0,6,11,4,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step279881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279883⟩, True.intro⟩, step279884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279885 : Forces 13 101 13 [1,7,0,6,0,4,10,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279886 : Forces 13 101 13 [1,7,12,6,0,4,10,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step363565 : Forces 13 101 14 [1,7,0,6,12,4,10,11,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363566 : Forces 13 101 14 [1,7,13,6,12,4,10,11,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step363567 : Forces 13 101 14 [1,7,0,6,12,4,10,11,9,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step279887 : Forces 13 101 13 [1,7,0,6,12,4,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step363565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279888 : Forces 13 101 13 [1,7,0,6,0,4,10,11,9,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step191877 : Forces 13 101 12 [1,7,0,6,0,4,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step279885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279886⟩, True.intro⟩, step279887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279889 : Forces 13 101 13 [1,7,0,6,0,4,10,0,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step279890 : Forces 13 101 13 [1,7,12,6,0,4,10,0,9,11,2,3] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step279891 : Forces 13 101 13 [1,7,0,6,12,4,10,0,9,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step279892 : Forces 13 101 13 [1,7,0,6,0,4,10,12,9,11,2,3] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step191878 : Forces 13 101 12 [1,7,0,6,0,4,10,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step279889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279890⟩, True.intro⟩, step279891⟩, True.intro⟩, True.intro⟩, step279892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120521 : Forces 13 101 11 [1,7,0,6,0,4,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step191874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191875⟩, True.intro⟩, step191876⟩, True.intro⟩, True.intro⟩, step191877⟩, True.intro⟩, step191878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191879 : Forces 13 101 12 [1,7,0,6,0,4,0,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191880 : Forces 13 101 12 [1,7,11,6,0,4,0,10,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step279893 : Forces 13 101 13 [1,7,0,6,11,4,0,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step279894 : Forces 13 101 13 [1,7,12,6,11,4,0,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step363568 : Forces 13 101 14 [1,7,0,6,11,4,12,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363569 : Forces 13 101 14 [1,7,13,6,11,4,12,10,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step363570 : Forces 13 101 14 [1,7,0,6,11,4,12,10,9,13,2,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step279895 : Forces 13 101 13 [1,7,0,6,11,4,12,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step363568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279896 : Forces 13 101 13 [1,7,0,6,11,4,0,10,9,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step191881 : Forces 13 101 12 [1,7,0,6,11,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step279893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279895⟩, True.intro⟩, True.intro⟩, step279896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279897 : Forces 13 101 13 [1,7,0,6,0,4,11,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279898 : Forces 13 101 13 [1,7,12,6,0,4,11,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step363571 : Forces 13 101 14 [1,7,0,6,12,4,11,10,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363572 : Forces 13 101 14 [1,7,13,6,12,4,11,10,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step363573 : Forces 13 101 14 [1,7,0,6,12,4,11,10,9,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step279899 : Forces 13 101 13 [1,7,0,6,12,4,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step363571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279900 : Forces 13 101 13 [1,7,0,6,0,4,11,10,9,12,2,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step191882 : Forces 13 101 12 [1,7,0,6,0,4,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step279897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279898⟩, True.intro⟩, step279899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279901 : Forces 13 101 13 [1,7,0,6,0,4,0,10,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step279902 : Forces 13 101 13 [1,7,12,6,0,4,0,10,9,11,2,3] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step279903 : Forces 13 101 13 [1,7,0,6,12,4,0,10,9,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step279904 : Forces 13 101 13 [1,7,0,6,0,4,12,10,9,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step191883 : Forces 13 101 12 [1,7,0,6,0,4,0,10,9,11,2,3] [] Required := by
  refine splitGap ?_ step279901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279902⟩, True.intro⟩, step279903⟩, True.intro⟩, step279904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120522 : Forces 13 101 11 [1,7,0,6,0,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step191879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191880⟩, True.intro⟩, step191881⟩, True.intro⟩, step191882⟩, True.intro⟩, True.intro⟩, step191883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191884 : Forces 13 101 12 [1,7,0,6,0,4,0,0,9,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191885 : Forces 13 101 12 [1,7,11,6,0,4,0,0,9,10,2,3] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step191886 : Forces 13 101 12 [1,7,0,6,11,4,0,0,9,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step191887 : Forces 13 101 12 [1,7,0,6,0,4,11,0,9,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step191888 : Forces 13 101 12 [1,7,0,6,0,4,0,11,9,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step120523 : Forces 13 101 11 [1,7,0,6,0,4,0,0,9,10,2,3] [] Required := by
  refine splitGap ?_ step191884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191885⟩, True.intro⟩, step191886⟩, True.intro⟩, step191887⟩, step191888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65502 : Forces 13 101 10 [1,7,0,6,0,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step120518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120519⟩, True.intro⟩, step120520⟩, True.intro⟩, step120521⟩, step120522⟩, True.intro⟩, step120523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120524 : Forces 13 101 11 [1,7,0,6,0,4,0,0,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step120525 : Forces 13 101 11 [1,7,10,6,0,4,0,0,0,9,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x194d120e61a3148),(1666,p 0x4d13c7398314a),(1667,p 0x4210)] ?_
  decide +kernel

theorem step120526 : Forces 13 101 11 [1,7,0,6,10,4,0,0,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step120527 : Forces 13 101 11 [1,7,0,6,0,4,10,0,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step279905 : Forces 13 101 13 [1,7,0,6,0,4,0,10,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step279906 : Forces 13 101 13 [1,7,12,6,0,4,0,10,0,9,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step363574 : Forces 13 101 14 [1,7,0,6,12,4,0,10,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step363575 : Forces 13 101 14 [1,7,13,6,12,4,0,10,0,9,2,3] [] Required := by
  refine priced 5 [(1,p 0x324a5044839839ca)] ?_
  decide +kernel

theorem step363576 : Forces 13 101 14 [1,7,0,6,12,4,13,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step363577 : Forces 13 101 14 [1,7,0,6,12,4,0,10,13,9,2,3] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step279907 : Forces 13 101 13 [1,7,0,6,12,4,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step363574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363576⟩, True.intro⟩, step363577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363578 : Forces 13 101 14 [1,7,0,6,0,4,12,10,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step363579 : Forces 13 101 14 [1,7,13,6,0,4,12,10,0,9,2,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step435513 : Forces 13 101 16 [1,7,0,6,13,4,12,10,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435514 : Forces 13 101 16 [1,7,15,6,13,4,12,10,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step435515 : Forces 13 101 16 [1,7,0,6,13,4,12,10,15,9,2,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step411422 : Forces 13 101 15 [1,7,0,6,13,4,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step435513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363580 : Forces 13 101 14 [1,7,0,6,13,4,12,10,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411422
  decide +kernel

theorem step363581 : Forces 13 101 14 [1,7,0,6,0,4,12,10,13,9,2,3] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step279908 : Forces 13 101 13 [1,7,0,6,0,4,12,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step363578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363579⟩, True.intro⟩, step363580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363582 : Forces 13 101 14 [1,7,0,6,0,4,0,10,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step363583 : Forces 13 101 14 [1,7,13,6,0,4,0,10,12,9,2,3] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step363584 : Forces 13 101 14 [1,7,0,6,13,4,0,10,12,9,2,3] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step363585 : Forces 13 101 14 [1,7,0,6,0,4,13,10,12,9,2,3] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step279909 : Forces 13 101 13 [1,7,0,6,0,4,0,10,12,9,2,3] [] Required := by
  refine splitGap ?_ step363582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363583⟩, True.intro⟩, step363584⟩, True.intro⟩, step363585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191889 : Forces 13 101 12 [1,7,0,6,0,4,0,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step279905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279906⟩, True.intro⟩, step279907⟩, True.intro⟩, step279908⟩, True.intro⟩, step279909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120528 : Forces 13 101 11 [1,7,0,6,0,4,0,10,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step191889
  decide +kernel

theorem step279910 : Forces 13 101 13 [1,7,0,6,0,4,0,0,10,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step279911 : Forces 13 101 13 [1,7,12,6,0,4,0,0,10,9,2,3] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step279912 : Forces 13 101 13 [1,7,0,6,12,4,0,0,10,9,2,3] [] Required := by
  refine priced 4 [(1,p 0x9a239cc24318818c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step363586 : Forces 13 101 14 [1,7,0,6,0,4,12,0,10,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step363587 : Forces 13 101 14 [1,7,13,6,0,4,12,0,10,9,2,3] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step363588 : Forces 13 101 14 [1,7,0,6,13,4,12,0,10,9,2,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step435516 : Forces 13 101 16 [1,7,0,6,0,4,12,13,10,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step435517 : Forces 13 101 16 [1,7,15,6,0,4,12,13,10,9,2,3] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step435518 : Forces 13 101 16 [1,7,0,6,15,4,12,13,10,9,2,3] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step411423 : Forces 13 101 15 [1,7,0,6,0,4,12,13,10,9,2,3] [] Required := by
  refine splitGap ?_ step435516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435517⟩, True.intro⟩, step435518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363589 : Forces 13 101 14 [1,7,0,6,0,4,12,13,10,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411423
  decide +kernel

theorem step279913 : Forces 13 101 13 [1,7,0,6,0,4,12,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step363586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363587⟩, True.intro⟩, step363588⟩, True.intro⟩, True.intro⟩, step363589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279914 : Forces 13 101 13 [1,7,0,6,0,4,0,12,10,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step191890 : Forces 13 101 12 [1,7,0,6,0,4,0,0,10,9,2,3] [] Required := by
  refine splitGap ?_ step279910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279911⟩, True.intro⟩, step279912⟩, True.intro⟩, step279913⟩, step279914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120529 : Forces 13 101 11 [1,7,0,6,0,4,0,0,10,9,2,3] [] Required := by
  refine advance 9 11 ?_ step191890
  decide +kernel

theorem step65503 : Forces 13 101 10 [1,7,0,6,0,4,0,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step120524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120525⟩, True.intro⟩, step120526⟩, True.intro⟩, step120527⟩, step120528⟩, step120529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30919 : Forces 13 101 9 [1,0,7,6,0,4,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e622394814a3162882),(1,p 0x32ca6990730f18a4122082),(1,p 0x329a688e730d14a40e1882)] ?_
  decide +kernel

theorem step30920 : Forces 13 101 9 [1,8,7,6,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x6534d11ce61a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step30921 : Forces 13 101 9 [1,0,7,6,8,4,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step65504 : Forces 13 101 10 [1,0,7,6,0,4,8,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step65505 : Forces 13 101 10 [1,9,7,6,0,4,8,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6594c941c420c3c62902946),(715,p 0x32ba64a0e21061e3148),(714,p 0x194d321071a2948),(714,p 0x264210)] ?_
  decide +kernel

theorem step65506 : Forces 13 101 10 [1,0,7,6,9,4,8,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step120530 : Forces 13 101 11 [1,0,7,6,0,4,8,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step120531 : Forces 13 101 11 [1,10,7,6,0,4,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step120532 : Forces 13 101 11 [1,0,7,6,10,4,8,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step120533 : Forces 13 101 11 [1,0,7,6,0,4,8,9,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step120534 : Forces 13 101 11 [1,0,7,6,0,4,8,9,0,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65507 : Forces 13 101 10 [1,0,7,6,0,4,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step120530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120531⟩, True.intro⟩, True.intro⟩, step120532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120533⟩, step120534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65508 : Forces 13 101 10 [1,0,7,6,0,4,8,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step65509 : Forces 13 101 10 [1,0,7,6,0,4,8,0,0,9,2,3] [] Required := by
  refine priced 9999 [(217,p 0xcb2520e250622394818a3122082),(218,p 0xcb24a0e25061e394818a3122082),(869,p 0xca6420e21061e314814a3122082),(1087,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step30922 : Forces 13 101 9 [1,0,7,6,0,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65505⟩, True.intro⟩, True.intro⟩, step65506⟩, True.intro⟩, True.intro⟩, step65507⟩, step65508⟩, step65509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65510 : Forces 13 101 10 [1,0,7,6,0,4,0,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step65511 : Forces 13 101 10 [1,9,7,6,0,4,0,8,0,0,2,3] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148),(1,p 0x4a52)] ?_
  decide +kernel

theorem step65512 : Forces 13 101 10 [1,0,7,6,9,4,0,8,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step65513 : Forces 13 101 10 [1,0,7,6,0,4,9,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step65514 : Forces 13 101 10 [1,0,7,6,0,4,0,8,9,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x19314916a41324e61e314818a3122082),(715,p 0xc98a49324e61e314818a3122082)] ?_
  decide +kernel

theorem step120535 : Forces 13 101 11 [1,0,7,6,0,4,0,8,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step120536 : Forces 13 101 11 [1,10,7,6,0,4,0,8,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step120537 : Forces 13 101 11 [1,0,7,6,10,4,0,8,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step120538 : Forces 13 101 11 [1,0,7,6,0,4,10,8,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step120539 : Forces 13 101 11 [1,0,7,6,0,4,0,8,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step65515 : Forces 13 101 10 [1,0,7,6,0,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step120535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120536⟩, True.intro⟩, True.intro⟩, step120537⟩, True.intro⟩, step120538⟩, True.intro⟩, step120539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30923 : Forces 13 101 9 [1,0,7,6,0,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step65510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65511⟩, True.intro⟩, True.intro⟩, step65512⟩, True.intro⟩, step65513⟩, True.intro⟩, step65514⟩, step65515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30924 : Forces 13 101 9 [1,0,7,6,0,4,0,0,8,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x3262925d324e61e314818a3122082),(1,p 0x3262924d324e61e314818a3122082),(1,p 0x3262924d320e61e314814a3122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step30925 : Forces 13 101 9 [1,0,7,6,0,4,0,0,0,8,2,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step14114 : Forces 13 101 8 [1,0,7,6,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30920⟩, True.intro⟩, True.intro⟩, step30921⟩, True.intro⟩, step30922⟩, step30923⟩, step30924⟩, step30925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14115 : Forces 13 101 8 [1,0,0,6,7,4,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(110,p 0x65965724e612728939079a3082),(659,p 0x65965324e610728839069a3082),(660,p 0x194d13c739838a1082),(439,p 0x174d11ce70a1082),(55,p 0x25290a1082)] ?_
  decide +kernel

theorem step30926 : Forces 13 101 9 [1,0,0,6,0,4,7,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step120540 : Forces 13 101 11 [1,8,0,6,0,4,7,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step279915 : Forces 13 101 13 [1,8,10,6,0,4,7,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step279916 : Forces 13 101 13 [1,8,10,6,12,4,7,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step279917 : Forces 13 101 13 [1,8,10,6,0,4,7,12,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step363590 : Forces 13 101 14 [1,8,10,6,0,4,7,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363591 : Forces 13 101 14 [1,8,10,6,13,4,7,0,12,0,2,3] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step363592 : Forces 13 101 14 [1,8,10,6,0,4,7,13,12,0,2,3] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step363593 : Forces 13 101 14 [1,8,10,6,0,4,7,0,12,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step279918 : Forces 13 101 13 [1,8,10,6,0,4,7,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step363590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363591⟩, True.intro⟩, True.intro⟩, step363592⟩, True.intro⟩, step363593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279919 : Forces 13 101 13 [1,8,10,6,0,4,7,0,0,12,2,3] [] Required := by
  refine priced 25 [(4,p 0xca64a0e21061e3148),(1,p 0x9a2420e21061e3148)] ?_
  decide +kernel

theorem step191891 : Forces 13 101 12 [1,8,10,6,0,4,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step279915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279916⟩, True.intro⟩, True.intro⟩, step279917⟩, step279918⟩, step279919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120541 : Forces 13 101 11 [1,8,10,6,0,4,7,0,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step191891
  decide +kernel

theorem step120542 : Forces 13 101 11 [1,8,0,6,10,4,7,0,0,0,2,3] [] Required := by
  refine priced 10001 [(833,p 0xcb29928389418420a2c418820c2),(417,p 0x6594c941c420c24418820c2),(417,p 0x6554c841c420c24318818c2),(416,p 0xba64210)] ?_
  decide +kernel

theorem step279920 : Forces 13 101 13 [1,8,0,6,0,4,7,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step279921 : Forces 13 101 13 [1,8,12,6,0,4,7,10,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step363594 : Forces 13 101 14 [1,8,0,6,12,4,7,10,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step363595 : Forces 13 101 14 [1,8,13,6,12,4,7,10,0,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step363596 : Forces 13 101 14 [1,8,0,6,12,4,7,10,13,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step363597 : Forces 13 101 14 [1,8,0,6,12,4,7,10,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step279922 : Forces 13 101 13 [1,8,0,6,12,4,7,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step363594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363596⟩, step363597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363598 : Forces 13 101 14 [1,8,0,6,0,4,7,10,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363599 : Forces 13 101 14 [1,8,13,6,0,4,7,10,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step363600 : Forces 13 101 14 [1,8,0,6,13,4,7,10,12,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step411424 : Forces 13 101 15 [1,8,0,6,0,4,7,10,12,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step411425 : Forces 13 101 15 [1,8,14,6,0,4,7,10,12,13,2,3] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step411426 : Forces 13 101 15 [1,8,0,6,14,4,7,10,12,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step363601 : Forces 13 101 14 [1,8,0,6,0,4,7,10,12,13,2,3] [] Required := by
  refine splitGap ?_ step411424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411425⟩, True.intro⟩, step411426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279923 : Forces 13 101 13 [1,8,0,6,0,4,7,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step363598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363599⟩, True.intro⟩, step363600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279924 : Forces 13 101 13 [1,8,0,6,0,4,7,10,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step191892 : Forces 13 101 12 [1,8,0,6,0,4,7,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step279920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279921⟩, True.intro⟩, step279922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279923⟩, step279924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120543 : Forces 13 101 11 [1,8,0,6,0,4,7,10,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step191892
  decide +kernel

theorem step279925 : Forces 13 101 13 [1,8,0,6,0,4,7,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step363602 : Forces 13 101 14 [1,8,12,6,0,4,7,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step363603 : Forces 13 101 14 [1,8,12,6,13,4,7,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step363604 : Forces 13 101 14 [1,8,12,6,0,4,7,13,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step363605 : Forces 13 101 14 [1,8,12,6,0,4,7,0,10,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step279926 : Forces 13 101 13 [1,8,12,6,0,4,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step363602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363603⟩, True.intro⟩, True.intro⟩, step363604⟩, True.intro⟩, step363605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363606 : Forces 13 101 14 [1,8,0,6,12,4,7,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step363607 : Forces 13 101 14 [1,8,13,6,12,4,7,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step363608 : Forces 13 101 14 [1,8,0,6,12,4,7,13,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step363609 : Forces 13 101 14 [1,8,0,6,12,4,7,0,10,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step279927 : Forces 13 101 13 [1,8,0,6,12,4,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step363606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363608⟩, True.intro⟩, step363609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363610 : Forces 13 101 14 [1,8,0,6,0,4,7,12,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363611 : Forces 13 101 14 [1,8,13,6,0,4,7,12,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step363612 : Forces 13 101 14 [1,8,0,6,13,4,7,12,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step363613 : Forces 13 101 14 [1,8,0,6,0,4,7,12,10,13,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step279928 : Forces 13 101 13 [1,8,0,6,0,4,7,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step363610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363611⟩, True.intro⟩, step363612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363614 : Forces 13 101 14 [1,8,0,6,0,4,7,0,10,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step363615 : Forces 13 101 14 [1,8,13,6,0,4,7,0,10,12,2,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step363616 : Forces 13 101 14 [1,8,0,6,13,4,7,0,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step363617 : Forces 13 101 14 [1,8,0,6,0,4,7,13,10,12,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step279929 : Forces 13 101 13 [1,8,0,6,0,4,7,0,10,12,2,3] [] Required := by
  refine splitGap ?_ step363614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363615⟩, True.intro⟩, step363616⟩, True.intro⟩, True.intro⟩, step363617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191893 : Forces 13 101 12 [1,8,0,6,0,4,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step279925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279926⟩, True.intro⟩, step279927⟩, True.intro⟩, True.intro⟩, step279928⟩, True.intro⟩, step279929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120544 : Forces 13 101 11 [1,8,0,6,0,4,7,0,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step191893
  decide +kernel

theorem step120545 : Forces 13 101 11 [1,8,0,6,0,4,7,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x990840529418c6)] ?_
  decide +kernel

theorem step65516 : Forces 13 101 10 [1,8,0,6,0,4,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step120540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120541⟩, True.intro⟩, step120542⟩, True.intro⟩, True.intro⟩, step120543⟩, step120544⟩, step120545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30927 : Forces 13 101 9 [1,8,0,6,0,4,7,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65516
  decide +kernel

theorem step65517 : Forces 13 101 10 [1,0,8,6,0,4,7,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step65518 : Forces 13 101 10 [1,9,8,6,0,4,7,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6594c941c420c3c62902946),(715,p 0x32ba64a0e21061e3148),(714,p 0x194d321071a2948),(714,p 0x264210)] ?_
  decide +kernel

theorem step65519 : Forces 13 101 10 [1,0,8,6,9,4,7,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step120546 : Forces 13 101 11 [1,0,8,6,0,4,7,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step120547 : Forces 13 101 11 [1,10,8,6,0,4,7,9,0,0,2,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step120548 : Forces 13 101 11 [1,0,8,6,10,4,7,9,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step120549 : Forces 13 101 11 [1,0,8,6,0,4,7,9,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step120550 : Forces 13 101 11 [1,0,8,6,0,4,7,9,0,10,2,3] [] Required := by
  refine priced 10005 [(556,p 0x64c4a0624e25262241481ca3162882),(2777,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step65520 : Forces 13 101 10 [1,0,8,6,0,4,7,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step120546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120547⟩, True.intro⟩, True.intro⟩, step120548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120549⟩, step120550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65521 : Forces 13 101 10 [1,0,8,6,0,4,7,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step65522 : Forces 13 101 10 [1,0,8,6,0,4,7,0,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step30928 : Forces 13 101 9 [1,0,8,6,0,4,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65518⟩, True.intro⟩, True.intro⟩, step65519⟩, True.intro⟩, True.intro⟩, step65520⟩, step65521⟩, step65522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30929 : Forces 13 101 9 [1,0,0,6,8,4,7,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step65523 : Forces 13 101 10 [1,0,0,6,0,4,7,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step279930 : Forces 13 101 13 [1,9,0,6,0,4,7,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step363618 : Forces 13 101 14 [1,9,12,6,0,4,7,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step363619 : Forces 13 101 14 [1,9,12,6,13,4,7,8,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step363620 : Forces 13 101 14 [1,9,12,6,0,4,7,8,13,0,2,3] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step363621 : Forces 13 101 14 [1,9,12,6,0,4,7,8,0,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step279931 : Forces 13 101 13 [1,9,12,6,0,4,7,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step363618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363620⟩, step363621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279932 : Forces 13 101 13 [1,9,0,6,12,4,7,8,0,0,2,3] [] Required := by
  refine priced 10003 [(513,p 0xcb2625031271893094944a4844718838c2),(769,p 0x6494a420c6)] ?_
  decide +kernel

theorem step363622 : Forces 13 101 14 [1,9,0,6,0,4,7,8,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step363623 : Forces 13 101 14 [1,9,13,6,0,4,7,8,12,0,2,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step363624 : Forces 13 101 14 [1,9,0,6,13,4,7,8,12,0,2,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step363625 : Forces 13 101 14 [1,9,0,6,0,4,7,8,12,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step279933 : Forces 13 101 13 [1,9,0,6,0,4,7,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step363622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363623⟩, True.intro⟩, step363624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363626 : Forces 13 101 14 [1,9,0,6,0,4,7,8,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step363627 : Forces 13 101 14 [1,9,13,6,0,4,7,8,0,12,2,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step363628 : Forces 13 101 14 [1,9,0,6,13,4,7,8,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step363629 : Forces 13 101 14 [1,9,0,6,0,4,7,8,13,12,2,3] [] Required := by
  refine priced 10000 [(345,p 0x2641483c518828c2),(1034,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step279934 : Forces 13 101 13 [1,9,0,6,0,4,7,8,0,12,2,3] [] Required := by
  refine splitGap ?_ step363626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363627⟩, True.intro⟩, step363628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191894 : Forces 13 101 12 [1,9,0,6,0,4,7,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step279930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279931⟩, True.intro⟩, step279932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279933⟩, step279934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120551 : Forces 13 101 11 [1,9,0,6,0,4,7,8,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step191894
  decide +kernel

theorem step65524 : Forces 13 101 10 [1,9,0,6,0,4,7,8,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120551
  decide +kernel

theorem step65525 : Forces 13 101 10 [1,0,9,6,0,4,7,8,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step65526 : Forces 13 101 10 [1,0,0,6,9,4,7,8,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step65527 : Forces 13 101 10 [1,0,0,6,0,4,7,8,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step65528 : Forces 13 101 10 [1,0,0,6,0,4,7,8,0,9,2,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step30930 : Forces 13 101 9 [1,0,0,6,0,4,7,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step65523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65524⟩, step65525⟩, True.intro⟩, step65526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65527⟩, step65528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30931 : Forces 13 101 9 [1,0,0,6,0,4,7,0,8,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step65529 : Forces 13 101 10 [1,0,0,6,0,4,7,0,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step65530 : Forces 13 101 10 [1,9,0,6,0,4,7,0,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step65531 : Forces 13 101 10 [1,0,9,6,0,4,7,0,0,8,2,3] [] Required := by
  refine priced 9999 [(217,p 0xcb2520e250622394818a3122082),(218,p 0xcb24a0e25061e394818a3122082),(869,p 0xca6420e21061e314814a3122082),(1087,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step65532 : Forces 13 101 10 [1,0,0,6,9,4,7,0,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step65533 : Forces 13 101 10 [1,0,0,6,0,4,7,9,0,8,2,3] [] Required := by
  refine priced 10005 [(556,p 0xc98940b49c4a4c4482906922082),(1111,p 0x4a522c529048a1082),(1111,p 0x12948529448a1082),(1111,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step65534 : Forces 13 101 10 [1,0,0,6,0,4,7,0,9,8,2,3] [] Required := by
  refine priced 10001 [(857,p 0x64941c420c3c72905922082),(572,p 0x4c941c420c3c62904922082),(285,p 0x421034629048a1082)] ?_
  decide +kernel

theorem step30932 : Forces 13 101 9 [1,0,0,6,0,4,7,0,0,8,2,3] [] Required := by
  refine splitGap ?_ step65529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65530⟩, step65531⟩, True.intro⟩, step65532⟩, True.intro⟩, True.intro⟩, step65533⟩, step65534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14116 : Forces 13 101 8 [1,0,0,6,0,4,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30927⟩, step30928⟩, True.intro⟩, step30929⟩, True.intro⟩, True.intro⟩, step30930⟩, step30931⟩, step30932⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
