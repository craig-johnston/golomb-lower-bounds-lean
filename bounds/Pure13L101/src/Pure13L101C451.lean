import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step113333 : Forces 13 101 11 [1,5,0,9,0,8,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step181014 : Forces 13 101 12 [1,5,10,9,0,8,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step181015 : Forces 13 101 12 [1,5,10,9,11,8,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step181016 : Forces 13 101 12 [1,5,10,9,0,8,11,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step268869 : Forces 13 101 13 [1,5,10,9,0,8,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step408528 : Forces 13 101 15 [1,5,10,9,12,8,0,2,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408529 : Forces 13 101 15 [1,5,10,9,12,8,14,2,11,0,4,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step408530 : Forces 13 101 15 [1,5,10,9,12,8,0,2,11,14,4,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step358292 : Forces 13 101 14 [1,5,10,9,12,8,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step408528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408529⟩, True.intro⟩, True.intro⟩, step408530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268870 : Forces 13 101 13 [1,5,10,9,12,8,0,2,11,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358292
  decide +kernel

theorem step268871 : Forces 13 101 13 [1,5,10,9,0,8,12,2,11,0,4,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step268872 : Forces 13 101 13 [1,5,10,9,0,8,0,2,11,12,4,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step181017 : Forces 13 101 12 [1,5,10,9,0,8,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step268869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268870⟩, True.intro⟩, step268871⟩, True.intro⟩, True.intro⟩, step268872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181018 : Forces 13 101 12 [1,5,10,9,0,8,0,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step113334 : Forces 13 101 11 [1,5,10,9,0,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181015⟩, True.intro⟩, step181016⟩, True.intro⟩, step181017⟩, step181018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181019 : Forces 13 101 12 [1,5,0,9,10,8,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268873 : Forces 13 101 13 [1,5,11,9,10,8,0,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step268874 : Forces 13 101 13 [1,5,11,9,10,8,12,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step268875 : Forces 13 101 13 [1,5,11,9,10,8,0,2,12,0,4,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c8),(2,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step268876 : Forces 13 101 13 [1,5,11,9,10,8,0,2,0,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step181020 : Forces 13 101 12 [1,5,11,9,10,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268874⟩, True.intro⟩, step268875⟩, step268876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181021 : Forces 13 101 12 [1,5,0,9,10,8,11,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step268877 : Forces 13 101 13 [1,5,0,9,10,8,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step268878 : Forces 13 101 13 [1,5,12,9,10,8,0,2,11,0,4,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step268879 : Forces 13 101 13 [1,5,0,9,10,8,12,2,11,0,4,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step268880 : Forces 13 101 13 [1,5,0,9,10,8,0,2,11,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step181022 : Forces 13 101 12 [1,5,0,9,10,8,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step268877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268879⟩, True.intro⟩, True.intro⟩, step268880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181023 : Forces 13 101 12 [1,5,0,9,10,8,0,2,0,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step113335 : Forces 13 101 11 [1,5,0,9,10,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181021⟩, True.intro⟩, step181022⟩, step181023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181024 : Forces 13 101 12 [1,5,0,9,0,8,10,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step181025 : Forces 13 101 12 [1,5,11,9,0,8,10,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step181026 : Forces 13 101 12 [1,5,0,9,11,8,10,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step408531 : Forces 13 101 15 [1,5,0,9,0,8,10,2,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step408532 : Forces 13 101 15 [1,5,14,9,0,8,10,2,11,0,4,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step408533 : Forces 13 101 15 [1,5,0,9,14,8,10,2,11,0,4,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step408534 : Forces 13 101 15 [1,5,0,9,0,8,10,2,11,14,4,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step358293 : Forces 13 101 14 [1,5,0,9,0,8,10,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step408531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408532⟩, True.intro⟩, step408533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268881 : Forces 13 101 13 [1,5,0,9,0,8,10,2,11,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358293
  decide +kernel

theorem step181027 : Forces 13 101 12 [1,5,0,9,0,8,10,2,11,0,4,3] [] Required := by
  refine advance 6 8 ?_ step268881
  decide +kernel

theorem step181028 : Forces 13 101 12 [1,5,0,9,0,8,10,2,0,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step113336 : Forces 13 101 11 [1,5,0,9,0,8,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181025⟩, True.intro⟩, step181026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181027⟩, step181028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181029 : Forces 13 101 12 [1,5,0,9,0,8,0,2,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step358294 : Forces 13 101 14 [1,5,11,9,0,8,0,2,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step408535 : Forces 13 101 15 [1,5,11,9,13,8,0,2,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408536 : Forces 13 101 15 [1,5,11,9,13,8,14,2,10,0,4,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step408537 : Forces 13 101 15 [1,5,11,9,13,8,0,2,10,14,4,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step358295 : Forces 13 101 14 [1,5,11,9,13,8,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step408535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408536⟩, True.intro⟩, True.intro⟩, step408537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358296 : Forces 13 101 14 [1,5,11,9,0,8,13,2,10,0,4,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step358297 : Forces 13 101 14 [1,5,11,9,0,8,0,2,10,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step268882 : Forces 13 101 13 [1,5,11,9,0,8,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step358294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358295⟩, True.intro⟩, step358296⟩, True.intro⟩, True.intro⟩, step358297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181030 : Forces 13 101 12 [1,5,11,9,0,8,0,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step268882
  decide +kernel

theorem step358298 : Forces 13 101 14 [1,5,0,9,11,8,0,2,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358299 : Forces 13 101 14 [1,5,13,9,11,8,0,2,10,0,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step408538 : Forces 13 101 15 [1,5,0,9,11,8,13,2,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408539 : Forces 13 101 15 [1,5,14,9,11,8,13,2,10,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step408540 : Forces 13 101 15 [1,5,0,9,11,8,13,2,10,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step358300 : Forces 13 101 14 [1,5,0,9,11,8,13,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step408538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358301 : Forces 13 101 14 [1,5,0,9,11,8,0,2,10,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step268883 : Forces 13 101 13 [1,5,0,9,11,8,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step358298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358300⟩, True.intro⟩, True.intro⟩, step358301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181031 : Forces 13 101 12 [1,5,0,9,11,8,0,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step268883
  decide +kernel

theorem step408541 : Forces 13 101 15 [1,5,0,9,0,8,11,2,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step408542 : Forces 13 101 15 [1,5,14,9,0,8,11,2,10,0,4,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step408543 : Forces 13 101 15 [1,5,0,9,14,8,11,2,10,0,4,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step408544 : Forces 13 101 15 [1,5,0,9,0,8,11,2,10,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step358302 : Forces 13 101 14 [1,5,0,9,0,8,11,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step408541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408542⟩, True.intro⟩, step408543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268884 : Forces 13 101 13 [1,5,0,9,0,8,11,2,10,0,4,3] [] Required := by
  refine advance 6 8 ?_ step358302
  decide +kernel

theorem step181032 : Forces 13 101 12 [1,5,0,9,0,8,11,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step268884
  decide +kernel

theorem step181033 : Forces 13 101 12 [1,5,0,9,0,8,0,2,10,11,4,3] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step113337 : Forces 13 101 11 [1,5,0,9,0,8,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step181029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181030⟩, True.intro⟩, step181031⟩, True.intro⟩, step181032⟩, True.intro⟩, True.intro⟩, step181033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181034 : Forces 13 101 12 [1,5,0,9,0,8,0,2,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step181035 : Forces 13 101 12 [1,5,11,9,0,8,0,2,0,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step268885 : Forces 13 101 13 [1,5,0,9,11,8,0,2,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268886 : Forces 13 101 13 [1,5,12,9,11,8,0,2,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step268887 : Forces 13 101 13 [1,5,0,9,11,8,12,2,0,10,4,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step268888 : Forces 13 101 13 [1,5,0,9,11,8,0,2,12,10,4,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step181036 : Forces 13 101 12 [1,5,0,9,11,8,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step268885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268887⟩, True.intro⟩, step268888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268889 : Forces 13 101 13 [1,5,0,9,0,8,11,2,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step268890 : Forces 13 101 13 [1,5,12,9,0,8,11,2,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step268891 : Forces 13 101 13 [1,5,0,9,12,8,11,2,0,10,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step268892 : Forces 13 101 13 [1,5,0,9,0,8,11,2,12,10,4,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step181037 : Forces 13 101 12 [1,5,0,9,0,8,11,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step268889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268890⟩, True.intro⟩, step268891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181038 : Forces 13 101 12 [1,5,0,9,0,8,0,2,11,10,4,3] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step113338 : Forces 13 101 11 [1,5,0,9,0,8,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step181034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181035⟩, True.intro⟩, step181036⟩, True.intro⟩, step181037⟩, True.intro⟩, step181038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60730 : Forces 13 101 10 [1,5,0,9,0,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113334⟩, True.intro⟩, step113335⟩, True.intro⟩, step113336⟩, True.intro⟩, step113337⟩, step113338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113339 : Forces 13 101 11 [1,5,0,0,9,8,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step181039 : Forces 13 101 12 [1,5,10,0,9,8,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step268893 : Forces 13 101 13 [1,5,10,11,9,8,0,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step268894 : Forces 13 101 13 [1,5,10,11,9,8,12,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step268895 : Forces 13 101 13 [1,5,10,11,9,8,0,2,12,0,4,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step268896 : Forces 13 101 13 [1,5,10,11,9,8,0,2,0,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step181040 : Forces 13 101 12 [1,5,10,11,9,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268894⟩, True.intro⟩, step268895⟩, step268896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268897 : Forces 13 101 13 [1,5,10,0,9,8,11,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step268898 : Forces 13 101 13 [1,5,10,12,9,8,11,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step268899 : Forces 13 101 13 [1,5,10,0,9,8,11,2,12,0,4,3] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step268900 : Forces 13 101 13 [1,5,10,0,9,8,11,2,0,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step181041 : Forces 13 101 12 [1,5,10,0,9,8,11,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268899⟩, step268900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268901 : Forces 13 101 13 [1,5,10,0,9,8,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step408545 : Forces 13 101 15 [1,5,10,12,9,8,0,2,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408546 : Forces 13 101 15 [1,5,10,12,9,8,14,2,11,0,4,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step408547 : Forces 13 101 15 [1,5,10,12,9,8,0,2,11,14,4,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step358303 : Forces 13 101 14 [1,5,10,12,9,8,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step408545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408546⟩, True.intro⟩, True.intro⟩, step408547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268902 : Forces 13 101 13 [1,5,10,12,9,8,0,2,11,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358303
  decide +kernel

theorem step268903 : Forces 13 101 13 [1,5,10,0,9,8,12,2,11,0,4,3] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step268904 : Forces 13 101 13 [1,5,10,0,9,8,0,2,11,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step181042 : Forces 13 101 12 [1,5,10,0,9,8,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step268901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268902⟩, True.intro⟩, True.intro⟩, step268903⟩, True.intro⟩, True.intro⟩, step268904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181043 : Forces 13 101 12 [1,5,10,0,9,8,0,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step113340 : Forces 13 101 11 [1,5,10,0,9,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181040⟩, True.intro⟩, True.intro⟩, step181041⟩, True.intro⟩, step181042⟩, step181043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181044 : Forces 13 101 12 [1,5,0,10,9,8,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step181045 : Forces 13 101 12 [1,5,11,10,9,8,0,2,0,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step181046 : Forces 13 101 12 [1,5,0,10,9,8,11,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step268905 : Forces 13 101 13 [1,5,0,10,9,8,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step268906 : Forces 13 101 13 [1,5,12,10,9,8,0,2,11,0,4,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step268907 : Forces 13 101 13 [1,5,0,10,9,8,12,2,11,0,4,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step268908 : Forces 13 101 13 [1,5,0,10,9,8,0,2,11,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step181047 : Forces 13 101 12 [1,5,0,10,9,8,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step268905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268907⟩, True.intro⟩, True.intro⟩, step268908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268909 : Forces 13 101 13 [1,5,0,10,9,8,0,2,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268910 : Forces 13 101 13 [1,5,12,10,9,8,0,2,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step358304 : Forces 13 101 14 [1,5,0,10,9,8,12,2,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step358305 : Forces 13 101 14 [1,5,13,10,9,8,12,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step358306 : Forces 13 101 14 [1,5,0,10,9,8,12,2,13,11,4,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268911 : Forces 13 101 13 [1,5,0,10,9,8,12,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step358304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268912 : Forces 13 101 13 [1,5,0,10,9,8,0,2,12,11,4,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step181048 : Forces 13 101 12 [1,5,0,10,9,8,0,2,0,11,4,3] [] Required := by
  refine splitGap ?_ step268909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268911⟩, True.intro⟩, step268912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113341 : Forces 13 101 11 [1,5,0,10,9,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181046⟩, True.intro⟩, step181047⟩, step181048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181049 : Forces 13 101 12 [1,5,0,0,9,8,10,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step181050 : Forces 13 101 12 [1,5,11,0,9,8,10,2,0,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step181051 : Forces 13 101 12 [1,5,0,11,9,8,10,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step408548 : Forces 13 101 15 [1,5,0,0,9,8,10,2,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step408549 : Forces 13 101 15 [1,5,14,0,9,8,10,2,11,0,4,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step408550 : Forces 13 101 15 [1,5,0,14,9,8,10,2,11,0,4,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step408551 : Forces 13 101 15 [1,5,0,0,9,8,10,2,11,14,4,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step358307 : Forces 13 101 14 [1,5,0,0,9,8,10,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step408548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408549⟩, step408550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268913 : Forces 13 101 13 [1,5,0,0,9,8,10,2,11,0,4,3] [] Required := by
  refine advance 7 9 ?_ step358307
  decide +kernel

theorem step181052 : Forces 13 101 12 [1,5,0,0,9,8,10,2,11,0,4,3] [] Required := by
  refine advance 6 8 ?_ step268913
  decide +kernel

theorem step181053 : Forces 13 101 12 [1,5,0,0,9,8,10,2,0,11,4,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step113342 : Forces 13 101 11 [1,5,0,0,9,8,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181050⟩, step181051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181052⟩, step181053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181054 : Forces 13 101 12 [1,5,0,0,9,8,0,2,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step181055 : Forces 13 101 12 [1,5,11,0,9,8,0,2,10,0,4,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step358308 : Forces 13 101 14 [1,5,0,11,9,8,0,2,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step408552 : Forces 13 101 15 [1,5,13,11,9,8,0,2,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408553 : Forces 13 101 15 [1,5,13,11,9,8,14,2,10,0,4,3] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step408554 : Forces 13 101 15 [1,5,13,11,9,8,0,2,10,14,4,3] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step358309 : Forces 13 101 14 [1,5,13,11,9,8,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step408552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408553⟩, True.intro⟩, True.intro⟩, step408554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358310 : Forces 13 101 14 [1,5,0,11,9,8,13,2,10,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step358311 : Forces 13 101 14 [1,5,0,11,9,8,0,2,10,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step268914 : Forces 13 101 13 [1,5,0,11,9,8,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step358308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358310⟩, True.intro⟩, True.intro⟩, step358311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181056 : Forces 13 101 12 [1,5,0,11,9,8,0,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step268914
  decide +kernel

theorem step408555 : Forces 13 101 15 [1,5,0,0,9,8,11,2,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step408556 : Forces 13 101 15 [1,5,14,0,9,8,11,2,10,0,4,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step408557 : Forces 13 101 15 [1,5,0,14,9,8,11,2,10,0,4,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step408558 : Forces 13 101 15 [1,5,0,0,9,8,11,2,10,14,4,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step358312 : Forces 13 101 14 [1,5,0,0,9,8,11,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step408555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408556⟩, step408557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268915 : Forces 13 101 13 [1,5,0,0,9,8,11,2,10,0,4,3] [] Required := by
  refine advance 6 8 ?_ step358312
  decide +kernel

theorem step181057 : Forces 13 101 12 [1,5,0,0,9,8,11,2,10,0,4,3] [] Required := by
  refine advance 7 9 ?_ step268915
  decide +kernel

theorem step181058 : Forces 13 101 12 [1,5,0,0,9,8,0,2,10,11,4,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step113343 : Forces 13 101 11 [1,5,0,0,9,8,0,2,10,0,4,3] [] Required := by
  refine splitGap ?_ step181054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181055⟩, step181056⟩, True.intro⟩, True.intro⟩, step181057⟩, True.intro⟩, True.intro⟩, step181058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113344 : Forces 13 101 11 [1,5,0,0,9,8,0,2,0,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step60731 : Forces 13 101 10 [1,5,0,0,9,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113340⟩, step113341⟩, True.intro⟩, True.intro⟩, step113342⟩, True.intro⟩, step113343⟩, step113344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113345 : Forces 13 101 11 [1,5,0,0,0,8,9,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step113346 : Forces 13 101 11 [1,5,10,0,0,8,9,2,0,0,4,3] [] Required := by
  refine priced 11 [(1,p 0xca64a5025271a58841842082102),(2,p 0x65325281a2908),(2,p 0x5532528162108)] ?_
  decide +kernel

theorem step268916 : Forces 13 101 13 [1,5,0,10,0,8,9,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step268917 : Forces 13 101 13 [1,5,12,10,0,8,9,2,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step358313 : Forces 13 101 14 [1,5,0,10,12,8,9,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step358314 : Forces 13 101 14 [1,5,13,10,12,8,9,2,0,0,4,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step408559 : Forces 13 101 15 [1,5,0,10,12,8,9,2,13,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408560 : Forces 13 101 15 [1,5,14,10,12,8,9,2,13,0,4,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step408561 : Forces 13 101 15 [1,5,0,10,12,8,9,2,13,14,4,3] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step358315 : Forces 13 101 14 [1,5,0,10,12,8,9,2,13,0,4,3] [] Required := by
  refine splitGap ?_ step408559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358316 : Forces 13 101 14 [1,5,0,10,12,8,9,2,0,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step268918 : Forces 13 101 13 [1,5,0,10,12,8,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358315⟩, step358316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358317 : Forces 13 101 14 [1,5,0,10,0,8,9,2,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step358318 : Forces 13 101 14 [1,5,13,10,0,8,9,2,12,0,4,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step358319 : Forces 13 101 14 [1,5,0,10,13,8,9,2,12,0,4,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step358320 : Forces 13 101 14 [1,5,0,10,0,8,9,2,12,13,4,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step268919 : Forces 13 101 13 [1,5,0,10,0,8,9,2,12,0,4,3] [] Required := by
  refine splitGap ?_ step358317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358318⟩, True.intro⟩, step358319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268920 : Forces 13 101 13 [1,5,0,10,0,8,9,2,0,12,4,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step181059 : Forces 13 101 12 [1,5,0,10,0,8,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268917⟩, True.intro⟩, step268918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268919⟩, step268920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113347 : Forces 13 101 11 [1,5,0,10,0,8,9,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step181059
  decide +kernel

theorem step268921 : Forces 13 101 13 [1,5,0,0,10,8,9,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step268922 : Forces 13 101 13 [1,5,12,0,10,8,9,2,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step358321 : Forces 13 101 14 [1,5,0,12,10,8,9,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step358322 : Forces 13 101 14 [1,5,13,12,10,8,9,2,0,0,4,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step408562 : Forces 13 101 15 [1,5,0,12,10,8,9,2,13,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408563 : Forces 13 101 15 [1,5,14,12,10,8,9,2,13,0,4,3] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step408564 : Forces 13 101 15 [1,5,0,12,10,8,9,2,13,14,4,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step358323 : Forces 13 101 14 [1,5,0,12,10,8,9,2,13,0,4,3] [] Required := by
  refine splitGap ?_ step408562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358324 : Forces 13 101 14 [1,5,0,12,10,8,9,2,0,13,4,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step268923 : Forces 13 101 13 [1,5,0,12,10,8,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358323⟩, step358324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358325 : Forces 13 101 14 [1,5,0,0,10,8,9,2,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step358326 : Forces 13 101 14 [1,5,13,0,10,8,9,2,12,0,4,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step358327 : Forces 13 101 14 [1,5,0,13,10,8,9,2,12,0,4,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step358328 : Forces 13 101 14 [1,5,0,0,10,8,9,2,12,13,4,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step268924 : Forces 13 101 13 [1,5,0,0,10,8,9,2,12,0,4,3] [] Required := by
  refine splitGap ?_ step358325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358326⟩, step358327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268925 : Forces 13 101 13 [1,5,0,0,10,8,9,2,0,12,4,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step181060 : Forces 13 101 12 [1,5,0,0,10,8,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step268921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268922⟩, step268923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268924⟩, step268925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113348 : Forces 13 101 11 [1,5,0,0,10,8,9,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step181060
  decide +kernel

theorem step113349 : Forces 13 101 11 [1,5,0,0,0,8,9,2,10,0,4,3] [] Required := by
  refine priced 9998 [(526,p 0x19314918a40c51c528c4d134518828c2),(351,p 0x64c524629044d24418820c2),(1053,p 0x1648e18c4),(526,p 0x1218c6)] ?_
  decide +kernel

theorem step113350 : Forces 13 101 11 [1,5,0,0,0,8,9,2,0,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step60732 : Forces 13 101 10 [1,5,0,0,0,8,9,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113346⟩, step113347⟩, step113348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113349⟩, step113350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113351 : Forces 13 101 11 [1,5,0,0,0,8,0,2,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step268926 : Forces 13 101 13 [1,5,10,0,0,8,0,2,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step358329 : Forces 13 101 14 [1,5,10,12,0,8,0,2,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step408565 : Forces 13 101 15 [1,5,10,12,13,8,0,2,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408566 : Forces 13 101 15 [1,5,10,12,13,8,14,2,9,0,4,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step408567 : Forces 13 101 15 [1,5,10,12,13,8,0,2,9,14,4,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step358330 : Forces 13 101 14 [1,5,10,12,13,8,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step408565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408566⟩, True.intro⟩, True.intro⟩, step408567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358331 : Forces 13 101 14 [1,5,10,12,0,8,13,2,9,0,4,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step358332 : Forces 13 101 14 [1,5,10,12,0,8,0,2,9,13,4,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step268927 : Forces 13 101 13 [1,5,10,12,0,8,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step358329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358330⟩, True.intro⟩, step358331⟩, True.intro⟩, True.intro⟩, step358332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358333 : Forces 13 101 14 [1,5,10,0,12,8,0,2,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step408568 : Forces 13 101 15 [1,5,10,13,12,8,0,2,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408569 : Forces 13 101 15 [1,5,10,13,12,8,14,2,9,0,4,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step408570 : Forces 13 101 15 [1,5,10,13,12,8,0,2,9,14,4,3] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step358334 : Forces 13 101 14 [1,5,10,13,12,8,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step408568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408569⟩, True.intro⟩, True.intro⟩, step408570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358335 : Forces 13 101 14 [1,5,10,0,12,8,13,2,9,0,4,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step358336 : Forces 13 101 14 [1,5,10,0,12,8,0,2,9,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step268928 : Forces 13 101 13 [1,5,10,0,12,8,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step358333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358334⟩, True.intro⟩, True.intro⟩, step358335⟩, True.intro⟩, True.intro⟩, step358336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268929 : Forces 13 101 13 [1,5,10,0,0,8,12,2,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x64c524629029472268841842082102),(4,p 0x162108)] ?_
  decide +kernel

theorem step268930 : Forces 13 101 13 [1,5,10,0,0,8,0,2,9,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step181061 : Forces 13 101 12 [1,5,10,0,0,8,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step268926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268927⟩, step268928⟩, True.intro⟩, step268929⟩, True.intro⟩, True.intro⟩, step268930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113352 : Forces 13 101 11 [1,5,10,0,0,8,0,2,9,0,4,3] [] Required := by
  refine advance 7 9 ?_ step181061
  decide +kernel

theorem step268931 : Forces 13 101 13 [1,5,0,10,0,8,0,2,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step358337 : Forces 13 101 14 [1,5,12,10,0,8,0,2,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step408571 : Forces 13 101 15 [1,5,12,10,13,8,0,2,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408572 : Forces 13 101 15 [1,5,12,10,13,8,14,2,9,0,4,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step408573 : Forces 13 101 15 [1,5,12,10,13,8,0,2,9,14,4,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step358338 : Forces 13 101 14 [1,5,12,10,13,8,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step408571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408572⟩, True.intro⟩, True.intro⟩, step408573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408574 : Forces 13 101 15 [1,5,12,10,0,8,13,2,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step408575 : Forces 13 101 15 [1,5,12,10,14,8,13,2,9,0,4,3] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step408576 : Forces 13 101 15 [1,5,12,10,0,8,13,2,9,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step358339 : Forces 13 101 14 [1,5,12,10,0,8,13,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step408574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358340 : Forces 13 101 14 [1,5,12,10,0,8,0,2,9,13,4,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step268932 : Forces 13 101 13 [1,5,12,10,0,8,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step358337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358338⟩, True.intro⟩, step358339⟩, True.intro⟩, True.intro⟩, step358340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358341 : Forces 13 101 14 [1,5,0,10,12,8,0,2,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step408577 : Forces 13 101 15 [1,5,13,10,12,8,0,2,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step408578 : Forces 13 101 15 [1,5,13,10,12,8,14,2,9,0,4,3] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step408579 : Forces 13 101 15 [1,5,13,10,12,8,0,2,9,14,4,3] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step358342 : Forces 13 101 14 [1,5,13,10,12,8,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step408577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408578⟩, True.intro⟩, True.intro⟩, step408579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408580 : Forces 13 101 15 [1,5,0,10,12,8,13,2,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408581 : Forces 13 101 15 [1,5,14,10,12,8,13,2,9,0,4,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step408582 : Forces 13 101 15 [1,5,0,10,12,8,13,2,9,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step358343 : Forces 13 101 14 [1,5,0,10,12,8,13,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step408580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358344 : Forces 13 101 14 [1,5,0,10,12,8,0,2,9,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step268933 : Forces 13 101 13 [1,5,0,10,12,8,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step358341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358343⟩, True.intro⟩, True.intro⟩, step358344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268934 : Forces 13 101 13 [1,5,0,10,0,8,12,2,9,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482231482c418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step268935 : Forces 13 101 13 [1,5,0,10,0,8,0,2,9,12,4,3] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step181062 : Forces 13 101 12 [1,5,0,10,0,8,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step268931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268932⟩, True.intro⟩, step268933⟩, True.intro⟩, step268934⟩, True.intro⟩, True.intro⟩, step268935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113353 : Forces 13 101 11 [1,5,0,10,0,8,0,2,9,0,4,3] [] Required := by
  refine advance 7 9 ?_ step181062
  decide +kernel

theorem step268936 : Forces 13 101 13 [1,5,0,0,10,8,0,2,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step268937 : Forces 13 101 13 [1,5,12,0,10,8,0,2,9,0,4,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step358345 : Forces 13 101 14 [1,5,0,12,10,8,0,2,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358346 : Forces 13 101 14 [1,5,13,12,10,8,0,2,9,0,4,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step408583 : Forces 13 101 15 [1,5,0,12,10,8,13,2,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408584 : Forces 13 101 15 [1,5,14,12,10,8,13,2,9,0,4,3] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step408585 : Forces 13 101 15 [1,5,0,12,10,8,13,2,9,14,4,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step358347 : Forces 13 101 14 [1,5,0,12,10,8,13,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step408583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358348 : Forces 13 101 14 [1,5,0,12,10,8,0,2,9,13,4,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step268938 : Forces 13 101 13 [1,5,0,12,10,8,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step358345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358347⟩, True.intro⟩, True.intro⟩, step358348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268939 : Forces 13 101 13 [1,5,0,0,10,8,12,2,9,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a40d2c418820c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step268940 : Forces 13 101 13 [1,5,0,0,10,8,0,2,9,12,4,3] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step181063 : Forces 13 101 12 [1,5,0,0,10,8,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step268936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268937⟩, step268938⟩, True.intro⟩, True.intro⟩, step268939⟩, True.intro⟩, True.intro⟩, step268940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113354 : Forces 13 101 11 [1,5,0,0,10,8,0,2,9,0,4,3] [] Required := by
  refine advance 7 9 ?_ step181063
  decide +kernel

theorem step113355 : Forces 13 101 11 [1,5,0,0,0,8,10,2,9,0,4,3] [] Required := by
  refine priced 9998 [(526,p 0x19314918a40c51c528c4d134518828c2),(351,p 0x64c524629044d24418820c2),(1053,p 0x1648e18c4),(526,p 0x1218c6)] ?_
  decide +kernel

theorem step113356 : Forces 13 101 11 [1,5,0,0,0,8,0,2,9,10,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60733 : Forces 13 101 10 [1,5,0,0,0,8,0,2,9,0,4,3] [] Required := by
  refine splitGap ?_ step113351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113352⟩, step113353⟩, step113354⟩, True.intro⟩, step113355⟩, True.intro⟩, True.intro⟩, step113356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113357 : Forces 13 101 11 [1,5,0,0,0,8,0,2,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step113358 : Forces 13 101 11 [1,5,10,0,0,8,0,2,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step181064 : Forces 13 101 12 [1,5,0,10,0,8,0,2,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step181065 : Forces 13 101 12 [1,5,11,10,0,8,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step268941 : Forces 13 101 13 [1,5,0,10,11,8,0,2,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step408586 : Forces 13 101 15 [1,5,12,10,11,8,0,2,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step408587 : Forces 13 101 15 [1,5,12,10,11,8,14,2,0,9,4,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step408588 : Forces 13 101 15 [1,5,12,10,11,8,0,2,14,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step358349 : Forces 13 101 14 [1,5,12,10,11,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step408586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408587⟩, True.intro⟩, step408588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268942 : Forces 13 101 13 [1,5,12,10,11,8,0,2,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step358349
  decide +kernel

theorem step434080 : Forces 13 101 16 [1,5,0,10,11,8,12,2,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434081 : Forces 13 101 16 [1,5,15,10,11,8,12,2,0,9,4,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step434082 : Forces 13 101 16 [1,5,0,10,11,8,12,2,15,9,4,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step408589 : Forces 13 101 15 [1,5,0,10,11,8,12,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step434080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358350 : Forces 13 101 14 [1,5,0,10,11,8,12,2,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step408589
  decide +kernel

theorem step268943 : Forces 13 101 13 [1,5,0,10,11,8,12,2,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step358350
  decide +kernel

theorem step268944 : Forces 13 101 13 [1,5,0,10,11,8,0,2,12,9,4,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step181066 : Forces 13 101 12 [1,5,0,10,11,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step268941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268943⟩, True.intro⟩, step268944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181067 : Forces 13 101 12 [1,5,0,10,0,8,11,2,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step181068 : Forces 13 101 12 [1,5,0,10,0,8,0,2,11,9,4,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step113359 : Forces 13 101 11 [1,5,0,10,0,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step181064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181065⟩, True.intro⟩, step181066⟩, True.intro⟩, step181067⟩, True.intro⟩, step181068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181069 : Forces 13 101 12 [1,5,0,0,10,8,0,2,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step181070 : Forces 13 101 12 [1,5,11,0,10,8,0,2,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step268945 : Forces 13 101 13 [1,5,0,11,10,8,0,2,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268946 : Forces 13 101 13 [1,5,12,11,10,8,0,2,0,9,4,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step434083 : Forces 13 101 16 [1,5,0,11,10,8,12,2,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434084 : Forces 13 101 16 [1,5,15,11,10,8,12,2,0,9,4,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step434085 : Forces 13 101 16 [1,5,0,11,10,8,12,2,15,9,4,3] [] Required := by
  refine collision 4 7 7 11 30 ?_
  decide +kernel

theorem step408590 : Forces 13 101 15 [1,5,0,11,10,8,12,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step434083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358351 : Forces 13 101 14 [1,5,0,11,10,8,12,2,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step408590
  decide +kernel

theorem step268947 : Forces 13 101 13 [1,5,0,11,10,8,12,2,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step358351
  decide +kernel

theorem step268948 : Forces 13 101 13 [1,5,0,11,10,8,0,2,12,9,4,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step181071 : Forces 13 101 12 [1,5,0,11,10,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step268945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268947⟩, True.intro⟩, step268948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181072 : Forces 13 101 12 [1,5,0,0,10,8,11,2,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step181073 : Forces 13 101 12 [1,5,0,0,10,8,0,2,11,9,4,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step113360 : Forces 13 101 11 [1,5,0,0,10,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step181069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181070⟩, step181071⟩, True.intro⟩, True.intro⟩, step181072⟩, True.intro⟩, step181073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181074 : Forces 13 101 12 [1,5,0,0,0,8,10,2,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step181075 : Forces 13 101 12 [1,5,11,0,0,8,10,2,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step408591 : Forces 13 101 15 [1,5,0,11,0,8,10,2,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step408592 : Forces 13 101 15 [1,5,14,11,0,8,10,2,0,9,4,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step434086 : Forces 13 101 16 [1,5,0,11,14,8,10,2,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434087 : Forces 13 101 16 [1,5,15,11,14,8,10,2,0,9,4,3] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step434088 : Forces 13 101 16 [1,5,0,11,14,8,10,2,15,9,4,3] [] Required := by
  refine collision 3 6 7 12 33 ?_
  decide +kernel

theorem step408593 : Forces 13 101 15 [1,5,0,11,14,8,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step434086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408594 : Forces 13 101 15 [1,5,0,11,0,8,10,2,14,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step358352 : Forces 13 101 14 [1,5,0,11,0,8,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step408591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408592⟩, True.intro⟩, step408593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268949 : Forces 13 101 13 [1,5,0,11,0,8,10,2,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step358352
  decide +kernel

theorem step181076 : Forces 13 101 12 [1,5,0,11,0,8,10,2,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step268949
  decide +kernel

theorem step181077 : Forces 13 101 12 [1,5,0,0,11,8,10,2,0,9,4,3] [] Required := by
  refine priced 25 [(1,p 0x64c4a0624e292612929134518828c2),(5,p 0x992940b1c318818c2),(3,p 0x2108)] ?_
  decide +kernel

theorem step181078 : Forces 13 101 12 [1,5,0,0,0,8,10,2,11,9,4,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step113361 : Forces 13 101 11 [1,5,0,0,0,8,10,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step181074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181075⟩, step181076⟩, step181077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113362 : Forces 13 101 11 [1,5,0,0,0,8,0,2,10,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step60734 : Forces 13 101 10 [1,5,0,0,0,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step113357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113358⟩, step113359⟩, step113360⟩, True.intro⟩, step113361⟩, True.intro⟩, step113362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
