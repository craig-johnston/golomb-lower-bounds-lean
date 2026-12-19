import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32302 : Forces 13 101 9 [1,3,0,0,0,5,6,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step32303 : Forces 13 101 9 [1,3,8,0,0,5,6,0,7,0,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step68843 : Forces 13 101 10 [1,3,0,8,0,5,6,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step68844 : Forces 13 101 10 [1,3,9,8,0,5,6,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x6593149264a0e21061e3148),(1,p 0x6592949264a0e21061e3148)] ?_
  decide +kernel

theorem step68845 : Forces 13 101 10 [1,3,0,8,9,5,6,0,7,0,0,2] [] Required := by
  refine priced 10006 [(541,p 0x32c98a4992d071483094144a083c718838c2),(270,p 0xcb262924c941c420c2c418820c2),(1892,p 0x2e5294)] ?_
  decide +kernel

theorem step68846 : Forces 13 101 10 [1,3,0,8,0,5,6,9,7,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step68847 : Forces 13 101 10 [1,3,0,8,0,5,6,0,7,9,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a4a0e25061e394824418820c2),(834,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step68848 : Forces 13 101 10 [1,3,0,8,0,5,6,0,7,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32304 : Forces 13 101 9 [1,3,0,8,0,5,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step68843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68844⟩, True.intro⟩, step68845⟩, True.intro⟩, True.intro⟩, step68846⟩, True.intro⟩, step68847⟩, step68848⟩, True.intro⟩
  decide +kernel

theorem step68849 : Forces 13 101 10 [1,3,0,0,8,5,6,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step68850 : Forces 13 101 10 [1,3,9,0,8,5,6,0,7,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step68851 : Forces 13 101 10 [1,3,0,9,8,5,6,0,7,0,0,2] [] Required := by
  refine priced 10006 [(541,p 0x32c98a4992d071483094144a083c718838c2),(270,p 0xcb262924c941c420c2c418820c2),(1892,p 0x2e5294)] ?_
  decide +kernel

theorem step68852 : Forces 13 101 10 [1,3,0,0,8,5,6,9,7,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step125642 : Forces 13 101 11 [1,3,0,0,8,5,6,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step125643 : Forces 13 101 11 [1,3,10,0,8,5,6,0,7,9,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step125644 : Forces 13 101 11 [1,3,0,10,8,5,6,0,7,9,0,2] [] Required := by
  refine priced 10000 [(556,p 0x19316a18b499290714830941442083c618830c2),(277,p 0xc98b50c5a4a928389418420a34518828c2),(3889,p 0x5ad6)] ?_
  decide +kernel

theorem step125645 : Forces 13 101 11 [1,3,0,0,8,5,6,10,7,9,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step125646 : Forces 13 101 11 [1,3,0,0,8,5,6,0,7,9,10,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step68853 : Forces 13 101 10 [1,3,0,0,8,5,6,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step125642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125643⟩, step125644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125645⟩, True.intro⟩, True.intro⟩, step125646⟩, True.intro⟩
  decide +kernel

theorem step68854 : Forces 13 101 10 [1,3,0,0,8,5,6,0,7,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32305 : Forces 13 101 9 [1,3,0,0,8,5,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step68849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68850⟩, step68851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68852⟩, True.intro⟩, step68853⟩, step68854⟩, True.intro⟩
  decide +kernel

theorem step32306 : Forces 13 101 9 [1,3,0,0,0,5,6,8,7,0,0,2] [] Required := by
  refine priced 10006 [(189,p 0x659314918a40c51c628c4d344718838c2),(786,p 0x32c98a48a520528e44d24418820c2),(63,p 0xcb252923cb24418820c2),(629,p 0x3252943491c318818c2),(754,p 0xc5ac2108)] ?_
  decide +kernel

theorem step68855 : Forces 13 101 10 [1,3,0,0,0,5,6,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step125647 : Forces 13 101 11 [1,3,9,0,0,5,6,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step125648 : Forces 13 101 11 [1,3,9,10,0,5,6,0,7,8,0,2] [] Required := by
  refine priced 10003 [(278,p 0x19316a18b49529071483111ca40c51852882942),(92,p 0x3262d431692a520e25061e3148),(1297,p 0x3262d43169264a0e21061e3148)] ?_
  decide +kernel

theorem step125649 : Forces 13 101 11 [1,3,9,0,10,5,6,0,7,8,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step125650 : Forces 13 101 11 [1,3,9,0,0,5,6,10,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step125651 : Forces 13 101 11 [1,3,9,0,0,5,6,0,7,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step68856 : Forces 13 101 10 [1,3,9,0,0,5,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step125647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125648⟩, step125649⟩, True.intro⟩, True.intro⟩, step125650⟩, True.intro⟩, True.intro⟩, step125651⟩, True.intro⟩
  decide +kernel

theorem step68857 : Forces 13 101 10 [1,3,0,9,0,5,6,0,7,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step125652 : Forces 13 101 11 [1,3,0,0,9,5,6,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step125653 : Forces 13 101 11 [1,3,10,0,9,5,6,0,7,8,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step289687 : Forces 13 101 13 [1,3,0,10,9,5,6,0,7,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step289688 : Forces 13 101 13 [1,3,12,10,9,5,6,0,7,8,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step289689 : Forces 13 101 13 [1,3,0,10,9,5,6,12,7,8,0,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step289690 : Forces 13 101 13 [1,3,0,10,9,5,6,0,7,8,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step199666 : Forces 13 101 12 [1,3,0,10,9,5,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step289687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289689⟩, True.intro⟩, True.intro⟩, step289690⟩, True.intro⟩
  decide +kernel

theorem step125654 : Forces 13 101 11 [1,3,0,10,9,5,6,0,7,8,0,2] [] Required := by
  refine advance 5 7 ?_ step199666
  decide +kernel

theorem step125655 : Forces 13 101 11 [1,3,0,0,9,5,6,10,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step125656 : Forces 13 101 11 [1,3,0,0,9,5,6,0,7,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step68858 : Forces 13 101 10 [1,3,0,0,9,5,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step125652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125653⟩, step125654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125655⟩, True.intro⟩, True.intro⟩, step125656⟩, True.intro⟩
  decide +kernel

theorem step68859 : Forces 13 101 10 [1,3,0,0,0,5,6,9,7,8,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step68860 : Forces 13 101 10 [1,3,0,0,0,5,6,0,7,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32307 : Forces 13 101 9 [1,3,0,0,0,5,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step68855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68856⟩, step68857⟩, step68858⟩, True.intro⟩, True.intro⟩, step68859⟩, True.intro⟩, True.intro⟩, step68860⟩, True.intro⟩
  decide +kernel

theorem step68861 : Forces 13 101 10 [1,3,0,0,0,5,6,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step68862 : Forces 13 101 10 [1,3,9,0,0,5,6,0,7,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step289691 : Forces 13 101 13 [1,3,0,9,0,5,6,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step369203 : Forces 13 101 14 [1,3,12,9,0,5,6,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step369204 : Forces 13 101 14 [1,3,12,9,13,5,6,0,7,0,8,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step369205 : Forces 13 101 14 [1,3,12,9,0,5,6,13,7,0,8,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step369206 : Forces 13 101 14 [1,3,12,9,0,5,6,0,7,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step289692 : Forces 13 101 13 [1,3,12,9,0,5,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step369203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369204⟩, True.intro⟩, True.intro⟩, step369205⟩, True.intro⟩, step369206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369207 : Forces 13 101 14 [1,3,0,9,12,5,6,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step369208 : Forces 13 101 14 [1,3,13,9,12,5,6,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step369209 : Forces 13 101 14 [1,3,0,9,12,5,6,13,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step369210 : Forces 13 101 14 [1,3,0,9,12,5,6,0,7,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step289693 : Forces 13 101 13 [1,3,0,9,12,5,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step369207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369209⟩, True.intro⟩, step369210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369211 : Forces 13 101 14 [1,3,0,9,0,5,6,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369212 : Forces 13 101 14 [1,3,13,9,0,5,6,12,7,0,8,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step369213 : Forces 13 101 14 [1,3,0,9,13,5,6,12,7,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step369214 : Forces 13 101 14 [1,3,0,9,0,5,6,12,7,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step289694 : Forces 13 101 13 [1,3,0,9,0,5,6,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step369211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369212⟩, True.intro⟩, step369213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369215 : Forces 13 101 14 [1,3,0,9,0,5,6,0,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369216 : Forces 13 101 14 [1,3,13,9,0,5,6,0,7,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step369217 : Forces 13 101 14 [1,3,0,9,13,5,6,0,7,12,8,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step369218 : Forces 13 101 14 [1,3,0,9,0,5,6,13,7,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step289695 : Forces 13 101 13 [1,3,0,9,0,5,6,0,7,12,8,2] [] Required := by
  refine splitGap ?_ step369215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369216⟩, True.intro⟩, step369217⟩, True.intro⟩, True.intro⟩, step369218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199667 : Forces 13 101 12 [1,3,0,9,0,5,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step289691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289692⟩, True.intro⟩, step289693⟩, True.intro⟩, True.intro⟩, step289694⟩, True.intro⟩, step289695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125657 : Forces 13 101 11 [1,3,0,9,0,5,6,0,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step199667
  decide +kernel

theorem step68863 : Forces 13 101 10 [1,3,0,9,0,5,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125657
  decide +kernel

theorem step289696 : Forces 13 101 13 [1,3,0,0,9,5,6,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step289697 : Forces 13 101 13 [1,3,12,0,9,5,6,0,7,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step369219 : Forces 13 101 14 [1,3,0,12,9,5,6,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step436449 : Forces 13 101 16 [1,3,13,12,9,5,6,0,7,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step436450 : Forces 13 101 16 [1,3,13,12,9,5,6,15,7,0,8,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step436451 : Forces 13 101 16 [1,3,13,12,9,5,6,0,7,15,8,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step414245 : Forces 13 101 15 [1,3,13,12,9,5,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step436449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436450⟩, True.intro⟩, step436451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369220 : Forces 13 101 14 [1,3,13,12,9,5,6,0,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step414245
  decide +kernel

theorem step369221 : Forces 13 101 14 [1,3,0,12,9,5,6,13,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step369222 : Forces 13 101 14 [1,3,0,12,9,5,6,0,7,13,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step289698 : Forces 13 101 13 [1,3,0,12,9,5,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step369219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369221⟩, True.intro⟩, step369222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369223 : Forces 13 101 14 [1,3,0,0,9,5,6,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step369224 : Forces 13 101 14 [1,3,13,0,9,5,6,12,7,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step369225 : Forces 13 101 14 [1,3,0,13,9,5,6,12,7,0,8,2] [] Required := by
  refine priced 10005 [(333,p 0x326292314818a38c518528a3c718838c2),(334,p 0x19314918a40c51c5a8c3c718838c2)] ?_
  decide +kernel

theorem step369226 : Forces 13 101 14 [1,3,0,0,9,5,6,12,7,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step289699 : Forces 13 101 13 [1,3,0,0,9,5,6,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step369223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369224⟩, step369225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289700 : Forces 13 101 13 [1,3,0,0,9,5,6,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step199668 : Forces 13 101 12 [1,3,0,0,9,5,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step289696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289697⟩, step289698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289699⟩, True.intro⟩, step289700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125658 : Forces 13 101 11 [1,3,0,0,9,5,6,0,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step199668
  decide +kernel

theorem step68864 : Forces 13 101 10 [1,3,0,0,9,5,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125658
  decide +kernel

theorem step289701 : Forces 13 101 13 [1,3,0,0,0,5,6,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step289702 : Forces 13 101 13 [1,3,12,0,0,5,6,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step369227 : Forces 13 101 14 [1,3,0,12,0,5,6,9,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369228 : Forces 13 101 14 [1,3,13,12,0,5,6,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step414246 : Forces 13 101 15 [1,3,0,12,13,5,6,9,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414247 : Forces 13 101 15 [1,3,14,12,13,5,6,9,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step414248 : Forces 13 101 15 [1,3,0,12,13,5,6,9,7,14,8,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step369229 : Forces 13 101 14 [1,3,0,12,13,5,6,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step414246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369230 : Forces 13 101 14 [1,3,0,12,0,5,6,9,7,13,8,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step289703 : Forces 13 101 13 [1,3,0,12,0,5,6,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step369227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369228⟩, True.intro⟩, step369229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289704 : Forces 13 101 13 [1,3,0,0,12,5,6,9,7,0,8,2] [] Required := by
  refine priced 9999 [(1333,p 0x19314914a40f24418820c2),(667,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step289705 : Forces 13 101 13 [1,3,0,0,0,5,6,9,7,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step199669 : Forces 13 101 12 [1,3,0,0,0,5,6,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step289701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289702⟩, step289703⟩, step289704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125659 : Forces 13 101 11 [1,3,0,0,0,5,6,9,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step199669
  decide +kernel

theorem step68865 : Forces 13 101 10 [1,3,0,0,0,5,6,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125659
  decide +kernel

theorem step289706 : Forces 13 101 13 [1,3,0,0,0,5,6,0,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step289707 : Forces 13 101 13 [1,3,12,0,0,5,6,0,7,9,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step369231 : Forces 13 101 14 [1,3,0,12,0,5,6,0,7,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369232 : Forces 13 101 14 [1,3,13,12,0,5,6,0,7,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369233 : Forces 13 101 14 [1,3,0,12,13,5,6,0,7,9,8,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step369234 : Forces 13 101 14 [1,3,0,12,0,5,6,13,7,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step289708 : Forces 13 101 13 [1,3,0,12,0,5,6,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step369231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369232⟩, True.intro⟩, step369233⟩, True.intro⟩, True.intro⟩, step369234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289709 : Forces 13 101 13 [1,3,0,0,12,5,6,0,7,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step289710 : Forces 13 101 13 [1,3,0,0,0,5,6,12,7,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step199670 : Forces 13 101 12 [1,3,0,0,0,5,6,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step289706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289707⟩, step289708⟩, step289709⟩, True.intro⟩, True.intro⟩, step289710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125660 : Forces 13 101 11 [1,3,0,0,0,5,6,0,7,9,8,2] [] Required := by
  refine advance 5 7 ?_ step199670
  decide +kernel

theorem step68866 : Forces 13 101 10 [1,3,0,0,0,5,6,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step125660
  decide +kernel

theorem step32308 : Forces 13 101 9 [1,3,0,0,0,5,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step68861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68862⟩, step68863⟩, step68864⟩, True.intro⟩, True.intro⟩, step68865⟩, True.intro⟩, step68866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14472 : Forces 13 101 8 [1,3,0,0,0,5,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step32302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32303⟩, step32304⟩, step32305⟩, True.intro⟩, True.intro⟩, step32306⟩, True.intro⟩, step32307⟩, step32308⟩, True.intro⟩
  decide +kernel

theorem step32309 : Forces 13 101 9 [1,3,0,0,0,5,6,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step32310 : Forces 13 101 9 [1,3,8,0,0,5,6,0,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step68867 : Forces 13 101 10 [1,3,0,8,0,5,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step68868 : Forces 13 101 10 [1,3,9,8,0,5,6,0,0,7,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d4655290714831120a40e51872883942),(833,p 0x64c5a8ca64a0e21061e3148),(1000,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step125661 : Forces 13 101 11 [1,3,0,8,9,5,6,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step125662 : Forces 13 101 11 [1,3,10,8,9,5,6,0,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step125663 : Forces 13 101 11 [1,3,0,8,9,5,6,10,0,7,0,2] [] Required := by
  refine priced 10006 [(556,p 0xc98b519312818938a498524a3c718838c2),(555,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step125664 : Forces 13 101 11 [1,3,0,8,9,5,6,0,10,7,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step125665 : Forces 13 101 11 [1,3,0,8,9,5,6,0,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step68869 : Forces 13 101 10 [1,3,0,8,9,5,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step125661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125663⟩, step125664⟩, True.intro⟩, step125665⟩, True.intro⟩
  decide +kernel

theorem step125666 : Forces 13 101 11 [1,3,0,8,0,5,6,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125667 : Forces 13 101 11 [1,3,10,8,0,5,6,9,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a32625029271493111ca40c51862883142),(714,p 0x19316a2a525025271a2948),(1072,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step125668 : Forces 13 101 11 [1,3,0,8,10,5,6,9,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step125669 : Forces 13 101 11 [1,3,0,8,0,5,6,9,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step369235 : Forces 13 101 14 [1,3,0,8,0,5,6,9,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step369236 : Forces 13 101 14 [1,3,13,8,0,5,6,9,0,7,10,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step414249 : Forces 13 101 15 [1,3,0,8,13,5,6,9,0,7,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414250 : Forces 13 101 15 [1,3,14,8,13,5,6,9,0,7,10,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414251 : Forces 13 101 15 [1,3,0,8,13,5,6,9,14,7,10,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step369237 : Forces 13 101 14 [1,3,0,8,13,5,6,9,0,7,10,2] [] Required := by
  refine splitGap ?_ step414249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369238 : Forces 13 101 14 [1,3,0,8,0,5,6,9,13,7,10,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step289711 : Forces 13 101 13 [1,3,0,8,0,5,6,9,0,7,10,2] [] Required := by
  refine splitGap ?_ step369235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369236⟩, True.intro⟩, step369237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199671 : Forces 13 101 12 [1,3,0,8,0,5,6,9,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step289711
  decide +kernel

theorem step125670 : Forces 13 101 11 [1,3,0,8,0,5,6,9,0,7,10,2] [] Required := by
  refine advance 5 7 ?_ step199671
  decide +kernel

theorem step68870 : Forces 13 101 10 [1,3,0,8,0,5,6,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step125666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125667⟩, True.intro⟩, step125668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125669⟩, True.intro⟩, step125670⟩, True.intro⟩
  decide +kernel

theorem step68871 : Forces 13 101 10 [1,3,0,8,0,5,6,0,9,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step68872 : Forces 13 101 10 [1,3,0,8,0,5,6,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32311 : Forces 13 101 9 [1,3,0,8,0,5,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step68867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68868⟩, True.intro⟩, step68869⟩, True.intro⟩, True.intro⟩, step68870⟩, step68871⟩, True.intro⟩, step68872⟩, True.intro⟩
  decide +kernel

theorem step68873 : Forces 13 101 10 [1,3,0,0,8,5,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step68874 : Forces 13 101 10 [1,3,9,0,8,5,6,0,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step125671 : Forces 13 101 11 [1,3,0,9,8,5,6,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step125672 : Forces 13 101 11 [1,3,10,9,8,5,6,0,0,7,0,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step125673 : Forces 13 101 11 [1,3,0,9,8,5,6,10,0,7,0,2] [] Required := by
  refine priced 10006 [(556,p 0xc98b519312818938a498524a3c718838c2),(555,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step125674 : Forces 13 101 11 [1,3,0,9,8,5,6,0,10,7,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step125675 : Forces 13 101 11 [1,3,0,9,8,5,6,0,0,7,10,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step68875 : Forces 13 101 10 [1,3,0,9,8,5,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step125671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125673⟩, step125674⟩, True.intro⟩, step125675⟩, True.intro⟩
  decide +kernel

theorem step68876 : Forces 13 101 10 [1,3,0,0,8,5,6,9,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step125676 : Forces 13 101 11 [1,3,0,0,8,5,6,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step125677 : Forces 13 101 11 [1,3,10,0,8,5,6,0,9,7,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step289712 : Forces 13 101 13 [1,3,0,10,8,5,6,0,9,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step289713 : Forces 13 101 13 [1,3,12,10,8,5,6,0,9,7,0,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step289714 : Forces 13 101 13 [1,3,0,10,8,5,6,12,9,7,0,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step289715 : Forces 13 101 13 [1,3,0,10,8,5,6,0,9,7,12,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step199672 : Forces 13 101 12 [1,3,0,10,8,5,6,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step289712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289714⟩, True.intro⟩, True.intro⟩, step289715⟩, True.intro⟩
  decide +kernel

theorem step125678 : Forces 13 101 11 [1,3,0,10,8,5,6,0,9,7,0,2] [] Required := by
  refine advance 5 7 ?_ step199672
  decide +kernel

theorem step125679 : Forces 13 101 11 [1,3,0,0,8,5,6,10,9,7,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step125680 : Forces 13 101 11 [1,3,0,0,8,5,6,0,9,7,10,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step68877 : Forces 13 101 10 [1,3,0,0,8,5,6,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step125676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125677⟩, step125678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125679⟩, True.intro⟩, True.intro⟩, step125680⟩, True.intro⟩
  decide +kernel

theorem step68878 : Forces 13 101 10 [1,3,0,0,8,5,6,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32312 : Forces 13 101 9 [1,3,0,0,8,5,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step68873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68874⟩, step68875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68876⟩, step68877⟩, True.intro⟩, step68878⟩, True.intro⟩
  decide +kernel

theorem step68879 : Forces 13 101 10 [1,3,0,0,0,5,6,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step68880 : Forces 13 101 10 [1,3,9,0,0,5,6,8,0,7,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(1666,p 0x62d625291a2108)] ?_
  decide +kernel

theorem step125681 : Forces 13 101 11 [1,3,0,9,0,5,6,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125682 : Forces 13 101 11 [1,3,10,9,0,5,6,8,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step125683 : Forces 13 101 11 [1,3,0,9,10,5,6,8,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step125684 : Forces 13 101 11 [1,3,0,9,0,5,6,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step125685 : Forces 13 101 11 [1,3,0,9,0,5,6,8,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step68881 : Forces 13 101 10 [1,3,0,9,0,5,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step125681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125682⟩, True.intro⟩, step125683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125684⟩, True.intro⟩, step125685⟩, True.intro⟩
  decide +kernel

theorem step68882 : Forces 13 101 10 [1,3,0,0,9,5,6,8,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step68883 : Forces 13 101 10 [1,3,0,0,0,5,6,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step68884 : Forces 13 101 10 [1,3,0,0,0,5,6,8,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32313 : Forces 13 101 9 [1,3,0,0,0,5,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step68879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68880⟩, step68881⟩, step68882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68883⟩, True.intro⟩, step68884⟩, True.intro⟩
  decide +kernel

theorem step68885 : Forces 13 101 10 [1,3,0,0,0,5,6,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step125686 : Forces 13 101 11 [1,3,9,0,0,5,6,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step125687 : Forces 13 101 11 [1,3,9,10,0,5,6,0,8,7,0,2] [] Required := by
  refine priced 10003 [(278,p 0x19316a18b49529071483111ca40c51852882942),(92,p 0x3262d431692a520e25061e3148),(1297,p 0x3262d43169264a0e21061e3148)] ?_
  decide +kernel

theorem step125688 : Forces 13 101 11 [1,3,9,0,10,5,6,0,8,7,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step125689 : Forces 13 101 11 [1,3,9,0,0,5,6,10,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step125690 : Forces 13 101 11 [1,3,9,0,0,5,6,0,8,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step68886 : Forces 13 101 10 [1,3,9,0,0,5,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step125686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125687⟩, step125688⟩, True.intro⟩, True.intro⟩, step125689⟩, True.intro⟩, True.intro⟩, step125690⟩, True.intro⟩
  decide +kernel

theorem step68887 : Forces 13 101 10 [1,3,0,9,0,5,6,0,8,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step125691 : Forces 13 101 11 [1,3,0,0,9,5,6,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step125692 : Forces 13 101 11 [1,3,10,0,9,5,6,0,8,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step289716 : Forces 13 101 13 [1,3,0,10,9,5,6,0,8,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step289717 : Forces 13 101 13 [1,3,12,10,9,5,6,0,8,7,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step289718 : Forces 13 101 13 [1,3,0,10,9,5,6,12,8,7,0,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step289719 : Forces 13 101 13 [1,3,0,10,9,5,6,0,8,7,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step199673 : Forces 13 101 12 [1,3,0,10,9,5,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step289716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289718⟩, True.intro⟩, True.intro⟩, step289719⟩, True.intro⟩
  decide +kernel

theorem step125693 : Forces 13 101 11 [1,3,0,10,9,5,6,0,8,7,0,2] [] Required := by
  refine advance 5 7 ?_ step199673
  decide +kernel

theorem step125694 : Forces 13 101 11 [1,3,0,0,9,5,6,10,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step369239 : Forces 13 101 14 [1,3,0,0,9,5,6,0,8,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step369240 : Forces 13 101 14 [1,3,13,0,9,5,6,0,8,7,10,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step369241 : Forces 13 101 14 [1,3,0,13,9,5,6,0,8,7,10,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step369242 : Forces 13 101 14 [1,3,0,0,9,5,6,13,8,7,10,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step289720 : Forces 13 101 13 [1,3,0,0,9,5,6,0,8,7,10,2] [] Required := by
  refine splitGap ?_ step369239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369240⟩, step369241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199674 : Forces 13 101 12 [1,3,0,0,9,5,6,0,8,7,10,2] [] Required := by
  refine advance 10 12 ?_ step289720
  decide +kernel

theorem step125695 : Forces 13 101 11 [1,3,0,0,9,5,6,0,8,7,10,2] [] Required := by
  refine advance 5 7 ?_ step199674
  decide +kernel

theorem step68888 : Forces 13 101 10 [1,3,0,0,9,5,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step125691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125692⟩, step125693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125694⟩, True.intro⟩, True.intro⟩, step125695⟩, True.intro⟩
  decide +kernel

theorem step68889 : Forces 13 101 10 [1,3,0,0,0,5,6,9,8,7,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step68890 : Forces 13 101 10 [1,3,0,0,0,5,6,0,8,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step32314 : Forces 13 101 9 [1,3,0,0,0,5,6,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step68885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68886⟩, step68887⟩, step68888⟩, True.intro⟩, True.intro⟩, step68889⟩, True.intro⟩, True.intro⟩, step68890⟩, True.intro⟩
  decide +kernel

theorem step68891 : Forces 13 101 10 [1,3,0,0,0,5,6,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step68892 : Forces 13 101 10 [1,3,9,0,0,5,6,0,0,7,8,2] [] Required := by
  refine priced 10002 [(1053,p 0xca64a0e21061e68841842082102),(526,p 0xaa2420e21061e48841842082102),(702,p 0x55121071e2108),(351,p 0x55121071a2108),(175,p 0x4d121071a2108),(351,p 0x1344841c2108)] ?_
  decide +kernel

theorem step289721 : Forces 13 101 13 [1,3,0,9,0,5,6,0,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step289722 : Forces 13 101 13 [1,3,12,9,0,5,6,0,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289723 : Forces 13 101 13 [1,3,0,9,12,5,6,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step369243 : Forces 13 101 14 [1,3,0,9,0,5,6,12,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step369244 : Forces 13 101 14 [1,3,13,9,0,5,6,12,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369245 : Forces 13 101 14 [1,3,0,9,13,5,6,12,0,7,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step414252 : Forces 13 101 15 [1,3,0,9,0,5,6,12,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414253 : Forces 13 101 15 [1,3,14,9,0,5,6,12,13,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step414254 : Forces 13 101 15 [1,3,0,9,14,5,6,12,13,7,8,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step369246 : Forces 13 101 14 [1,3,0,9,0,5,6,12,13,7,8,2] [] Required := by
  refine splitGap ?_ step414252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414253⟩, True.intro⟩, step414254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289724 : Forces 13 101 13 [1,3,0,9,0,5,6,12,0,7,8,2] [] Required := by
  refine splitGap ?_ step369243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369244⟩, True.intro⟩, step369245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369247 : Forces 13 101 14 [1,3,0,9,0,5,6,0,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369248 : Forces 13 101 14 [1,3,13,9,0,5,6,0,12,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369249 : Forces 13 101 14 [1,3,0,9,13,5,6,0,12,7,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step369250 : Forces 13 101 14 [1,3,0,9,0,5,6,13,12,7,8,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step289725 : Forces 13 101 13 [1,3,0,9,0,5,6,0,12,7,8,2] [] Required := by
  refine splitGap ?_ step369247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369248⟩, True.intro⟩, step369249⟩, True.intro⟩, True.intro⟩, step369250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199675 : Forces 13 101 12 [1,3,0,9,0,5,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step289721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289722⟩, True.intro⟩, step289723⟩, True.intro⟩, True.intro⟩, step289724⟩, step289725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125696 : Forces 13 101 11 [1,3,0,9,0,5,6,0,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step199675
  decide +kernel

theorem step68893 : Forces 13 101 10 [1,3,0,9,0,5,6,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step125696
  decide +kernel

theorem step68894 : Forces 13 101 10 [1,3,0,0,9,5,6,0,0,7,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step68895 : Forces 13 101 10 [1,3,0,0,0,5,6,9,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step289726 : Forces 13 101 13 [1,3,0,0,0,5,6,0,9,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step289727 : Forces 13 101 13 [1,3,12,0,0,5,6,0,9,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step369251 : Forces 13 101 14 [1,3,0,12,0,5,6,0,9,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step369252 : Forces 13 101 14 [1,3,13,12,0,5,6,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step369253 : Forces 13 101 14 [1,3,0,12,13,5,6,0,9,7,8,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step369254 : Forces 13 101 14 [1,3,0,12,0,5,6,13,9,7,8,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step289728 : Forces 13 101 13 [1,3,0,12,0,5,6,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step369251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369252⟩, True.intro⟩, step369253⟩, True.intro⟩, True.intro⟩, step369254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289729 : Forces 13 101 13 [1,3,0,0,12,5,6,0,9,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step289730 : Forces 13 101 13 [1,3,0,0,0,5,6,12,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step199676 : Forces 13 101 12 [1,3,0,0,0,5,6,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step289726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289727⟩, step289728⟩, step289729⟩, True.intro⟩, True.intro⟩, step289730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125697 : Forces 13 101 11 [1,3,0,0,0,5,6,0,9,7,8,2] [] Required := by
  refine advance 5 7 ?_ step199676
  decide +kernel

theorem step68896 : Forces 13 101 10 [1,3,0,0,0,5,6,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step125697
  decide +kernel

theorem step32315 : Forces 13 101 9 [1,3,0,0,0,5,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step68891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68892⟩, step68893⟩, step68894⟩, True.intro⟩, True.intro⟩, step68895⟩, step68896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14473 : Forces 13 101 8 [1,3,0,0,0,5,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step32309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32310⟩, step32311⟩, step32312⟩, True.intro⟩, True.intro⟩, step32313⟩, step32314⟩, True.intro⟩, step32315⟩, True.intro⟩
  decide +kernel

end Pure13L101
