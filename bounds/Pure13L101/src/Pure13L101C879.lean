import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32567 : Forces 13 101 9 [1,3,0,0,6,0,5,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step69627 : Forces 13 101 10 [1,3,8,0,6,0,5,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step69628 : Forces 13 101 10 [1,3,8,9,6,0,5,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step69629 : Forces 13 101 10 [1,3,8,0,6,9,5,0,7,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a495290712830841478c41852082902),(834,p 0x32a94a4884202108),(1666,p 0x64a5284210)] ?_
  decide +kernel

theorem step69630 : Forces 13 101 10 [1,3,8,0,6,0,5,9,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48a520528e4c831468a41852082902),(1,p 0xc94a5063182108),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step126824 : Forces 13 101 11 [1,3,8,0,6,0,5,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step126825 : Forces 13 101 11 [1,3,8,10,6,0,5,0,7,9,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step126826 : Forces 13 101 11 [1,3,8,0,6,10,5,0,7,9,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step126827 : Forces 13 101 11 [1,3,8,0,6,0,5,10,7,9,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step126828 : Forces 13 101 11 [1,3,8,0,6,0,5,0,7,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step69631 : Forces 13 101 10 [1,3,8,0,6,0,5,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step126824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126825⟩, True.intro⟩, step126826⟩, True.intro⟩, step126827⟩, True.intro⟩, True.intro⟩, step126828⟩, True.intro⟩
  decide +kernel

theorem step69632 : Forces 13 101 10 [1,3,8,0,6,0,5,0,7,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32568 : Forces 13 101 9 [1,3,8,0,6,0,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step69627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69628⟩, True.intro⟩, step69629⟩, True.intro⟩, step69630⟩, True.intro⟩, step69631⟩, step69632⟩, True.intro⟩
  decide +kernel

theorem step69633 : Forces 13 101 10 [1,3,0,8,6,0,5,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step69634 : Forces 13 101 10 [1,3,9,8,6,0,5,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step69635 : Forces 13 101 10 [1,3,0,8,6,9,5,0,7,0,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step69636 : Forces 13 101 10 [1,3,0,8,6,0,5,9,7,0,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step126829 : Forces 13 101 11 [1,3,0,8,6,0,5,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126830 : Forces 13 101 11 [1,3,10,8,6,0,5,0,7,9,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step126831 : Forces 13 101 11 [1,3,0,8,6,10,5,0,7,9,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step126832 : Forces 13 101 11 [1,3,0,8,6,0,5,10,7,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step201105 : Forces 13 101 12 [1,3,0,8,6,0,5,0,7,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201106 : Forces 13 101 12 [1,3,11,8,6,0,5,0,7,9,10,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step201107 : Forces 13 101 12 [1,3,0,8,6,11,5,0,7,9,10,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step201108 : Forces 13 101 12 [1,3,0,8,6,0,5,11,7,9,10,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step126833 : Forces 13 101 11 [1,3,0,8,6,0,5,0,7,9,10,2] [] Required := by
  refine splitGap ?_ step201105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201106⟩, True.intro⟩, True.intro⟩, step201107⟩, True.intro⟩, step201108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69637 : Forces 13 101 10 [1,3,0,8,6,0,5,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step126829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126830⟩, True.intro⟩, True.intro⟩, step126831⟩, True.intro⟩, step126832⟩, True.intro⟩, True.intro⟩, step126833⟩, True.intro⟩
  decide +kernel

theorem step126834 : Forces 13 101 11 [1,3,0,8,6,0,5,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126835 : Forces 13 101 11 [1,3,10,8,6,0,5,0,7,0,9,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step291387 : Forces 13 101 13 [1,3,0,8,6,10,5,0,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291388 : Forces 13 101 13 [1,3,12,8,6,10,5,0,7,0,9,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step291389 : Forces 13 101 13 [1,3,0,8,6,10,5,12,7,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step291390 : Forces 13 101 13 [1,3,0,8,6,10,5,0,7,12,9,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step201109 : Forces 13 101 12 [1,3,0,8,6,10,5,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step291387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291389⟩, True.intro⟩, step291390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126836 : Forces 13 101 11 [1,3,0,8,6,10,5,0,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step201109
  decide +kernel

theorem step126837 : Forces 13 101 11 [1,3,0,8,6,0,5,10,7,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step291391 : Forces 13 101 13 [1,3,0,8,6,0,5,0,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291392 : Forces 13 101 13 [1,3,12,8,6,0,5,0,7,10,9,2] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step291393 : Forces 13 101 13 [1,3,0,8,6,12,5,0,7,10,9,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step291394 : Forces 13 101 13 [1,3,0,8,6,0,5,12,7,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step201110 : Forces 13 101 12 [1,3,0,8,6,0,5,0,7,10,9,2] [] Required := by
  refine splitGap ?_ step291391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291392⟩, True.intro⟩, True.intro⟩, step291393⟩, True.intro⟩, step291394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126838 : Forces 13 101 11 [1,3,0,8,6,0,5,0,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step201110
  decide +kernel

theorem step69638 : Forces 13 101 10 [1,3,0,8,6,0,5,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step126834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126835⟩, True.intro⟩, True.intro⟩, step126836⟩, True.intro⟩, step126837⟩, True.intro⟩, step126838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32569 : Forces 13 101 9 [1,3,0,8,6,0,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step69633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69634⟩, True.intro⟩, True.intro⟩, step69635⟩, True.intro⟩, step69636⟩, True.intro⟩, step69637⟩, step69638⟩, True.intro⟩
  decide +kernel

theorem step69639 : Forces 13 101 10 [1,3,0,0,6,8,5,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step69640 : Forces 13 101 10 [1,3,9,0,6,8,5,0,7,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step126839 : Forces 13 101 11 [1,3,0,9,6,8,5,0,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step126840 : Forces 13 101 11 [1,3,10,9,6,8,5,0,7,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step126841 : Forces 13 101 11 [1,3,0,9,6,8,5,10,7,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step126842 : Forces 13 101 11 [1,3,0,9,6,8,5,0,7,10,0,2] [] Required := by
  refine priced 10000 [(222,p 0x19316a18b499310714830a4144a083c718838c2),(667,p 0xc98b50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step201111 : Forces 13 101 12 [1,3,0,9,6,8,5,0,7,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step201112 : Forces 13 101 12 [1,3,11,9,6,8,5,0,7,0,10,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step201113 : Forces 13 101 12 [1,3,0,9,6,8,5,11,7,0,10,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step201114 : Forces 13 101 12 [1,3,0,9,6,8,5,0,7,11,10,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step126843 : Forces 13 101 11 [1,3,0,9,6,8,5,0,7,0,10,2] [] Required := by
  refine splitGap ?_ step201111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201113⟩, True.intro⟩, step201114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69641 : Forces 13 101 10 [1,3,0,9,6,8,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step126839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126841⟩, True.intro⟩, step126842⟩, step126843⟩, True.intro⟩
  decide +kernel

theorem step69642 : Forces 13 101 10 [1,3,0,0,6,8,5,9,7,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step126844 : Forces 13 101 11 [1,3,0,0,6,8,5,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step126845 : Forces 13 101 11 [1,3,10,0,6,8,5,0,7,9,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step126846 : Forces 13 101 11 [1,3,0,10,6,8,5,0,7,9,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step126847 : Forces 13 101 11 [1,3,0,0,6,8,5,10,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step126848 : Forces 13 101 11 [1,3,0,0,6,8,5,0,7,9,10,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step69643 : Forces 13 101 10 [1,3,0,0,6,8,5,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step126844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126845⟩, step126846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126847⟩, True.intro⟩, True.intro⟩, step126848⟩, True.intro⟩
  decide +kernel

theorem step126849 : Forces 13 101 11 [1,3,0,0,6,8,5,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step126850 : Forces 13 101 11 [1,3,10,0,6,8,5,0,7,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step291395 : Forces 13 101 13 [1,3,0,10,6,8,5,0,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291396 : Forces 13 101 13 [1,3,12,10,6,8,5,0,7,0,9,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step291397 : Forces 13 101 13 [1,3,0,10,6,8,5,12,7,0,9,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step291398 : Forces 13 101 13 [1,3,0,10,6,8,5,0,7,12,9,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step201115 : Forces 13 101 12 [1,3,0,10,6,8,5,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step291395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291397⟩, True.intro⟩, step291398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126851 : Forces 13 101 11 [1,3,0,10,6,8,5,0,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step201115
  decide +kernel

theorem step126852 : Forces 13 101 11 [1,3,0,0,6,8,5,10,7,0,9,2] [] Required := by
  refine priced 10006 [(417,p 0xc98a48c520628e2d4614a2933c718838c2),(1250,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step126853 : Forces 13 101 11 [1,3,0,0,6,8,5,0,7,10,9,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step69644 : Forces 13 101 10 [1,3,0,0,6,8,5,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step126849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126850⟩, step126851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126852⟩, True.intro⟩, step126853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32570 : Forces 13 101 9 [1,3,0,0,6,8,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step69639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69640⟩, step69641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69642⟩, True.intro⟩, step69643⟩, step69644⟩, True.intro⟩
  decide +kernel

theorem step69645 : Forces 13 101 10 [1,3,0,0,6,0,5,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c520990628f2c518828c2),(1,p 0x1964c52488e628d24418820c2),(1,p 0x64c52878c628b1c318818c2)] ?_
  decide +kernel

theorem step69646 : Forces 13 101 10 [1,3,9,0,6,0,5,8,7,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step69647 : Forces 13 101 10 [1,3,0,9,6,0,5,8,7,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step69648 : Forces 13 101 10 [1,3,0,0,6,9,5,8,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step69649 : Forces 13 101 10 [1,3,0,0,6,0,5,8,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step126854 : Forces 13 101 11 [1,3,0,0,6,0,5,8,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step126855 : Forces 13 101 11 [1,3,10,0,6,0,5,8,7,0,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step126856 : Forces 13 101 11 [1,3,0,10,6,0,5,8,7,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step126857 : Forces 13 101 11 [1,3,0,0,6,10,5,8,7,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step126858 : Forces 13 101 11 [1,3,0,0,6,0,5,8,7,10,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step69650 : Forces 13 101 10 [1,3,0,0,6,0,5,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step126854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126855⟩, step126856⟩, True.intro⟩, step126857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32571 : Forces 13 101 9 [1,3,0,0,6,0,5,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step69645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69646⟩, step69647⟩, True.intro⟩, step69648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69649⟩, step69650⟩, True.intro⟩
  decide +kernel

theorem step69651 : Forces 13 101 10 [1,3,0,0,6,0,5,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step126859 : Forces 13 101 11 [1,3,9,0,6,0,5,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step126860 : Forces 13 101 11 [1,3,9,10,6,0,5,0,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step126861 : Forces 13 101 11 [1,3,9,0,6,10,5,0,7,8,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step126862 : Forces 13 101 11 [1,3,9,0,6,0,5,10,7,8,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step126863 : Forces 13 101 11 [1,3,9,0,6,0,5,0,7,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step69652 : Forces 13 101 10 [1,3,9,0,6,0,5,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step126859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126860⟩, True.intro⟩, step126861⟩, True.intro⟩, step126862⟩, True.intro⟩, True.intro⟩, step126863⟩, True.intro⟩
  decide +kernel

theorem step69653 : Forces 13 101 10 [1,3,0,9,6,0,5,0,7,8,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step69654 : Forces 13 101 10 [1,3,0,0,6,9,5,0,7,8,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step69655 : Forces 13 101 10 [1,3,0,0,6,0,5,9,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step126864 : Forces 13 101 11 [1,3,0,0,6,0,5,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step291399 : Forces 13 101 13 [1,3,10,0,6,0,5,0,7,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step291400 : Forces 13 101 13 [1,3,10,12,6,0,5,0,7,8,9,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step291401 : Forces 13 101 13 [1,3,10,0,6,12,5,0,7,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step291402 : Forces 13 101 13 [1,3,10,0,6,0,5,12,7,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step201116 : Forces 13 101 12 [1,3,10,0,6,0,5,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step291399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step291400⟩, True.intro⟩, step291401⟩, True.intro⟩, step291402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126865 : Forces 13 101 11 [1,3,10,0,6,0,5,0,7,8,9,2] [] Required := by
  refine advance 10 12 ?_ step201116
  decide +kernel

theorem step291403 : Forces 13 101 13 [1,3,0,10,6,0,5,0,7,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291404 : Forces 13 101 13 [1,3,12,10,6,0,5,0,7,8,9,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step291405 : Forces 13 101 13 [1,3,0,10,6,12,5,0,7,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step291406 : Forces 13 101 13 [1,3,0,10,6,0,5,12,7,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step201117 : Forces 13 101 12 [1,3,0,10,6,0,5,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step291403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291404⟩, True.intro⟩, True.intro⟩, step291405⟩, True.intro⟩, step291406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126866 : Forces 13 101 11 [1,3,0,10,6,0,5,0,7,8,9,2] [] Required := by
  refine advance 10 12 ?_ step201117
  decide +kernel

theorem step126867 : Forces 13 101 11 [1,3,0,0,6,10,5,0,7,8,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step126868 : Forces 13 101 11 [1,3,0,0,6,0,5,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step69656 : Forces 13 101 10 [1,3,0,0,6,0,5,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step126864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126865⟩, step126866⟩, True.intro⟩, step126867⟩, True.intro⟩, step126868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32572 : Forces 13 101 9 [1,3,0,0,6,0,5,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step69651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69652⟩, step69653⟩, True.intro⟩, step69654⟩, True.intro⟩, step69655⟩, True.intro⟩, True.intro⟩, step69656⟩, True.intro⟩
  decide +kernel

theorem step69657 : Forces 13 101 10 [1,3,0,0,6,0,5,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201118 : Forces 13 101 12 [1,3,9,0,6,0,5,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step201119 : Forces 13 101 12 [1,3,9,11,6,0,5,0,7,0,8,2] [] Required := by
  refine priced 5 [(1,p 0xc94a49325071e398a),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step414760 : Forces 13 101 15 [1,3,9,0,6,11,5,0,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step414761 : Forces 13 101 15 [1,3,9,14,6,11,5,0,7,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step436628 : Forces 13 101 16 [1,3,9,0,6,11,5,14,7,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436629 : Forces 13 101 16 [1,3,9,15,6,11,5,14,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step436630 : Forces 13 101 16 [1,3,9,0,6,11,5,14,7,15,8,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step414762 : Forces 13 101 15 [1,3,9,0,6,11,5,14,7,0,8,2] [] Required := by
  refine splitGap ?_ step436628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414763 : Forces 13 101 15 [1,3,9,0,6,11,5,0,7,14,8,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step370323 : Forces 13 101 14 [1,3,9,0,6,11,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step414760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414762⟩, True.intro⟩, step414763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291407 : Forces 13 101 13 [1,3,9,0,6,11,5,0,7,0,8,2] [] Required := by
  refine advance 0 3 ?_ step370323
  decide +kernel

theorem step201120 : Forces 13 101 12 [1,3,9,0,6,11,5,0,7,0,8,2] [] Required := by
  refine advance 1 3 ?_ step291407
  decide +kernel

theorem step414764 : Forces 13 101 15 [1,3,9,0,6,0,5,11,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step414765 : Forces 13 101 15 [1,3,9,14,6,0,5,11,7,0,8,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step436631 : Forces 13 101 16 [1,3,9,0,6,14,5,11,7,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436632 : Forces 13 101 16 [1,3,9,15,6,14,5,11,7,0,8,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step436633 : Forces 13 101 16 [1,3,9,0,6,14,5,11,7,15,8,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step414766 : Forces 13 101 15 [1,3,9,0,6,14,5,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step436631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436634 : Forces 13 101 16 [1,3,9,0,6,0,5,11,7,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436635 : Forces 13 101 16 [1,3,9,15,6,0,5,11,7,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step436636 : Forces 13 101 16 [1,3,9,0,6,15,5,11,7,14,8,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step414767 : Forces 13 101 15 [1,3,9,0,6,0,5,11,7,14,8,2] [] Required := by
  refine splitGap ?_ step436634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436635⟩, True.intro⟩, step436636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370324 : Forces 13 101 14 [1,3,9,0,6,0,5,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step414764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414765⟩, True.intro⟩, step414766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291408 : Forces 13 101 13 [1,3,9,0,6,0,5,11,7,0,8,2] [] Required := by
  refine advance 0 3 ?_ step370324
  decide +kernel

theorem step201121 : Forces 13 101 12 [1,3,9,0,6,0,5,11,7,0,8,2] [] Required := by
  refine advance 1 3 ?_ step291408
  decide +kernel

theorem step414768 : Forces 13 101 15 [1,3,9,0,6,0,5,0,7,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step414769 : Forces 13 101 15 [1,3,9,14,6,0,5,0,7,11,8,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step414770 : Forces 13 101 15 [1,3,9,0,6,14,5,0,7,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step414771 : Forces 13 101 15 [1,3,9,0,6,0,5,14,7,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step370325 : Forces 13 101 14 [1,3,9,0,6,0,5,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step414768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414769⟩, True.intro⟩, step414770⟩, True.intro⟩, step414771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291409 : Forces 13 101 13 [1,3,9,0,6,0,5,0,7,11,8,2] [] Required := by
  refine advance 0 3 ?_ step370325
  decide +kernel

theorem step201122 : Forces 13 101 12 [1,3,9,0,6,0,5,0,7,11,8,2] [] Required := by
  refine advance 1 3 ?_ step291409
  decide +kernel

theorem step126869 : Forces 13 101 11 [1,3,9,0,6,0,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step201118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step201119⟩, True.intro⟩, step201120⟩, True.intro⟩, step201121⟩, True.intro⟩, step201122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69658 : Forces 13 101 10 [1,3,9,0,6,0,5,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126869
  decide +kernel

theorem step201123 : Forces 13 101 12 [1,3,0,9,6,0,5,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201124 : Forces 13 101 12 [1,3,11,9,6,0,5,0,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step291410 : Forces 13 101 13 [1,3,0,9,6,11,5,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291411 : Forces 13 101 13 [1,3,12,9,6,11,5,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step291412 : Forces 13 101 13 [1,3,0,9,6,11,5,12,7,0,8,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step291413 : Forces 13 101 13 [1,3,0,9,6,11,5,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step201125 : Forces 13 101 12 [1,3,0,9,6,11,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step291410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291412⟩, True.intro⟩, step291413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291414 : Forces 13 101 13 [1,3,0,9,6,0,5,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291415 : Forces 13 101 13 [1,3,12,9,6,0,5,11,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step291416 : Forces 13 101 13 [1,3,0,9,6,12,5,11,7,0,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step291417 : Forces 13 101 13 [1,3,0,9,6,0,5,11,7,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step201126 : Forces 13 101 12 [1,3,0,9,6,0,5,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step291414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291415⟩, True.intro⟩, True.intro⟩, step291416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291418 : Forces 13 101 13 [1,3,0,9,6,0,5,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291419 : Forces 13 101 13 [1,3,12,9,6,0,5,0,7,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step291420 : Forces 13 101 13 [1,3,0,9,6,12,5,0,7,11,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step291421 : Forces 13 101 13 [1,3,0,9,6,0,5,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step201127 : Forces 13 101 12 [1,3,0,9,6,0,5,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step291418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291419⟩, True.intro⟩, True.intro⟩, step291420⟩, True.intro⟩, step291421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126870 : Forces 13 101 11 [1,3,0,9,6,0,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step201123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201124⟩, True.intro⟩, True.intro⟩, step201125⟩, True.intro⟩, step201126⟩, True.intro⟩, step201127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69659 : Forces 13 101 10 [1,3,0,9,6,0,5,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126870
  decide +kernel

theorem step201128 : Forces 13 101 12 [1,3,0,0,6,9,5,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step201129 : Forces 13 101 12 [1,3,11,0,6,9,5,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step291422 : Forces 13 101 13 [1,3,0,11,6,9,5,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291423 : Forces 13 101 13 [1,3,12,11,6,9,5,0,7,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step291424 : Forces 13 101 13 [1,3,0,11,6,9,5,12,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step291425 : Forces 13 101 13 [1,3,0,11,6,9,5,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step201130 : Forces 13 101 12 [1,3,0,11,6,9,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step291422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291424⟩, True.intro⟩, step291425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291426 : Forces 13 101 13 [1,3,0,0,6,9,5,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step291427 : Forces 13 101 13 [1,3,12,0,6,9,5,11,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step291428 : Forces 13 101 13 [1,3,0,12,6,9,5,11,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step291429 : Forces 13 101 13 [1,3,0,0,6,9,5,11,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step201131 : Forces 13 101 12 [1,3,0,0,6,9,5,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step291426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291427⟩, step291428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291430 : Forces 13 101 13 [1,3,0,0,6,9,5,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step291431 : Forces 13 101 13 [1,3,12,0,6,9,5,0,7,11,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step291432 : Forces 13 101 13 [1,3,0,12,6,9,5,0,7,11,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step291433 : Forces 13 101 13 [1,3,0,0,6,9,5,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step201132 : Forces 13 101 12 [1,3,0,0,6,9,5,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step291430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291431⟩, step291432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126871 : Forces 13 101 11 [1,3,0,0,6,9,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step201128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201129⟩, step201130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201131⟩, True.intro⟩, step201132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69660 : Forces 13 101 10 [1,3,0,0,6,9,5,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126871
  decide +kernel

theorem step201133 : Forces 13 101 12 [1,3,0,0,6,0,5,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step201134 : Forces 13 101 12 [1,3,11,0,6,0,5,9,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step291434 : Forces 13 101 13 [1,3,0,11,6,0,5,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291435 : Forces 13 101 13 [1,3,12,11,6,0,5,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step291436 : Forces 13 101 13 [1,3,0,11,6,12,5,9,7,0,8,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step291437 : Forces 13 101 13 [1,3,0,11,6,0,5,9,7,12,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step201135 : Forces 13 101 12 [1,3,0,11,6,0,5,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step291434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291435⟩, True.intro⟩, True.intro⟩, step291436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201136 : Forces 13 101 12 [1,3,0,0,6,11,5,9,7,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step201137 : Forces 13 101 12 [1,3,0,0,6,0,5,9,7,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step126872 : Forces 13 101 11 [1,3,0,0,6,0,5,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step201133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201134⟩, step201135⟩, True.intro⟩, step201136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69661 : Forces 13 101 10 [1,3,0,0,6,0,5,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step126872
  decide +kernel

theorem step201138 : Forces 13 101 12 [1,3,0,0,6,0,5,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step291438 : Forces 13 101 13 [1,3,11,0,6,0,5,0,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step291439 : Forces 13 101 13 [1,3,11,12,6,0,5,0,7,9,8,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step291440 : Forces 13 101 13 [1,3,11,0,6,12,5,0,7,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step291441 : Forces 13 101 13 [1,3,11,0,6,0,5,12,7,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step201139 : Forces 13 101 12 [1,3,11,0,6,0,5,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step291438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step291439⟩, True.intro⟩, step291440⟩, True.intro⟩, step291441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201140 : Forces 13 101 12 [1,3,0,11,6,0,5,0,7,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step201141 : Forces 13 101 12 [1,3,0,0,6,11,5,0,7,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step201142 : Forces 13 101 12 [1,3,0,0,6,0,5,11,7,9,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step126873 : Forces 13 101 11 [1,3,0,0,6,0,5,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step201138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201139⟩, step201140⟩, True.intro⟩, step201141⟩, True.intro⟩, step201142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69662 : Forces 13 101 10 [1,3,0,0,6,0,5,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step126873
  decide +kernel

theorem step32573 : Forces 13 101 9 [1,3,0,0,6,0,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step69657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69658⟩, step69659⟩, True.intro⟩, step69660⟩, True.intro⟩, step69661⟩, True.intro⟩, step69662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14528 : Forces 13 101 8 [1,3,0,0,6,0,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step32567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32568⟩, step32569⟩, True.intro⟩, step32570⟩, True.intro⟩, step32571⟩, True.intro⟩, step32572⟩, step32573⟩, True.intro⟩
  decide +kernel

end Pure13L101
